//! Normalised inhomogeneous bar complex for the action groupoid.

use super::torus::{self, Row};
use super::{Action, Certificate, Error, NormalForm, Phase, Result};

/// The coboundary on cochains of degree k for k = 1, 2 or 3.
/// Layout (x,g,...), last index fastest. Unit slots are pinned to zero.
pub(super) struct Bar<'a> {
    pub action: &'a Action,
    pub k: u32,
}

impl Bar<'_> {
    fn size(&self, k: u32) -> Result<usize> {
        self.action
            .group
            .order()
            .checked_pow(k)
            .and_then(|n| n.checked_mul(self.action.objects()))
            .ok_or(Error::Overflow)
    }

    fn unit(&self, mut i: usize) -> bool {
        let n = self.action.group.order();
        (0..self.k).any(|_| {
            let unit = i % n == 0;
            i /= n;
            unit
        })
    }

    fn check(&self, input: &[Phase]) -> Result<()> {
        if input.len() != self.size(self.k)? {
            return Err(Error::Shape);
        }
        if let Some((i, _)) = input
            .iter()
            .enumerate()
            .find(|&(i, v)| *v != Phase::ZERO && self.unit(i))
        {
            return Err(Error::Unnormalised(i));
        }
        Ok(())
    }

    // Deleting a vertex from x --g--> xg --h--> ... gives one face.
    // The first moves x, the last truncates, interior faces multiply.
    fn faces(&self, index: usize) -> impl Iterator<Item = (usize, i64)> + '_ {
        let n = self.action.group.order();
        let stride = n.pow(self.k);
        let x = index / stride / n;
        let mut tail = stride;
        (0..=self.k + 1).map(move |j| {
            let face = if j == 0 {
                let g = index / stride % n;
                self.action.act[x][g] * stride + index % stride
            } else if j == self.k + 1 {
                index / n
            } else {
                tail /= n;
                let prefix = index / tail;
                let gh = self.action.group.mul[prefix / n % n][prefix % n];
                (prefix / n / n * n + gh) * tail + index % tail
            };
            (face, if j % 2 == 0 { 1 } else { -1 })
        })
    }

    fn eval(&self, cochain: &[Phase], i: usize) -> Result<Phase> {
        self.faces(i).try_fold(Phase::ZERO, |s, (j, sign)| {
            s.checked_add(cochain[j].scale(sign))
        })
    }

    pub fn closed(&self, input: &[Phase], omega: Option<&[Phase]>) -> Result<()> {
        self.check(input)?;
        for i in 0..self.size(self.k + 1)? {
            let expected = omega.map_or(Phase::ZERO, |w| w[i % w.len()].inverse());
            if self.eval(input, i)? != expected {
                return Err(Error::Coherence(i));
            }
        }
        Ok(())
    }

    pub fn regauge(&self, input: &[Phase], gauge: &[Phase]) -> Result<Vec<Phase>> {
        self.check(gauge)?;
        input
            .iter()
            .enumerate()
            .map(|(i, &p)| p.checked_add(self.eval(gauge, i)?))
            .collect()
    }

    fn solve(&self, target: Vec<Phase>, project: bool) -> Result<Certificate> {
        let mut rows = Vec::with_capacity(target.len());
        for i in 0..target.len() {
            let mut r = Row::new();
            for (j, sign) in self.faces(i) {
                if !self.unit(j) {
                    torus::accumulate(&mut r, j, sign)?;
                }
            }
            rows.push(r);
        }
        torus::solve(rows, self.size(self.k)?, target, project)
    }

    pub fn normal_form(&self, input: &[Phase]) -> Result<NormalForm> {
        let target = input.to_vec();
        let Certificate::Gauge(projected) = self.solve(target, true)? else {
            unreachable!("projection ignores zero rows")
        };
        let gauge: Vec<_> = projected.into_iter().map(Phase::inverse).collect();
        Ok(NormalForm {
            phases: self.regauge(input, &gauge)?,
            gauge,
        })
    }

    pub fn compare(&self, a: &[Phase], b: &[Phase]) -> Result<Certificate> {
        self.solve(difference(a, b)?, false)
    }

    // Replay the certificate directly on faces. No echelonisation, no
    // assumption on how the producer picked a root or a separating cycle.
    pub fn verify(&self, a: &[Phase], b: &[Phase], proof: &Certificate) -> Result<bool> {
        match proof {
            Certificate::Gauge(g) => {
                if self.check(g).is_err() {
                    return Ok(false);
                }
                Ok(self.regauge(a, g)? == b)
            }
            Certificate::Obstruction(z) => {
                if z.len() != a.len() {
                    return Ok(false);
                }
                let mut boundary = vec![0i128; self.size(self.k)?];
                let mut pairing = Phase::ZERO;
                for (i, (&c, v)) in z.iter().zip(difference(a, b)?).enumerate() {
                    if c == 0 {
                        continue;
                    }
                    pairing = pairing.checked_add(v.scale(c))?;
                    for (j, sign) in self.faces(i) {
                        if !self.unit(j) {
                            boundary[j] = boundary[j]
                                .checked_add(i128::from(c) * i128::from(sign))
                                .ok_or(Error::Overflow)?;
                        }
                    }
                }
                Ok(pairing != Phase::ZERO && boundary.iter().all(|&x| x == 0))
            }
        }
    }
}

fn difference(a: &[Phase], b: &[Phase]) -> Result<Vec<Phase>> {
    a.iter()
        .zip(b)
        .map(|(&x, &y)| y.checked_add(x.inverse()))
        .collect()
}
