//! Gauge comparison on one stabiliser per orbit.
//!
//! The only input read from the ambient associator is its equality at the
//! two endpoints. It cancels from the difference of multiplication phases.
//! See `Canon.Skeleton.stabilisers_iff` and `Canon.Skeleton.lift_exact`.

use super::{Bar, Certificate, Error, Group, Module, Phase, Result};

impl Module {
    /// Compare at fixed action and associator by solving only on loops at
    /// one representative of each orbit.
    ///
    /// The returned gauge or obstruction has the original action's full
    /// indexing and can be replayed with [`Self::verify`]. Choices of orbit
    /// representative and local witnesses can change the certificate. They
    /// cannot change whether a gauge exists. For a free action every loop
    /// group is trivial and the comparison needs no linear solve.
    ///
    /// # Errors
    ///
    /// Returns [`Error::Incompatible`] for different actions or associators
    /// and [`Error::Overflow`] when exact intermediate results do not fit.
    pub fn compare_by_stabilisers(&self, other: &Self) -> Result<Certificate> {
        if self.action != other.action || self.omega != other.omega {
            return Err(Error::Incompatible);
        }
        let action = &self.action;
        let group = action.group();
        let n = group.order();
        let inverses: Vec<_> = group
            .mul
            .iter()
            .map(|row| row.iter().position(|&i| i == 0).expect("validated group"))
            .collect();
        let mut path = vec![None; action.objects()];
        let mut result = vec![Phase::ZERO; action.objects() * n];
        let index = |x: usize, g: usize, h: usize| (x * n + g) * n + h;
        let difference = |x, g, h| {
            let i = index(x, g, h);
            other.phases[i].checked_add(self.phases[i].inverse())
        };

        // Each row lists the full orbit, so the first unvisited x is its
        // least element. Store a path t_y from every y back to x.
        for r in 0..action.objects() {
            if path[r].is_some() {
                continue;
            }
            let mut objects = Vec::new();
            for (g, &y) in action.act[r].iter().enumerate() {
                if path[y].is_none() {
                    path[y] = Some(inverses[g]);
                    objects.push(y);
                }
            }

            // Indices in the local multiplication table and its coboundary
            // matrix refer only to H_r. Degree zero is still the identity.
            let loops = action.internal_hom(r, r)?;
            let mut local_index = vec![usize::MAX; n];
            for (i, &g) in loops.iter().enumerate() {
                local_index[g] = i;
            }
            let rephasing = if loops.len() == 1 {
                vec![Phase::ZERO]
            } else {
                let local = Group {
                    mul: loops
                        .iter()
                        .map(|&g| {
                            loops
                                .iter()
                                .map(|&h| local_index[group.mul[g][h]])
                                .collect()
                        })
                        .collect(),
                };
                let entries = || {
                    loops
                        .iter()
                        .flat_map(|&g| loops.iter().map(move |&h| index(r, g, h)))
                };
                let restrict = |m: &Self| entries().map(|i| m.phases[i]).collect::<Vec<_>>();
                let bar = Bar {
                    action: &local.point(),
                    k: 1,
                };
                match bar.compare(&restrict(self), &restrict(other))? {
                    Certificate::Gauge(local) => local,
                    Certificate::Obstruction(z) => {
                        // A loop cycle has no boundary on any non-loop arrow.
                        let mut full = vec![0; self.phases.len()];
                        for (i, coefficient) in entries().zip(z) {
                            full[i] = coefficient;
                        }
                        return Ok(Certificate::Obstruction(full));
                    }
                }
            };

            // For g : x → y, the square t_x k = g t_y gives a loop k at r.
            // Transport its gauge back, including the two composition phases.
            for x in objects {
                let tx = path[x].expect("visited orbit");
                for (g, &y) in action.act[x].iter().enumerate() {
                    let ty = path[y].expect("closed orbit");
                    let k = group.mul[group.mul[inverses[tx]][g]][ty];
                    let correction =
                        difference(x, g, ty)?.checked_add(difference(x, tx, k)?.inverse())?;
                    result[x * n + g] = correction.checked_add(rephasing[local_index[k]])?;
                }
            }
        }
        Ok(Certificate::Gauge(result))
    }
}
