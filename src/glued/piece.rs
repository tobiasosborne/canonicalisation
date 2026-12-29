//! An open quartic piece with its boundary action. A missing mate is a leg.
//! Keep the small vertex search separate from the kernel on parallel flags.

use super::{Error, Gluing};
use crate::quartic::MAX_DEGREE as N;
use std::sync::Arc;

/// One side of a gluing, reusable with different partners or attachments.
/// Its generators act in the supplied local slot coordinates. Cloning a
/// piece shares its immutable data, including its boundary action.
#[derive(Clone, Debug)]
pub struct Piece(Arc<Data>);

#[derive(Debug)]
struct Data {
    mates: Vec<Option<usize>>,
    legs: Vec<usize>,
    generators: Vec<Vec<usize>>,
    order: u128,
    kernel: u128,
}

impl Piece {
    /// Prepare a partial involution with four consecutive slots per vertex.
    /// `None` denotes a leg. Its number is its rank among the free slots.
    ///
    /// # Errors
    /// Rejects incomplete quartets, malformed pairings and excessive degree.
    pub fn new(mates: &[Option<usize>]) -> Result<Self, Error> {
        super::degree(mates.len())?;
        let mut legs = Vec::new();
        for (i, &mate) in mates.iter().enumerate() {
            match mate {
                Some(j) if j == i || mates.get(j) != Some(&Some(i)) => {
                    return Err(Error::Mate(i));
                }
                None => legs.push(i),
                _ => {}
            }
        }
        let mut data = Data {
            mates: mates.to_vec(),
            legs,
            generators: Vec::new(),
            order: 1,
            kernel: 1,
        };
        data.prepare();
        Ok(Self(Arc::new(data)))
    }

    /// The caller's partial mate word.
    pub fn mates(&self) -> &[Option<usize>] {
        &self.0.mates
    }

    /// Local slot of each leg, in increasing order.
    pub fn legs(&self) -> &[usize] {
        &self.0.legs
    }

    /// Order of the piece's full flag stabiliser, allowing the legs to move.
    pub fn order(&self) -> u128 {
        self.0.order
    }

    /// Order of the group induced on leg numbers.
    pub fn image_order(&self) -> u128 {
        self.order() / self.kernel_order()
    }

    /// Number of symmetries fixing every leg individually.
    pub fn kernel_order(&self) -> u128 {
        self.0.kernel
    }

    /// Local slot pushforwards. Restrict each to the legs for the boundary
    /// group. Those fixing all legs generate its kernel.
    pub fn generators(&self) -> &[Vec<usize>] {
        &self.0.generators
    }

    /// Induced permutations of the legs in the same order as the generators.
    /// Every returned permutation has the corresponding slot permutation as
    /// an explicit lift. A kernel generator induces the identity.
    pub fn boundary_generators(&self) -> impl Iterator<Item = Vec<usize>> + '_ {
        let legs = self.legs();
        self.generators().iter().map(move |g| {
            legs.iter()
                .map(|&s| legs.binary_search(&g[s]).expect("leg stays free"))
                .collect()
        })
    }

    /// Join to a prepared right side by a bijection of the two leg sets.
    ///
    /// # Errors
    /// Rejects oversized products, missing, repeated or out-of-range legs.
    pub fn join(&self, right: &Self, joining: &[usize]) -> Result<Gluing, Error> {
        let base = self.mates().len();
        let size = base + right.mates().len();
        super::degree(size)?;
        let k = joining.len();
        if self.legs().len() != k || right.legs().len() != k {
            return Err(Error::LegCount {
                left: self.legs().len(),
                right: right.legs().len(),
                joining: k,
            });
        }
        let mut mates = Vec::with_capacity(size);
        mates.extend(self.mates().iter().map(|m| m.unwrap_or(size)));
        mates.extend(right.mates().iter().map(|m| m.map_or(size, |s| base + s)));
        for (&s, &leg) in self.legs().iter().zip(joining) {
            let &t = right.legs().get(leg).ok_or(Error::Leg(leg))?;
            if mates[base + t] != size {
                return Err(Error::Leg(leg));
            }
            mates[s] = base + t;
            mates[base + t] = s;
        }
        Ok(Gluing {
            left: self.clone(),
            right: right.clone(),
            joining: joining.to_vec(),
            mates,
        })
    }
}

// One vertex permutation has many lifts. Pair unused wires in order, and
// match free flags in order. A fixed vertex then has its legs fixed.
pub(super) fn lift(mates: &[usize], vertices: &[usize]) -> Vec<usize> {
    let mut image = vec![0; mates.len()];
    let mut used = 0u64;
    for (i, &j) in mates.iter().enumerate() {
        if i > j {
            continue;
        }
        let start = 4 * vertices[i / 4];
        let k = (start..start + 4)
            .find(|&k| {
                used & (1 << k) == 0
                    && (i == j) == (k == mates[k])
                    && mates[k] / 4 == vertices[j / 4]
            })
            .expect("vertex automorphism lifts");
        image[i] = k;
        image[j] = mates[k];
        used |= (1 << k) | (1 << mates[k]);
    }
    image
}

// The degree is at most twelve. Fix vertices incident to a leg before
// hidden vertices, so we get the kernel for free in the same search.
struct Search {
    adjacency: [[u8; N]; N],
    colour: [[u8; N]; N],
    base: Vec<usize>,
    boundary: usize,
}

impl Search {
    fn new(mates: &[usize]) -> Self {
        let n = mates.len() / 4;
        let mut adjacency = [[0; N]; N];
        let mut exposed = [false; N];
        for (i, &j) in mates.iter().enumerate() {
            if i == j {
                exposed[i / 4] = true;
            } else {
                adjacency[i / 4][j / 4] += 1;
            }
        }
        let mut colour = adjacency;
        for row in &mut colour[..n] {
            row[..n].sort_unstable();
        }
        let mut base: Vec<_> = (0..n).filter(|&v| exposed[v]).collect();
        let boundary = base.len();
        base.extend((0..n).filter(|&v| !exposed[v]));
        Self {
            adjacency,
            colour,
            base,
            boundary,
        }
    }

    fn extends(&self, depth: usize, p: &[usize; N], w: usize) -> bool {
        let v = self.base[depth];
        self.colour[v] == self.colour[w]
            && self.adjacency[v][v] == self.adjacency[w][w]
            && self.base[..depth]
                .iter()
                .all(|&u| self.adjacency[u][v] == self.adjacency[p[u]][w])
    }

    fn complete(&self, depth: usize, used: u16, p: &mut [usize; N]) -> bool {
        if depth == self.base.len() {
            return true;
        }
        let v = self.base[depth];
        for &w in &self.base {
            if used & (1 << w) == 0 && self.extends(depth, p, w) {
                p[v] = w;
                if self.complete(depth + 1, used | (1 << w), p) {
                    return true;
                }
            }
        }
        false
    }
}

impl Data {
    fn prepare(&mut self) {
        // Fixed points are local placeholders for open legs.
        let mates: Vec<_> = self
            .mates
            .iter()
            .enumerate()
            .map(|(i, m)| m.unwrap_or(i))
            .collect();
        let search = Search::new(&mates);
        let mut fixed = 0u16;
        let mut p: [usize; N] = std::array::from_fn(|i| i);
        for (depth, &v) in search.base.iter().enumerate() {
            let mut size = 1u128;
            for &w in &search.base[depth + 1..] {
                if search.extends(depth, &p, w) {
                    p[v] = w;
                    if search.complete(depth + 1, fixed | (1 << w), &mut p) {
                        size += 1;
                        self.generators.push(lift(&mates, &p));
                    }
                }
            }
            self.order *= size;
            if depth >= search.boundary {
                self.kernel *= size;
            }
            fixed |= 1 << v;
            p[v] = v;
        }
        // Adjacent exchanges generate each symmetric group. A loop also
        // has an independent reversal. A free slot has no far endpoint.
        let id: Vec<_> = (0..mates.len()).collect();
        for v in 0..mates.len() / 4 {
            let mut last = [None; N + 1];
            let mut count = [0u128; N + 1];
            for i in 4 * v..4 * v + 4 {
                let j = mates[i];
                if j < i {
                    continue;
                }
                let bucket = if j == i { N } else { j / 4 };
                if bucket == v {
                    let mut flip = id.clone();
                    flip.swap(i, j);
                    self.generators.push(flip);
                    self.order *= 2;
                    self.kernel *= 2;
                }
                if let Some(k) = last[bucket] {
                    let mut swap = id.clone();
                    swap.swap(i, k);
                    if j != i {
                        swap.swap(j, mates[k]);
                    }
                    self.generators.push(swap);
                }
                last[bucket] = Some(i);
                count[bucket] += 1;
                self.order *= count[bucket];
                if j != i {
                    self.kernel *= count[bucket];
                }
            }
        }
    }
}
