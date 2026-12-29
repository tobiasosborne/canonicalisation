//! Exact braid group matrices and the Jones polynomial at a fifth root of unity.
//!
//! Fuse `n` copies of an object from the left. The basis vectors are paths
//! `1 = x₀, x₁, …, xₙ` with `xᵢ` a channel of `xᵢ₋₁` and the object. Crossing
//! strands `i` and `i + 1` changes only `xᵢ`, by the matrix
//!
//! ```text
//! B = F^{x b b}_z · diag(R^{bb}_f) · (F^{x b b}_z)⁻¹,    x = xᵢ₋₁, z = xᵢ₊₁.
//! ```
//!
//! Matrices act on row vectors, so a word is a product in written order. The
//! weighted trace of the matrix of a braid, corrected for its writhe, depends
//! only on the oriented link obtained by closing the braid. For `τ` it is
//! `d V(t)` with `V` the Jones polynomial, `t = z` and `√t = z³`.
//!
//! The number of paths grows like `φⁿ`. Every entry point takes a path budget.

use std::collections::BTreeMap;

use crate::fusion::{FusionError, Scalar};

use super::{BraidedSystem, FibonacciError, ModularData, Pentagonal, TAU, braided};

/// A word in the braid group generators and their inverses.
///
/// The crossing `i > 0` exchanges strands `i` and `i + 1` with `R`. The crossing
/// `-i` is its inverse. Strands are numbered from one.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub struct BraidWord {
    strands: usize,
    crossings: Vec<i32>,
}

impl BraidWord {
    /// Constructs a word.
    ///
    /// # Errors
    ///
    /// Every crossing must be nonzero with absolute value below `strands`,
    /// and its inverse must also fit in `i32`.
    pub fn new(
        strands: usize,
        crossings: impl IntoIterator<Item = i32>,
    ) -> Result<Self, FibonacciError> {
        let crossings: Vec<i32> = crossings.into_iter().collect();
        let valid = |&c: &i32| c != 0 && c != i32::MIN && (c.unsigned_abs() as usize) < strands;
        match crossings.iter().position(|c| !valid(c)) {
            Some(position) => Err(FibonacciError::InvalidCrossing {
                position,
                crossing: crossings[position],
            }),
            None => Ok(Self { strands, crossings }),
        }
    }

    /// Returns the number of strands.
    pub fn strands(&self) -> usize {
        self.strands
    }

    /// Returns the crossings in order.
    pub fn crossings(&self) -> &[i32] {
        &self.crossings
    }

    /// Returns the number of positive crossings minus the number of negative ones.
    pub fn writhe(&self) -> i64 {
        self.crossings.iter().map(|c| i64::from(c.signum())).sum()
    }

    /// Exchanges over- and undercrossings.
    pub fn mirror(&self) -> Self {
        Self {
            strands: self.strands,
            crossings: self.crossings.iter().map(|c| -c).collect(),
        }
    }
}

/// The braid matrix at one interior position, for fixed neighbours.
struct Local<S> {
    channels: Vec<usize>,
    /// The matrices of the crossing and of its inverse.
    matrices: [Vec<Vec<S>>; 2],
}

/// The fusion paths of `strands` copies of one object with a fixed end.
struct Paths(Vec<Vec<usize>>);

impl<S: Scalar> BraidedSystem<S> {
    fn local(&self, label: usize, x: usize, z: usize) -> Result<Option<Local<S>>, FibonacciError> {
        let legs = [x, label, label, z];
        let Some(block) = self.fusion().ring().block(legs) else {
            return Ok(None);
        };
        let matrix = self.fusion().matrix(legs);
        let inverse = self.fusion().inverse_matrix(legs)?;
        let (Some(matrix), Some(inverse)) = (matrix, inverse) else {
            return Err(FibonacciError::InconsistentFusion);
        };
        let size = block.dimension();
        let mut matrices = [(); 2].map(|()| vec![vec![S::zero(); size]; size]);
        for (middle, &f) in block.right.iter().enumerate() {
            let phase = self.symbol([label, label, f]);
            let phase = phase.ok_or(FusionError::Inadmissible)?;
            for (matrix_out, phase) in matrices
                .iter_mut()
                .zip([phase.clone(), phase.try_inverse()?])
            {
                for (target, source) in matrix_out.iter_mut().zip(&matrix) {
                    let left = source[middle].try_mul(&phase)?;
                    for (value, right) in target.iter_mut().zip(&inverse[middle]) {
                        *value = value.try_add(&left.try_mul(right)?)?;
                    }
                }
            }
        }
        Ok(Some(Local {
            channels: block.left.clone(),
            matrices,
        }))
    }

    /// Lists the paths `x₀, …, xₙ` that end at `total`.
    fn paths(
        &self,
        label: usize,
        total: usize,
        strands: usize,
        budget: usize,
    ) -> Result<Paths, FibonacciError> {
        let ring = self.fusion().ring();
        for label in [label, total] {
            if label >= ring.rank() {
                let rank = ring.rank();
                return Err(FusionError::LabelOutOfBounds { label, rank }.into());
            }
        }
        // Count paths back from the target. Only the support of past rows
        // is needed for enumeration. Even usize::MAX is below our sentinel.
        let cap = budget as u128 + 1;
        let mut counts = vec![0_u128; ring.rank()];
        counts[total] = 1;
        let mut possible = Vec::new();
        if strands > isize::MAX as usize / size_of::<Vec<bool>>() {
            return Err(FibonacciError::CapacityExceeded);
        }
        for _ in 0..strands {
            // Each product is nonempty, so every later minimum is at
            // least this large. Avoid allocating the full suffix table.
            if counts.iter().all(|&x| x == cap) {
                return Err(FibonacciError::PathBudgetExceeded { budget });
            }
            possible.push(counts.iter().map(|&x| x != 0).collect::<Vec<_>>());
            counts = (0..ring.rank())
                .map(|x| {
                    ring.fuse(x, label)
                        .iter()
                        .fold(0, |sum, &y| (sum + counts[y]).min(cap))
                })
                .collect();
        }
        if counts[0] == cap {
            return Err(FibonacciError::PathBudgetExceeded { budget });
        }
        if counts[0] == 0 {
            return Ok(Paths(Vec::new()));
        }
        let size = counts[0] as usize;
        if size
            .checked_mul(size)
            .and_then(|cells| cells.checked_mul(size_of::<S>().max(1)))
            .is_none_or(|bytes| bytes > isize::MAX as usize)
        {
            return Err(FibonacciError::CapacityExceeded);
        }
        let mut paths = vec![vec![0]];
        for (step, support) in possible.iter().rev().enumerate() {
            let mut longer = Vec::new();
            for path in &paths {
                for &y in ring.fuse(path[step], label) {
                    if support[y] {
                        longer.push([&path[..], &[y]].concat());
                    }
                }
            }
            paths = longer;
        }
        Ok(Paths(paths))
    }

    /// Returns the matrix of a braid on the fusion space of `strands` copies of
    /// `label` with the given total. Rows and columns are paths in lexicographic
    /// order.
    ///
    /// The matrices represent the braid group when the F- and R-symbols are
    /// consistent.
    ///
    /// # Errors
    ///
    /// Requires valid labels, invertible symbols and at most `budget` paths.
    /// Reports overflow.
    pub fn braid_matrix(
        &self,
        label: usize,
        total: usize,
        word: &BraidWord,
        budget: usize,
    ) -> Result<Vec<Vec<S>>, FibonacciError> {
        let Paths(paths) = self.paths(label, total, word.strands, budget)?;
        let index: BTreeMap<&[usize], usize> =
            paths.iter().enumerate().map(|(i, p)| (&p[..], i)).collect();
        let rank = self.fusion().ring().rank();
        let mut locals = Vec::with_capacity(rank * rank);
        for x in 0..rank {
            for z in 0..rank {
                locals.push(self.local(label, x, z)?);
            }
        }

        // For each generator, list the entries of every row once.
        let mut generators = BTreeMap::new();
        for &crossing in &word.crossings {
            if generators.contains_key(&crossing) {
                continue;
            }
            let i = crossing.unsigned_abs() as usize;
            let mut rows = Vec::with_capacity(paths.len());
            for path in &paths {
                let local = locals[path[i - 1] * rank + path[i + 1]]
                    .as_ref()
                    .ok_or(FusionError::Inadmissible)?;
                let matrix = &local.matrices[usize::from(crossing < 0)];
                let row = local.channels.iter().position(|&y| y == path[i]);
                let row = &matrix[row.ok_or(FusionError::Inadmissible)?];
                let mut target = path.clone();
                let mut entries = Vec::with_capacity(row.len());
                for (&y, value) in local.channels.iter().zip(row) {
                    if !value.is_zero() {
                        target[i] = y;
                        entries.push((index[&target[..]], value.clone()));
                    }
                }
                rows.push(entries);
            }
            generators.insert(crossing, rows);
        }

        let size = paths.len();
        let mut product = Vec::with_capacity(size);
        for start in 0..size {
            let mut state = vec![S::zero(); size];
            state[start] = S::one();
            for crossing in &word.crossings {
                let mut next = vec![S::zero(); size];
                for (amplitude, entries) in state.iter().zip(&generators[crossing]) {
                    if amplitude.is_zero() {
                        continue;
                    }
                    for (target, value) in entries {
                        next[*target] = next[*target].try_add(&amplitude.try_mul(value)?)?;
                    }
                }
                state = next;
            }
            product.push(state);
        }
        Ok(product)
    }

    /// Returns the framing-independent invariant of the closure of a braid.
    ///
    /// This is `θ^{-w} Σ_t d_t tr_t(word)` with `w` the writhe. One strand gives
    /// the quantum dimension.
    ///
    /// # Errors
    ///
    /// As for [`Self::braid_matrix`]. The budget applies to each total. The
    /// modular data must agree with the fusion rules and braiding.
    pub fn closure(
        &self,
        data: &ModularData<S>,
        label: usize,
        word: &BraidWord,
        budget: usize,
    ) -> Result<S, FibonacciError> {
        data.check_source(self)?;
        let mut trace = S::zero();
        for (total, dimension) in data.dimensions().iter().enumerate() {
            let matrix = self.braid_matrix(label, total, word, budget)?;
            for (i, row) in matrix.iter().enumerate() {
                trace = trace.try_add(&row[i].try_mul(dimension)?)?;
            }
        }
        let framing = data.twists()[label].try_pow(-word.writhe())?;
        Ok(trace.try_mul(&framing)?)
    }
}

/// Returns the Jones polynomial of the closed braid at `t = ζ^k`, `√t = ζ^{3k}`.
///
/// The normalisation is `V(unknot) = 1` with the skein relation
/// `t⁻¹ V(L₊) - t V(L₋) = (√t - 1/√t) V(L₀)`. Positive crossings are those of
/// `L₊`. Returns `None` if five divides `k`.
///
/// # Errors
///
/// Each fusion space may have at most `budget` paths. Reports overflow.
///
/// ```
/// use canonicalisation::fibonacci::{BraidWord, Pentagonal, links::jones};
/// use canonicalisation::fusion::Scalar;
///
/// // The trefoil has V(t) = t + t³ - t⁴.
/// let trefoil = BraidWord::new(2, [1, 1, 1])?;
/// let [t, t3, t4] = [1, 3, 4].map(Pentagonal::root);
/// let expected = t.try_add(&t3)?.try_add(&t4.negated())?;
/// assert_eq!(jones(&trefoil, 1, 100)?, Some(expected));
/// # Ok::<(), canonicalisation::fibonacci::FibonacciError>(())
/// ```
pub fn jones(
    word: &BraidWord,
    k: i64,
    budget: usize,
) -> Result<Option<Pentagonal>, FibonacciError> {
    let Some(system) = braided(k) else {
        return Ok(None);
    };
    let data = ModularData::fibonacci(&system)?;
    let value = system.closure(&data, TAU, word, budget)?;
    Ok(Some(value.try_div(&data.dimensions()[TAU])?))
}
