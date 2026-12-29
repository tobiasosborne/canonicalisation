//! Tensors, index types and indices by name.

use std::collections::HashMap;
use std::fmt;

use super::{
    Canonical, Certified, Declarations, Factor, Grade, Metric, Monomial, Name, Space, TensorError,
    TensorKind,
};
use crate::Sign;
use crate::blocks::SlotMove;

/// Declarations by name, with a parser and printer for products.
///
/// A product is written as `F(a, -b) p(b)`. Factors are separated by spaces
/// or `*`, and a tensor without slots may omit its parentheses. A minus sign
/// marks a lower index. An index name that was not declared is a dummy. It has
/// to occur twice, and one of its ends has to be lower unless the metric is
/// symmetric.
///
/// Names consist of letters, digits, `_` and `'`. For an index with a metric
/// the canonical form writes the first end of a pair as the upper one.
///
/// A declared name stands for itself wherever it occurs, whether it is
/// marked as lower or not. Declare `a` and `a_low` if both are needed.
#[derive(Clone, Debug, Default)]
pub struct Algebra {
    types: Vec<String>,
    tensors: Vec<String>,
    names: Vec<String>,
    declarations: Declarations,
}

impl Algebra {
    /// Starts without any declarations.
    pub fn new() -> Self {
        Self::default()
    }

    /// Gives numbered names to numeric declarations. The types are called
    /// `t0`, `t1` and so on, the tensors `T0`, and the names `n0`.
    ///
    /// # Errors
    ///
    /// Returns the errors of [`Space::new`].
    pub fn numbered(declarations: Declarations) -> Result<Self, TensorError> {
        Space::new(declarations.clone())?;
        let number = |letter: &str, count| (0..count).map(|i| format!("{letter}{i}")).collect();
        Ok(Self {
            types: number("t", declarations.types.len()),
            tensors: number("T", declarations.kinds.len()),
            names: number("n", declarations.names.len()),
            declarations,
        })
    }

    /// Declares an index type.
    ///
    /// # Errors
    ///
    /// Rejects a name that is malformed or already used for a type.
    pub fn index_type(&mut self, name: &str, metric: Metric) -> Result<(), TensorError> {
        declare(&mut self.types, name)?;
        self.declarations.types.push(metric);
        Ok(())
    }

    /// Declares a tensor with the type of each slot and its slot symmetry.
    ///
    /// # Errors
    ///
    /// Rejects a name that is malformed or already used for a tensor,
    /// undeclared types, and moves that do not fit the slots.
    pub fn tensor(
        &mut self,
        name: &str,
        slots: &[&str],
        moves: Vec<SlotMove>,
        grade: Grade,
    ) -> Result<(), TensorError> {
        self.add_tensor(name, slots, moves, grade, false)
    }

    /// Declares an operator, whose order among all operators matters.
    ///
    /// # Errors
    ///
    /// Returns the same errors as [`Self::tensor`].
    pub fn operator(
        &mut self,
        name: &str,
        slots: &[&str],
        moves: Vec<SlotMove>,
        grade: Grade,
    ) -> Result<(), TensorError> {
        self.add_tensor(name, slots, moves, grade, true)
    }

    fn add_tensor(
        &mut self,
        name: &str,
        slots: &[&str],
        moves: Vec<SlotMove>,
        grade: Grade,
        ordered: bool,
    ) -> Result<(), TensorError> {
        let kind = TensorKind {
            slots: slots
                .iter()
                .map(|slot| self.find_type(slot))
                .collect::<Result<_, _>>()?,
            moves,
            grade,
            ordered,
        };
        // Check the moves before anything is added.
        Space::new(Declarations {
            types: self.declarations.types.clone(),
            kinds: vec![kind.clone()],
            names: Vec::new(),
        })?;
        declare(&mut self.tensors, name)?;
        self.declarations.kinds.push(kind);
        Ok(())
    }

    /// Declares a free index. It occurs exactly once in every product.
    ///
    /// # Errors
    ///
    /// Rejects an undeclared type and a name that is malformed or already
    /// used for an index.
    pub fn free(&mut self, name: &str, index_type: &str) -> Result<(), TensorError> {
        self.add_name(name, index_type, false)
    }

    /// Declares a definite component such as `0`. It can occur any number of
    /// times and is never summed over.
    ///
    /// # Errors
    ///
    /// Returns the same errors as [`Self::free`].
    pub fn component(&mut self, name: &str, index_type: &str) -> Result<(), TensorError> {
        self.add_name(name, index_type, true)
    }

    fn add_name(
        &mut self,
        name: &str,
        index_type: &str,
        component: bool,
    ) -> Result<(), TensorError> {
        let index_type = self.find_type(index_type)?;
        declare(&mut self.names, name)?;
        self.declarations.names.push(Name {
            index_type,
            component,
        });
        Ok(())
    }

    fn find_type(&self, name: &str) -> Result<usize, TensorError> {
        find(&self.types, name)
            .ok_or_else(|| TensorError::Notation(format!("unknown index type {name}")))
    }

    /// Returns the numeric declarations, in the order in which they were made.
    pub fn declarations(&self) -> &Declarations {
        &self.declarations
    }

    /// Reads a product.
    ///
    /// # Errors
    ///
    /// Returns [`TensorError::Notation`] for malformed text, unknown tensors, a
    /// wrong number of indices, or a dummy that does not occur in a matching
    /// pair. Free indices are checked by the solvers.
    pub fn parse(&self, product: &str) -> Result<Monomial, TensorError> {
        let fail = |message: String| Err(TensorError::Notation(message));
        let mut factors: Vec<(usize, Vec<Index>)> = Vec::new();
        let mut rest = product.trim_start();
        while !rest.is_empty() {
            let end = rest.find(|c| !is_name_char(c)).unwrap_or(rest.len());
            let (name, after) = rest.split_at(end);
            let Some(kind) = find(&self.tensors, name) else {
                return fail(format!("unknown tensor {:?}", first_word(rest)));
            };
            rest = after.trim_start();
            let mut indices = Vec::new();
            if let Some(list) = rest.strip_prefix('(') {
                let Some((list, after)) = list.split_once(')') else {
                    return fail(format!("the indices of {name} are not closed"));
                };
                rest = after.trim_start();
                if !list.trim().is_empty() {
                    for item in list.split(',') {
                        indices.push(read_index(item)?);
                    }
                }
            }
            let rank = self.declarations.kinds[kind].slots.len();
            if indices.len() != rank {
                return fail(format!(
                    "{name} has {rank} slots but {} indices",
                    indices.len()
                ));
            }
            factors.push((kind, indices));
            if let Some(after) = rest.strip_prefix('*') {
                rest = after.trim_start();
                if rest.is_empty() {
                    return fail("a factor is missing after *".into());
                }
            }
        }
        self.join(&factors)
    }

    /// Pairs up the dummies and numbers all labels.
    fn join(&self, factors: &[(usize, Vec<Index>)]) -> Result<Monomial, TensorError> {
        let types = &self.declarations.types;
        // Each dummy with its type, its number in it, and its ends so far.
        let mut dummies: HashMap<&str, (usize, usize, Vec<bool>)> = HashMap::new();
        let mut pairs = vec![0; types.len()];
        for (kind, indices) in factors {
            for (index, &index_type) in indices.iter().zip(&self.declarations.kinds[*kind].slots) {
                if find(&self.names, &index.name).is_some() {
                    continue;
                }
                let dummy = dummies.entry(&index.name).or_insert_with(|| {
                    pairs[index_type] += 1;
                    (index_type, pairs[index_type] - 1, Vec::new())
                });
                if dummy.0 != index_type {
                    return Err(TensorError::Notation(format!(
                        "{} joins the index types {} and {}",
                        index.name, self.types[dummy.0], self.types[index_type]
                    )));
                }
                dummy.2.push(index.lower);
            }
        }
        for (name, (index_type, _, ends)) in &dummies {
            let paired = match ends[..] {
                [first, second] => types[*index_type] == Metric::Symmetric || first != second,
                _ => false,
            };
            if !paired {
                return Err(TensorError::Notation(format!(
                    "{name} is not declared and is not an upper and a lower index"
                )));
            }
        }

        let count = self.names.len();
        let mut bases = vec![count];
        for pairs in &pairs {
            bases.push(bases[bases.len() - 1] + 2 * pairs);
        }
        let mut seen: HashMap<&str, bool> = HashMap::new();
        let factors = factors
            .iter()
            .map(|(kind, indices)| Factor {
                kind: *kind,
                labels: indices
                    .iter()
                    .map(|index| {
                        if let Some(name) = find(&self.names, &index.name) {
                            return name;
                        }
                        let (index_type, number, ends) = &dummies[&index.name[..]];
                        // With a symmetric metric both ends can look alike.
                        let second = seen.insert(&index.name, true).is_some();
                        let lower = if ends[0] == ends[1] {
                            second
                        } else {
                            index.lower
                        };
                        bases[*index_type] + 2 * number + usize::from(lower)
                    })
                    .collect(),
            })
            .collect();
        Ok(Monomial { pairs, factors })
    }

    /// Reads a product and finds its canonical form.
    ///
    /// # Errors
    ///
    /// Returns the errors of [`Self::parse`] and [`Space::canonicalise`].
    pub fn canonicalise(&self, product: &str, node_budget: usize) -> Result<Term, TensorError> {
        let result = self
            .space()?
            .canonicalise(&self.parse(product)?, node_budget)?;
        Ok(Term {
            text: self.write_signed(result.sign(), result.monomial()),
            result,
        })
    }

    /// Reads a product and finds its canonical form with evidence.
    ///
    /// # Errors
    ///
    /// Returns the errors of [`Self::parse`] and [`Space::certify`].
    pub fn certify(&self, product: &str, node_budget: usize) -> Result<Certified, TensorError> {
        self.space()?.certify(&self.parse(product)?, node_budget)
    }

    /// Checks the declarations once, for use with many monomials.
    ///
    /// # Errors
    ///
    /// Returns the errors of [`Space::new`]. Declarations made through this
    /// type have already passed its checks.
    pub fn space(&self) -> Result<Space, TensorError> {
        Space::new(self.declarations.clone())
    }

    /// Writes a product. Dummies are called `d0`, `d1` and so on, leaving out
    /// declared names. Without factors the product is `1`.
    ///
    /// The monomial has to fit the declarations.
    pub fn write(&self, monomial: &Monomial) -> String {
        if monomial.factors.is_empty() {
            return "1".into();
        }
        let metrics: Vec<_> = self
            .declarations
            .types
            .iter()
            .zip(&monomial.pairs)
            .flat_map(|(&metric, &pairs)| std::iter::repeat_n(metric, pairs))
            .collect();
        let dummies: Vec<_> = (0..)
            .map(|number| format!("d{number}"))
            .filter(|name| find(&self.names, name).is_none())
            .take(metrics.len())
            .collect();
        let factors: Vec<_> = monomial
            .factors
            .iter()
            .map(|factor| {
                let indices: Vec<_> = factor
                    .labels
                    .iter()
                    .map(|&label| match label.checked_sub(self.names.len()) {
                        None => self.names[label].clone(),
                        // A symmetric metric makes the position irrelevant.
                        Some(end) if end % 2 == 1 && metrics[end / 2] != Metric::Symmetric => {
                            format!("-{}", dummies[end / 2])
                        }
                        Some(end) => dummies[end / 2].clone(),
                    })
                    .collect();
                let name = &self.tensors[factor.kind];
                if indices.is_empty() {
                    name.clone()
                } else {
                    format!("{name}({})", indices.join(", "))
                }
            })
            .collect();
        factors.join(" ")
    }

    /// Writes a product with its sign, or `0`.
    pub fn write_signed(&self, sign: Sign, monomial: &Monomial) -> String {
        match sign {
            Sign::Zero => "0".into(),
            Sign::Positive => self.write(monomial),
            Sign::Negative => format!("-{}", self.write(monomial)),
        }
    }
}

/// A canonical form with its notation, which [`fmt::Display`] prints.
#[derive(Clone, Debug)]
pub struct Term {
    text: String,
    result: Canonical,
}

impl Term {
    /// Returns the sign, which is zero if the product vanishes.
    pub fn sign(&self) -> Sign {
        self.result.sign()
    }

    /// Returns the full result.
    pub fn result(&self) -> &Canonical {
        &self.result
    }
}

impl fmt::Display for Term {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.text)
    }
}

struct Index {
    name: String,
    lower: bool,
}

fn read_index(item: &str) -> Result<Index, TensorError> {
    let item = item.trim();
    let (name, lower) = match item.strip_prefix('-') {
        Some(name) => (name.trim_start(), true),
        None => (item, false),
    };
    if is_name(name) {
        Ok(Index {
            name: name.into(),
            lower,
        })
    } else {
        Err(TensorError::Notation(format!("{item:?} is not an index")))
    }
}

fn first_word(text: &str) -> &str {
    text.split_whitespace().next().unwrap_or(text)
}

fn is_name_char(c: char) -> bool {
    c.is_alphanumeric() || c == '_' || c == '\''
}

fn is_name(name: &str) -> bool {
    !name.is_empty() && name.chars().all(is_name_char)
}

fn find(names: &[String], name: &str) -> Option<usize> {
    names.iter().position(|known| known == name)
}

fn declare(names: &mut Vec<String>, name: &str) -> Result<(), TensorError> {
    if !is_name(name) {
        return Err(TensorError::Notation(format!("{name:?} is not a name")));
    }
    if find(names, name).is_some() {
        return Err(TensorError::Notation(format!("{name} is already declared")));
    }
    names.push(name.into());
    Ok(())
}
