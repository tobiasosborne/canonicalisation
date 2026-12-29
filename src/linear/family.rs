//! Finite families of vectors in a quotient.

use super::{Error, Quotient, Rational, System, Vector};

/// The span of finitely many classes in a [`Quotient`].
///
/// This answers whether a family is independent, whether it spans, which
/// relations it satisfies, and how to write other classes in terms of it.
///
/// ```
/// use canonicalisation::linear::{System, Vector};
///
/// // Three vectors in a plane, with x0 + x1 + x2 = 0.
/// let mut system = System::new(3);
/// system.push(&Vector::new([(0, 1), (1, 1), (2, 1)]))?;
/// let quotient = system.solve();
///
/// let sum = Vector::new([(0, 1), (1, 1)]);
/// let difference = Vector::new([(0, 1), (1, -1)]);
/// let family = quotient.family(&[sum, difference])?;
/// assert!(family.is_independent() && family.spans());
/// let coordinates = family.coordinates(&quotient, &Vector::unit(2))?;
/// assert_eq!(coordinates, Some(Vector::new([(0, -1)])));
/// # Ok::<(), canonicalisation::linear::Error>(())
/// ```
#[derive(Clone, Debug)]
pub struct Family {
    size: usize,
    // Basis columns of the ambient quotient.
    basis: Vec<usize>,
    // Columns are the members, followed by the basis. Each equation states
    // the normal form of a member.
    quotient: Quotient,
}

impl Quotient {
    /// Analyses the classes of some vectors.
    ///
    /// # Errors
    ///
    /// Rejects an entry outside the columns.
    pub fn family(&self, members: &[Vector]) -> Result<Family, Error> {
        let basis: Vec<usize> = self.basis().collect();
        let size = members.len();
        let mut system = System::new(size + basis.len());
        for (i, member) in members.iter().enumerate() {
            let form = shift(&self.normal_form(member)?, &basis, size);
            system.push(&(&form - &Vector::unit(i)))?;
        }
        Ok(Family {
            size,
            basis,
            quotient: system.solve(),
        })
    }
}

/// Moves a vector on the basis columns to the last columns of a family.
fn shift(form: &Vector, basis: &[usize], size: usize) -> Vector {
    form.terms()
        .iter()
        .map(|(c, v)| (size + basis.partition_point(|b| b < c), v.clone()))
        .collect()
}

impl Family {
    /// The number of members.
    pub fn len(&self) -> usize {
        self.size
    }

    /// Whether there are no members.
    pub fn is_empty(&self) -> bool {
        self.size == 0
    }

    /// The dimension of the span.
    pub fn rank(&self) -> usize {
        self.independent().count()
    }

    /// The members that are not a combination of earlier members.
    pub fn independent(&self) -> impl Iterator<Item = usize> + '_ {
        self.quotient.basis().take_while(|&c| c < self.size)
    }

    /// Whether no member is a combination of the others.
    pub fn is_independent(&self) -> bool {
        self.rank() == self.size
    }

    /// Whether every class is a combination of members.
    pub fn spans(&self) -> bool {
        self.rank() == self.basis.len()
    }

    /// A basis of the relations between the members, indexed by member. Each
    /// states that a member is a combination of earlier independent ones.
    pub fn relations(&self) -> Vec<Vector> {
        (0..self.size)
            .filter(|&i| !self.quotient.is_basis(i))
            .map(|i| {
                let unit = Vector::unit(i);
                let form = self.quotient.normal_form(&unit).expect("a valid column");
                &unit - &form
            })
            .collect()
    }

    /// Coefficients of independent members with the same class as `vector`,
    /// or `None` if the span does not contain it.
    ///
    /// # Errors
    ///
    /// Rejects an entry outside the columns of `quotient`. This must be the
    /// quotient in which the family was analysed.
    pub fn coordinates(
        &self,
        quotient: &Quotient,
        vector: &Vector,
    ) -> Result<Option<Vector>, Error> {
        if quotient.dimension() != self.basis.len()
            || !self.basis.iter().all(|&column| quotient.is_basis(column))
        {
            return Err(Error::Foreign);
        }
        let form = shift(&quotient.normal_form(vector)?, &self.basis, self.size);
        let form = self.quotient.normal_form(&form)?;
        let inside = |term: (usize, &Rational)| term.0 < self.size;
        Ok(form.leading().is_none_or(inside).then_some(form))
    }
}
