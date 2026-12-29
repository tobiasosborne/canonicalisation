//! Local symmetry types of four-slot vertices.

/// A symmetry type for the four slots of every vertex.
///
/// A vertex carries a rational representation `W` of the permutations of its
/// slots. The type determines `W` up to isomorphism and also states whether an
/// edge may join two slots of the same vertex.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct Vertex {
    multiplicities: [u32; 5],
    loops: bool,
}

// Values on the cycle types 1111, 211, 22, 31 and 4 for the irreducible
// representations labelled by the partitions 4, 31, 22, 211 and 1111.
const CHARACTERS: [[i64; 5]; 5] = [
    [1, 1, 1, 1, 1],
    [3, 1, -1, 0, -1],
    [2, 0, 2, -1, 0],
    [3, -1, -1, 0, 1],
    [1, -1, 1, 1, -1],
];

/// The number of permutations of each cycle type, in the order above.
const CLASS_SIZES: [i64; 5] = [1, 6, 3, 8, 6];

impl Vertex {
    /// Fully interchangeable slots, as in the scalar quartic interaction.
    pub const SCALAR: Self = Self::from_multiplicities([1, 0, 0, 0, 0]);

    /// The curvature symmetry `(2, 2)`, which includes the Bianchi identity.
    pub const RIEMANN: Self = Self::from_multiplicities([0, 0, 1, 0, 0]);

    /// The curvature symmetry with every contraction inside a factor removed.
    pub const WEYL: Self = Self::RIEMANN.without_loops();

    /// Constructs a sum of irreducible representations of the slot permutations.
    ///
    /// The entries give the multiplicities for the partitions `(4)`, `(3, 1)`,
    /// `(2, 2)`, `(2, 1, 1)` and `(1, 1, 1, 1)`, in that order. Loops are allowed.
    pub const fn from_multiplicities(multiplicities: [u32; 5]) -> Self {
        Self {
            multiplicities,
            loops: true,
        }
    }

    /// Forbids every edge that joins two slots of one vertex.
    pub const fn without_loops(self) -> Self {
        Self {
            loops: false,
            ..self
        }
    }

    /// Returns the multiplicities passed to [`Vertex::from_multiplicities`].
    pub const fn multiplicities(&self) -> [u32; 5] {
        self.multiplicities
    }

    /// Returns whether an edge may join two slots of one vertex.
    pub const fn allows_loops(&self) -> bool {
        self.loops
    }

    /// Returns the dimension of the representation of the slot permutations.
    pub fn local_dimension(&self) -> u64 {
        self.character()[0] as u64
    }

    /// Returns the character on the cycle types 1111, 211, 22, 31 and 4.
    pub(super) fn character(&self) -> [i64; 5] {
        let mut character = [0; 5];
        for (row, &multiplicity) in CHARACTERS.iter().zip(&self.multiplicities) {
            for (value, &entry) in character.iter_mut().zip(row) {
                *value += i64::from(multiplicity) * entry;
            }
        }
        character
    }

    pub(super) fn monomials(&self) -> Monomials {
        let character = self.character();
        let [p1111, p211, p22, p31, p4] =
            std::array::from_fn(|index| CLASS_SIZES[index] * character[index]);
        let mut monomials = Monomials {
            p1111,
            p211,
            p22,
            p31,
            p4,
            p11: 0,
            p2: 0,
            unit: 0,
        };
        if !self.loops {
            // Alternating sum over sets of loops invariant under the slot permutation.
            monomials.p11 = -(6 * p1111 + p211);
            monomials.p2 = -(p211 + 2 * p22);
            monomials.unit = 3 * p1111 + p211 - p22 - p4;
        }
        monomials
    }
}

/// The local cycle polynomial, multiplied by 24.
///
/// The field `p211` is the coefficient of `p_1^2 p_2`, and so on. The last
/// three fields vanish unless loops are forbidden.
#[derive(Clone, Copy, Debug)]
pub(super) struct Monomials {
    pub(super) p1111: i64,
    pub(super) p211: i64,
    pub(super) p22: i64,
    pub(super) p31: i64,
    pub(super) p4: i64,
    pub(super) p11: i64,
    pub(super) p2: i64,
    pub(super) unit: i64,
}
