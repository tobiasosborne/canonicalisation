//! Glue open quartic pieces and read the same topology in three ways.
//!
//! The object acted on is a closed slot matching. The full group can move
//! the cut. Its subgroup preserving **each** side acts on a marked gluing.
//! A negative sign that moves a leg of an open piece does not force zero.
//!
//! ```
//! use canonicalisation::{Sign, glued::Gluing};
//! let g = Gluing::new(&[None; 4], &[None; 4], &[0, 1, 2, 3])?;
//! let a = g.analyse()?;
//! assert_eq!((a.matchings(), a.marked_order(), a.placements()), (24, 24, 2));
//! assert_eq!(a.topology().flag_order(), 48);
//! assert_eq!(a.alternating(), Sign::Positive);
//! assert_eq!(a.exchange(), Sign::Zero);
//! assert_eq!(a.marked_mixed(), Sign::Zero);
//! assert_eq!(a.masks(), &[1]);
//! assert_eq!(a.coordinates()[0].numerator, -2);
//! # Ok::<(), Box<dyn std::error::Error>>(())
//! ```
//!
//! The stable curvature quotient imposes the four relations of
//! [`crate::quartic`]. All generators and transports are pushforwards.

mod incidence;
mod marked;
mod piece;
mod protocol;

pub use piece::Piece;

use crate::Sign;
use crate::answer::{Canon, Convention, FlagCanon, Size};
use crate::quartic::{self, CurvatureBasis, Fraction, MAX_DEGREE, MonomialError, Topology};
use std::fmt;

/// Validation or exact arithmetic failed. No partial answer is returned.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Error {
    /// The number of slots is not a multiple of four.
    Length(usize),
    /// The total degree exceeds [`MAX_DEGREE`].
    Degree(usize),
    /// A slot has an out-of-range, self, or nonreciprocal mate.
    Mate(usize),
    /// More left vertices than vertices in the supplied word.
    Cut(usize),
    /// The joining must exhaust both boundaries.
    LegCount {
        left: usize,
        right: usize,
        joining: usize,
    },
    /// A right leg is out of range or has been joined twice.
    Leg(usize),
    /// The ordinary rational coordinates could not be recovered exactly.
    Coordinates(MonomialError),
}

impl fmt::Display for Error {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Length(n) => write!(out, "{n} slots do not form quartets"),
            Self::Degree(n) => write!(out, "quartic degree {n} exceeds {MAX_DEGREE}"),
            Self::Mate(i) => write!(out, "invalid mate at slot {i}"),
            Self::Cut(k) => write!(out, "cut after vertex count {k} exceeds the graph"),
            Self::LegCount {
                left,
                right,
                joining,
            } => write!(
                out,
                "cannot join {left} left and {right} right legs with {joining} edges"
            ),
            Self::Leg(i) => write!(out, "invalid or repeated right leg {i}"),
            Self::Coordinates(e) => e.fmt(out),
        }
    }
}

impl std::error::Error for Error {}

fn degree(slots: usize) -> Result<usize, Error> {
    if slots % 4 != 0 {
        return Err(Error::Length(slots));
    }
    let n = slots / 4;
    if n > MAX_DEGREE {
        return Err(Error::Degree(n));
    }
    Ok(n)
}

fn inverse(p: &[usize]) -> Vec<usize> {
    let mut q = vec![0; p.len()];
    for (i, &j) in p.iter().enumerate() {
        q[j] = i;
    }
    q
}

fn odd(p: &[usize]) -> bool {
    let mut negative = false;
    for (i, &j) in p.iter().enumerate() {
        for &k in &p[..i] {
            negative ^= k > j;
        }
    }
    negative
}

fn slots(g: &[usize]) -> bool {
    g.chunks_exact(4).fold(false, |s, p| s ^ odd(p))
}

fn exchange(g: &[usize]) -> bool {
    odd(&marked::vertices(g))
}

fn sign(
    transport: &[usize],
    generators: &[Vec<usize>],
    negative: impl Fn(&[usize]) -> bool,
) -> Sign {
    if generators.iter().any(|g| negative(g)) {
        Sign::Zero
    } else if negative(transport) {
        Sign::Negative
    } else {
        Sign::Positive
    }
}

/// A complete joining of two ordered partial quartic matchings.
#[derive(Clone, Debug)]
pub struct Gluing {
    left: Piece,
    right: Piece,
    joining: Vec<usize>,
    mates: Vec<usize>,
}

impl Gluing {
    /// Each partial word has four slots per vertex, with local mates and
    /// `None` for free slots. In increasing order of free left slots, give
    /// the zero-based ranks of their partners among the free right slots.
    /// Use [`Piece::join`] to reuse a boundary action across many calls.
    ///
    /// # Errors
    /// Both sides and their joining must be valid, with at most
    /// [`MAX_DEGREE`] vertices in total.
    pub fn new(
        left: &[Option<usize>],
        right: &[Option<usize>],
        joining: &[usize],
    ) -> Result<Self, Error> {
        let l = degree(left.len())?;
        let r = degree(right.len())?;
        if l + r > MAX_DEGREE {
            return Err(Error::Degree(l + r));
        }
        let piece = Piece::new(left)?;
        if left == right {
            piece.join(&piece, joining)
        } else {
            piece.join(&Piece::new(right)?, joining)
        }
    }

    /// Cut a closed mate word after the first `left_vertices` quartets.
    /// Either side may be empty. Edges staying on one side become internal.
    ///
    /// # Errors
    /// Rejects an invalid cut, malformed closed matching or excessive degree.
    pub fn cut(mates: &[usize], left_vertices: usize) -> Result<Self, Error> {
        let n = degree(mates.len())?;
        if left_vertices > n {
            return Err(Error::Cut(left_vertices));
        }
        for (i, &j) in mates.iter().enumerate() {
            if i == j || mates.get(j) != Some(&i) {
                return Err(Error::Mate(i));
            }
        }
        let base = left_vertices * 4;
        let left: Vec<_> = mates[..base]
            .iter()
            .map(|&j| (j < base).then_some(j))
            .collect();
        let right: Vec<_> = mates[base..].iter().map(|&j| j.checked_sub(base)).collect();
        let mut joining = vec![0; mates.len()];
        let mut k = 0;
        for &j in &mates[base..] {
            if j < base {
                joining[j] = k;
                k += 1;
            }
        }
        let joining: Vec<_> = left
            .iter()
            .enumerate()
            .filter_map(|(i, m)| m.is_none().then_some(joining[i]))
            .collect();
        Self::new(&left, &right, &joining)
    }

    /// Prepared left side.
    pub fn left(&self) -> &Piece {
        &self.left
    }

    /// Prepared right side.
    pub fn right(&self) -> &Piece {
        &self.right
    }

    /// Right leg for each left leg.
    pub fn joining(&self) -> &[usize] {
        &self.joining
    }

    /// Closed word in caller order, left slots followed by right slots.
    pub fn mates(&self) -> &[usize] {
        &self.mates
    }

    /// Canonicalise the whole graph once. Use its flag group for both
    /// characters, the cut orbit, and the curvature quotient.
    ///
    /// # Errors
    /// Returns [`Error::Coordinates`] on failure of the exact rational solve.
    pub fn analyse(&self) -> Result<Analysis, Error> {
        let (topology, transport) = quartic::canonicalise(&self.mates).expect("validated gluing");
        let representative = topology.mates();
        let full = topology.flag_generators();
        let base = self.left.mates().len();
        let cut = transport[..base]
            .chunks_exact(4)
            .fold(0usize, |mask, row| mask | (1 << (row[0] / 4)));
        let (placements, restricted) = marked::restrict(&representative, &full, cut);

        let basis = topology.basis_from_generators(&full);
        let ordinary = basis.ordinary_basis();
        let coordinates = ordinary
            .solve(&basis.transported(&transport))
            .map_err(Error::Coordinates)?;
        let masks = ordinary.masks().to_vec();

        let pull = inverse(&transport);
        let conjugate = |mut generators: Vec<Vec<usize>>| {
            let mut row = vec![0; transport.len()];
            for g in &mut generators {
                for (i, &j) in transport.iter().enumerate() {
                    row[i] = pull[g[j]];
                }
                std::mem::swap(g, &mut row);
            }
            generators
        };
        let generators = conjugate(full);
        let marked = conjugate(restricted);
        let signs = [
            sign(&transport, &generators, slots),
            sign(&transport, &generators, exchange),
            sign(&transport, &marked, slots),
            sign(&transport, &marked, exchange),
            sign(&transport, &marked, |g| slots(&g[..base])),
        ];
        Ok(Analysis {
            left: self.left.clone(),
            right: self.right.clone(),
            topology,
            representative,
            transport,
            generators,
            marked,
            signs,
            placements,
            basis,
            masks,
            coordinates,
        })
    }
}

/// All readings of one gluing. [`Sign::Zero`] means an odd symmetry
/// forces cancellation over the rationals. A marked reading transports
/// the cut as well.
#[derive(Clone, Debug)]
pub struct Analysis {
    left: Piece,
    right: Piece,
    topology: Topology,
    representative: Vec<usize>,
    transport: Vec<usize>,
    generators: Vec<Vec<usize>>,
    marked: Vec<Vec<usize>>,
    signs: [Sign; 5],
    placements: u128,
    basis: CurvatureBasis,
    masks: Vec<usize>,
    coordinates: Vec<Fraction>,
}

/// Three readings that survive forgetting the cut. The mixed character,
/// which depends on the choice of left side, stays on [`Analysis`].
#[derive(Clone, Copy, Debug)]
pub struct Readings<'a> {
    /// Weight for identical commuting scalar vertices with factorial normalisation.
    pub scalar_weight: Fraction,
    /// Product of slot signs with commuting vertices.
    pub alternating: Sign,
    /// Vertex permutation sign with symmetric slots.
    pub exchange: Sign,
    /// Pairing space on the representative modulo the algebraic curvature identities.
    pub basis: &'a CurvatureBasis,
    /// Ordinary contractions, identified by [`Topology::monomial`] masks.
    pub masks: &'a [usize],
    /// Rational coordinates of the input in the same order as [`Self::masks`].
    pub coordinates: &'a [Fraction],
}

impl Analysis {
    /// Borrow the unmarked answer. Its stabiliser acts on the input flags.
    /// A zero in one coefficient reading leaves all transports available.
    ///
    /// ```
    /// use canonicalisation::{Sign, glued::Gluing};
    /// let g = Gluing::new(&[None; 4], &[None; 4], &[0, 1, 2, 3])?;
    /// let answer = g.analyse()?;
    /// let view = answer.canon();
    /// assert_eq!(view.coefficient().scalar_weight.denominator, 48);
    /// assert_eq!(view.coefficient().exchange, Sign::Zero);
    /// assert!(view.transports()?.contains(&[4, 5, 6, 7, 0, 1, 2, 3])?);
    /// # Ok::<(), Box<dyn std::error::Error>>(())
    /// ```
    pub fn canon(&self) -> FlagCanon<'_, Readings<'_>> {
        let order = self.topology.flag_order();
        Canon::produced(
            Convention::Quartic,
            self.representative(),
            self.transport(),
            self.generators(),
            Size::Small(order),
            Readings {
                scalar_weight: Fraction {
                    numerator: 1,
                    // The entire move group has at most 12! * 24^12 elements.
                    denominator: i128::try_from(order).expect("bounded quartic degree"),
                },
                alternating: self.alternating(),
                exchange: self.exchange(),
                basis: self.basis(),
                masks: self.masks(),
                coordinates: self.coordinates(),
            },
        )
    }

    /// Scalar graph. Its flag order is the denominator of the unmarked
    /// symmetry factor for identical commuting symmetric vertices.
    pub fn topology(&self) -> &Topology {
        &self.topology
    }

    /// Canonical closed mate word.
    pub fn representative(&self) -> &[usize] {
        &self.representative
    }

    /// Pushforward of input flags to the representative. Premultiplying
    /// in written order by any input symmetry gives all transports.
    pub fn transport(&self) -> &[usize] {
        &self.transport
    }

    /// Full input stabiliser, including parallel edges and loop reversals.
    pub fn generators(&self) -> &[Vec<usize>] {
        &self.generators
    }

    /// Input stabiliser preserving each side of the cut.
    pub fn marked_generators(&self) -> &[Vec<usize>] {
        &self.marked
    }

    /// Boundary data on the left.
    pub fn left(&self) -> &Piece {
        &self.left
    }

    /// Boundary data on the right.
    pub fn right(&self) -> &Piece {
        &self.right
    }

    /// Number of placements in this cut's orbit on the closed topology.
    pub fn placements(&self) -> u128 {
        self.placements
    }

    /// Scalar denominator with this ordered cut retained.
    pub fn marked_order(&self) -> u128 {
        self.topology.flag_order() / self.placements
    }

    /// Labelled boundary bijections in the orbit of this joining. The
    /// product of the two piece groups acts with the marked stabiliser.
    pub fn matchings(&self) -> u128 {
        self.left.order() * self.right.order() / self.marked_order()
    }

    /// Product of local slot signs, with commuting identical vertices.
    pub fn alternating(&self) -> Sign {
        self.signs[0]
    }

    /// Sign of the vertex permutation, with symmetric slots.
    pub fn exchange(&self) -> Sign {
        self.signs[1]
    }

    /// Local slot signs with the ordered cut retained.
    pub fn marked_alternating(&self) -> Sign {
        self.signs[2]
    }

    /// Vertex permutation sign with the ordered cut retained.
    pub fn marked_exchange(&self) -> Sign {
        self.signs[3]
    }

    /// Alternating left slots and symmetric right slots. This character
    /// requires the marking. Its sign is relative to the transported cut.
    pub fn marked_mixed(&self) -> Sign {
        self.signs[4]
    }

    /// Reusable compact quotient and reduction table at the representative.
    pub fn basis(&self) -> &CurvatureBasis {
        &self.basis
    }

    /// Independent ordinary contractions in [`Topology::monomial`] notation.
    pub fn masks(&self) -> &[usize] {
        &self.masks
    }

    /// Exact coefficients of the supplied gluing on [`Self::masks`].
    pub fn coordinates(&self) -> &[Fraction] {
        &self.coordinates
    }
}
