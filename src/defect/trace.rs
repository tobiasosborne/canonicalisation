//! Recorded calculations, their text format and a replay that checks them.

use std::fmt;
use std::str::FromStr;

use super::{
    Braid, Channel, Crossing, DefectError, DefectState, Dyadic, Exchange, Measurement, Species,
};
use crate::crossed::models::Signs;

/// One recorded step.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum Operation {
    /// An exchange of neighbours.
    Cross(Crossing),
    /// A projection of the defects `first < second` onto a channel.
    Project {
        /// The smaller defect.
        first: usize,
        /// The larger defect.
        second: usize,
        /// The channel found or selected.
        channel: Channel,
        /// Whether its probability was one half. It was one otherwise.
        halved: bool,
    },
}

/// Performs operations on a state and writes them down.
///
/// ```
/// use canonicalisation::crossed::models::Signs;
/// use canonicalisation::defect::{Channel, Crossing, Recorder, Species, Trace};
///
/// let mut run = Recorder::new(Signs::default(), Species::Minus, vec![Channel::Vacuum; 2])?;
/// run.cross(Crossing::positive(1))?;
/// run.project(0, 1, Channel::Fermion)?;
/// let text = run.finish().to_string();
/// assert_eq!(text, "defect-v1 4 + + + - 2\n0 0\n+ 1\nm 0 1 1 1\nfinal 1\n0 1 1\n2 3 1\n");
/// let state = text.parse::<Trace>()?.verify()?;
/// assert_eq!(state.channel(2, 3)?, Some(Channel::Fermion));
/// # Ok::<(), Box<dyn std::error::Error>>(())
/// ```
#[derive(Clone, Debug)]
pub struct Recorder {
    signs: Signs,
    species: Species,
    channels: Vec<Channel>,
    state: DefectState,
    operations: Vec<Operation>,
    halvings: u64,
}

impl Recorder {
    /// Starts from the basis state with the given channels.
    ///
    /// # Errors
    ///
    /// There may be at most [`MAX_DEFECTS`](super::MAX_DEFECTS) defects.
    pub fn new(
        signs: Signs,
        species: Species,
        channels: Vec<Channel>,
    ) -> Result<Self, DefectError> {
        Ok(Self {
            state: DefectState::basis(Exchange::new(signs, species), &channels)?,
            signs,
            species,
            channels,
            operations: Vec::new(),
            halvings: 0,
        })
    }

    /// Returns the present state.
    pub fn state(&self) -> &DefectState {
        &self.state
    }

    /// Returns the probability of all outcomes so far.
    pub fn probability(&self) -> Dyadic {
        Dyadic::new(self.halvings)
    }

    /// Performs [`DefectState::cross`].
    ///
    /// # Errors
    ///
    /// The position must have a right neighbour.
    pub fn cross(&mut self, crossing: Crossing) -> Result<(), DefectError> {
        self.state.cross(crossing)?;
        self.operations.push(Operation::Cross(crossing));
        Ok(())
    }

    /// Performs [`DefectState::project`].
    ///
    /// # Errors
    ///
    /// The defects must be distinct and in range, and the outcome possible.
    pub fn project(
        &mut self,
        first: usize,
        second: usize,
        channel: Channel,
    ) -> Result<Dyadic, DefectError> {
        let probability = self.state.project(first, second, channel)?;
        let halved = probability != Dyadic::ONE;
        self.halvings += u64::from(halved);
        self.operations.push(Operation::Project {
            first: first.min(second),
            second: first.max(second),
            channel,
            halved,
        });
        Ok(probability)
    }

    /// Performs [`DefectState::measure`].
    ///
    /// # Errors
    ///
    /// The defects must be distinct and in range.
    pub fn measure(
        &mut self,
        first: usize,
        second: usize,
        coin: impl FnOnce() -> Channel,
    ) -> Result<Measurement, DefectError> {
        let known = self.state.channel(first, second)?;
        let channel = known.unwrap_or_else(coin);
        Ok(Measurement {
            channel,
            probability: self.project(first, second, channel)?,
        })
    }

    /// Ends the calculation and claims its final state.
    pub fn finish(self) -> Trace {
        Trace {
            signs: self.signs,
            species: self.species,
            channels: self.channels,
            operations: self.operations,
            halvings: self.halvings,
            result: self.state.pairs().collect(),
        }
    }
}

/// A claimed calculation. It proves nothing until [`verify`](Self::verify) accepts it.
///
/// `Display` and `FromStr` use a sequence of tokens separated by ASCII space.
///
/// ```text
/// defect-v1 N kappa s_e s_psi species K
/// b[0] ... b[N/2-1]
/// + i           exchange defects i and i+1
/// - i           inverse exchange
/// m i j c h     project i < j onto channel c, with probability 2^-h
/// ...           K rows in total
/// final H
/// i j c         one row per pair, i < j, with increasing i
/// ```
///
/// The three signs and the species are `+` or `-`. Channels and `h` are `0`
/// or `1`. `H` is the sum of all `h`. The comments above are not part of the
/// format.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Trace {
    signs: Signs,
    species: Species,
    channels: Vec<Channel>,
    operations: Vec<Operation>,
    halvings: u64,
    result: Vec<(usize, usize, Channel)>,
}

/// A malformed or false trace.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum TraceError {
    /// The text ended early.
    End,
    /// The token at this index does not fit the format.
    Token { index: usize },
    /// The number of defects is not supported.
    Count(DefectError),
    /// The operation at this index cannot be performed.
    Operation { index: usize, error: DefectError },
    /// The operation at this index claims the wrong probability.
    Probability { index: usize },
    /// The total number of halvings is wrong.
    Halvings { claimed: u64, actual: u64 },
    /// The claimed final row at this index is wrong or missing.
    Result { index: usize },
}

impl fmt::Display for TraceError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::End => f.write_str("the trace ends early"),
            Self::Token { index } => write!(f, "token {index} does not fit the format"),
            Self::Count(error) => error.fmt(f),
            Self::Operation { index, error } => write!(f, "operation {index}: {error}"),
            Self::Probability { index } => {
                write!(f, "operation {index} claims a wrong probability")
            }
            Self::Halvings { claimed, actual } => {
                write!(f, "{claimed} halvings claimed, found {actual}")
            }
            Self::Result { index } => write!(f, "final row {index} is wrong"),
        }
    }
}

impl std::error::Error for TraceError {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        match self {
            Self::Count(error) | Self::Operation { error, .. } => Some(error),
            _ => None,
        }
    }
}

impl Trace {
    /// Returns the sign choices of the theory.
    pub fn signs(&self) -> Signs {
        self.signs
    }

    /// Returns the species of all defects.
    pub fn species(&self) -> Species {
        self.species
    }

    /// Returns the number of defects.
    pub fn count(&self) -> usize {
        2 * self.channels.len()
    }

    /// Returns the recorded steps in the order of execution.
    pub fn operations(&self) -> &[Operation] {
        &self.operations
    }

    /// Returns the claimed probability of all outcomes together.
    pub fn probability(&self) -> Dyadic {
        Dyadic::new(self.halvings)
    }

    /// Replays every operation and compares all claims.
    ///
    /// The replay organises the calculation differently from [`Recorder`]. It
    /// collects the exchanges in one [`Braid`] and moves each measurement back
    /// through that braid to the initial positions. Pairs change only when
    /// something is measured. The braid is applied once at the end.
    ///
    /// # Errors
    ///
    /// Reports the first operation that is impossible or has a wrong
    /// probability, or else the first wrong final claim.
    pub fn verify(&self) -> Result<DefectState, TraceError> {
        let exchange = Exchange::new(self.signs, self.species);
        let mut state = DefectState::basis(exchange, &self.channels).map_err(TraceError::Count)?;
        let mut braid = Braid::identity(exchange, state.count()).map_err(TraceError::Count)?;
        let mut halvings = 0;
        for (index, operation) in self.operations.iter().enumerate() {
            let fail = |error| TraceError::Operation { index, error };
            match *operation {
                Operation::Cross(crossing) => braid.append(crossing).map_err(fail)?,
                Operation::Project {
                    first,
                    second,
                    channel,
                    halved,
                } => {
                    // Every trace has first < second. This rejects a bad range.
                    state.channel(first, second).map_err(fail)?;
                    let (a, a_sign) = braid.origin(first);
                    let (b, b_sign) = braid.origin(second);
                    let turned = Channel::new(a_sign ^ b_sign ^ (a > b));
                    let probability = state
                        .project(a, b, channel ^ turned)
                        .map_err(|_| fail(DefectError::Impossible { first, second }))?;
                    if halved != (probability != Dyadic::ONE) {
                        return Err(TraceError::Probability { index });
                    }
                    halvings += u64::from(halved);
                }
            }
        }
        if halvings != self.halvings {
            return Err(TraceError::Halvings {
                claimed: self.halvings,
                actual: halvings,
            });
        }
        state.apply(&braid).map_err(TraceError::Count)?;
        let mut claimed = self.result.iter();
        for (index, pair) in state.pairs().enumerate() {
            if claimed.next() != Some(&pair) {
                return Err(TraceError::Result { index });
            }
        }
        if claimed.next().is_some() {
            return Err(TraceError::Result {
                index: self.channels.len(),
            });
        }
        Ok(state)
    }
}

impl fmt::Display for Trace {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let sign = |negative| if negative { '-' } else { '+' };
        writeln!(
            f,
            "defect-v1 {} {} {} {} {} {}",
            self.count(),
            sign(self.signs.schur),
            sign(self.signs.electric),
            sign(self.signs.fermion),
            sign(self.species == Species::Minus),
            self.operations.len()
        )?;
        for (j, channel) in self.channels.iter().enumerate() {
            if j > 0 {
                f.write_str(" ")?;
            }
            write!(f, "{channel}")?;
        }
        f.write_str("\n")?;
        for operation in &self.operations {
            match operation {
                Operation::Cross(Crossing { at, inverse }) => {
                    writeln!(f, "{} {at}", sign(*inverse))?;
                }
                Operation::Project {
                    first,
                    second,
                    channel,
                    halved,
                } => writeln!(f, "m {first} {second} {channel} {}", u8::from(*halved))?,
            }
        }
        writeln!(f, "final {}", self.halvings)?;
        for (i, j, channel) in &self.result {
            writeln!(f, "{i} {j} {channel}")?;
        }
        Ok(())
    }
}

/// Tokens with their index.
struct Tokens<'a> {
    rest: std::str::SplitAsciiWhitespace<'a>,
    index: usize,
}

impl<'a> Tokens<'a> {
    fn next(&mut self) -> Result<&'a str, TraceError> {
        self.index += 1;
        self.rest.next().ok_or(TraceError::End)
    }

    /// Rejects the token returned last.
    fn reject<T>(&self) -> Result<T, TraceError> {
        Err(TraceError::Token {
            index: self.index - 1,
        })
    }

    fn number<T: FromStr>(&mut self) -> Result<T, TraceError> {
        let token = self.next()?;
        if !token.bytes().all(|byte| byte.is_ascii_digit()) {
            return self.reject();
        }
        token.parse().or_else(|_| self.reject())
    }

    fn one_of(&mut self, zero: &str, one: &str) -> Result<bool, TraceError> {
        match self.next()? {
            token if token == zero => Ok(false),
            token if token == one => Ok(true),
            _ => self.reject(),
        }
    }

    fn sign(&mut self) -> Result<bool, TraceError> {
        self.one_of("+", "-")
    }

    fn bit(&mut self) -> Result<bool, TraceError> {
        self.one_of("0", "1")
    }

    /// Reads `i j c` with `i < j`.
    fn pair(&mut self) -> Result<(usize, usize, Channel), TraceError> {
        let first = self.number()?;
        let second = self.number()?;
        if first >= second {
            return self.reject();
        }
        Ok((first, second, Channel::new(self.bit()?)))
    }
}

impl FromStr for Trace {
    type Err = TraceError;

    /// Reads the format without checking the claims.
    ///
    /// Memory use is bounded by the length of the text, whatever counts it
    /// announces.
    fn from_str(text: &str) -> Result<Self, TraceError> {
        let mut tokens = Tokens {
            rest: text.split_ascii_whitespace(),
            index: 0,
        };
        if tokens.next()? != "defect-v1" {
            return tokens.reject();
        }
        let count: usize = tokens.number()?;
        super::check_count(count).map_err(TraceError::Count)?;
        let signs = Signs {
            schur: tokens.sign()?,
            electric: tokens.sign()?,
            fermion: tokens.sign()?,
        };
        let species = if tokens.sign()? {
            Species::Minus
        } else {
            Species::Plus
        };
        let steps: usize = tokens.number()?;
        let mut channels = Vec::new();
        for _ in 0..count / 2 {
            channels.push(Channel::new(tokens.bit()?));
        }
        let mut operations = Vec::new();
        for _ in 0..steps {
            operations.push(match tokens.next()? {
                "+" => Operation::Cross(Crossing::positive(tokens.number()?)),
                "-" => Operation::Cross(Crossing::negative(tokens.number()?)),
                "m" => {
                    let (first, second, channel) = tokens.pair()?;
                    Operation::Project {
                        first,
                        second,
                        channel,
                        halved: tokens.bit()?,
                    }
                }
                _ => return tokens.reject(),
            });
        }
        if tokens.next()? != "final" {
            return tokens.reject();
        }
        let halvings = tokens.number()?;
        let mut result = Vec::new();
        for _ in 0..count / 2 {
            result.push(tokens.pair()?);
        }
        if tokens.next().is_ok() {
            return tokens.reject();
        }
        Ok(Self {
            signs,
            species,
            channels,
            operations,
            halvings,
            result,
        })
    }
}
