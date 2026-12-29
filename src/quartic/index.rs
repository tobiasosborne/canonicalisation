//! Rank diagrams by their upper triangles and concatenate their local bases.
//! One entry in memory occupies 16 bytes even at degree twelve.

use super::{BasisElement, Error, MAX_DEGREE as N, Topology, visit};
use crate::quartic_counts::{Vertex, counts};
use std::io::{self, Read, Seek, SeekFrom, Write};
use std::ops::Range;

/// A stable compact identifier for a canonical topology. Ordered by degree,
/// then by *descending* upper triangle. Equal keys have the same flag order.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct Key {
    degree: u8,
    bytes: [u8; N],
}

impl Topology {
    /// Each edge emits the larger endpoint, twice per byte, high nibble
    /// first. The smaller endpoints follow from the remaining valences.
    pub fn key(&self) -> Key {
        let n = self.degree();
        let mut bytes = [0; N];
        let mut k = 0;
        let mut entries = self.triangle();
        for i in 0..n {
            for j in i..n {
                for _ in 0..entries.next().unwrap() {
                    bytes[k / 2] |= (j as u8) << (4 * (1 - k % 2));
                    k += 1;
                }
            }
        }
        Key {
            degree: n as u8,
            bytes,
        }
    }

    /// The scalar graph weight with no vertex or coupling normalisation
    /// left to apply. Includes component exchanges and the entire flag kernel.
    pub fn symmetry_factor(&self) -> super::Fraction {
        super::Fraction {
            numerator: 1,
            denominator: self.flag_order() as i128,
        }
    }
}

impl Key {
    /// One byte per vertex. The empty slice is the degree-zero key.
    pub fn as_bytes(&self) -> &[u8] {
        &self.bytes[..self.degree as usize]
    }

    /// Decode and check both the edge stream and the canonical labelling.
    ///
    /// # Errors
    /// Rejects oversized or malformed keys and noncanonical labellings.
    pub fn from_bytes(bytes: &[u8]) -> Result<Self, Error> {
        if bytes.len() > N {
            return Err(Error::Degree(bytes.len()));
        }
        let mut key = Key {
            degree: bytes.len() as u8,
            bytes: [0; N],
        };
        key.bytes[..bytes.len()].copy_from_slice(bytes);
        key.decode()?;
        Ok(key)
    }

    /// Open a single topology, including its automorphisms, without an atlas.
    pub fn topology(&self) -> Topology {
        self.decode().expect("checked canonical key")
    }

    fn decode(&self) -> Result<Topology, Error> {
        let n = self.degree as usize;
        let mut rest = [4; N];
        let mut triangle = [0; N * (N + 1) / 2];
        let (mut i, mut last, mut base) = (0, 0, 0);
        for &byte in self.as_bytes() {
            for j in [usize::from(byte >> 4), usize::from(byte & 15)] {
                while i < n && rest[i] == 0 {
                    base += n - i;
                    i += 1;
                    last = i;
                }
                if j < last || j >= n || rest[j] == 0 || (i == j && rest[i] < 2) {
                    return Err(Error::InvalidKey);
                }
                rest[i] -= 1;
                rest[j] -= 1;
                triangle[base + j - i] += 1;
                last = j;
            }
        }
        Topology::from_triangle(n, &triangle[..n * (n + 1) / 2])
    }
}

/// A basis position independent of how the atlas is stored. The local
/// index follows [`super::CurvatureBasis::elements`].
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct Position {
    pub key: Key,
    pub local: usize,
}

impl Position {
    /// Reconstruct the indicated diagram and element. Returns `None` if
    /// the diagram has fewer than `local + 1` basis elements.
    pub fn resolve(self) -> Option<(Topology, BasisElement)> {
        let graph = self.key.topology();
        let element = *graph.curvature_basis().elements().get(self.local)?;
        Some((graph, element))
    }
}

/// Draw from `0..size` using a uniform 64-bit input. Retry with a fresh
/// independent word on `None`. A size of zero always returns `None`.
pub fn sample_rank(size: usize, word: u64) -> Option<usize> {
    let m = u64::try_from(size).ok()?;
    if m == 0 {
        return None;
    }
    let cut = m.wrapping_neg() % m;
    Some((word.checked_sub(cut)? % m) as usize)
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
struct Record {
    bytes: [u8; N],
    end: u32,
}

impl Record {
    fn key(self, degree: usize) -> Key {
        Key {
            degree: degree as u8,
            bytes: self.bytes,
        }
    }

    fn read(reader: &mut impl Read, n: usize) -> io::Result<Self> {
        let mut bytes = [0; N];
        let mut end = [0; 4];
        reader.read_exact(&mut bytes[..n])?;
        reader.read_exact(&mut end)?;
        Ok(Self {
            bytes,
            end: u32::from_le_bytes(end),
        })
    }
}

const MAGIC: &[u8; 8] = b"QUARTIC\x01";
const HEADER: u64 = 9;

fn damaged() -> io::Error {
    io::Error::new(io::ErrorKind::InvalidData, "invalid quartic index")
}

fn read_degree(reader: &mut impl Read) -> io::Result<usize> {
    let mut magic = [0; 8];
    let mut degree = [0];
    reader.read_exact(&mut magic)?;
    reader.read_exact(&mut degree)?;
    let n = usize::from(degree[0]);
    if &magic != MAGIC || n > N {
        return Err(damaged());
    }
    Ok(n)
}

// Obtain the expected lengths independently of enumeration and rank logic.
fn totals(n: usize) -> (usize, usize) {
    let total = |v| counts(v, n).unwrap().all()[n].to_u128().unwrap() as usize;
    (total(&Vertex::SCALAR), total(&Vertex::RIEMANN))
}

/// A zero-based directory of all diagrams and rational basis elements
/// in one degree. Keeps compact keys and offsets, with no basis tables.
///
/// ```
/// use canonicalisation::quartic::Atlas;
/// let atlas = Atlas::build(3)?;
/// assert_eq!((atlas.len(), atlas.dimension()), (7, 8));
/// let pos = atlas.position(4).unwrap();
/// assert_eq!(atlas.basis_rank(pos), Some(4));
/// let (graph, element) = pos.resolve().unwrap();
/// assert_eq!(graph.key(), pos.key);
/// assert!(!element.expand().terms.is_empty());
/// # Ok::<(), Box<dyn std::error::Error>>(())
/// ```
#[derive(Clone, Debug)]
pub struct Atlas {
    degree: usize,
    records: Vec<Record>,
}

impl Atlas {
    /// Stream diagrams, compute their characters, then sort the compact
    /// records. Check both lengths against the independent counting engine.
    ///
    /// # Errors
    /// Returns [`Error::Degree`] for unsupported degrees.
    pub fn build(degree: usize) -> Result<Self, Error> {
        if degree > N {
            return Err(Error::Degree(degree));
        }
        let (length, dimension) = totals(degree);
        let mut records = Vec::with_capacity(length);
        let mut labelled = 0u128;
        visit(degree, |g| {
            labelled += g.orbit_size();
            records.push(Record {
                bytes: g.key().bytes,
                end: g.curvature_dimension() as u32,
            });
        })?;
        assert_eq!(labelled, (1..4 * degree as u128).step_by(2).product());
        assert_eq!(records.len(), length);
        records.sort_unstable_by_key(|r| r.bytes);
        assert!(records.windows(2).all(|rs| rs[0].bytes < rs[1].bytes));
        let mut end = 0u32;
        for r in &mut records {
            end = end.checked_add(r.end).expect("degree bound");
            r.end = end;
        }
        assert_eq!(end as usize, dimension);
        Ok(Self { degree, records })
    }

    /// Degree shared by all entries.
    pub fn degree(&self) -> usize {
        self.degree
    }

    /// Number of scalar diagrams.
    pub fn len(&self) -> usize {
        self.records.len()
    }

    /// Every supported degree has a diagram, including the empty matching.
    pub fn is_empty(&self) -> bool {
        self.records.is_empty()
    }

    /// Total dimension of the metric curvature space in this degree.
    pub fn dimension(&self) -> usize {
        self.records.last().map_or(0, |row| row.end as usize)
    }

    fn start(&self, rank: usize) -> usize {
        if rank == 0 {
            0
        } else {
            self.records[rank - 1].end as usize
        }
    }

    /// Iterate in scalar rank order with each diagram's global basis range.
    pub fn entries(&self) -> impl ExactSizeIterator<Item = (Key, Range<usize>)> + '_ {
        self.records
            .iter()
            .enumerate()
            .map(|(i, r)| (r.key(self.degree), self.start(i)..r.end as usize))
    }

    /// Unrank a scalar diagram and find the half-open interval of its basis.
    pub fn entry(&self, rank: usize) -> Option<(Key, Range<usize>)> {
        let row = self.records.get(rank)?;
        Some((row.key(self.degree), self.start(rank)..row.end as usize))
    }

    /// Rank a canonical diagram. Returns `None` for a different degree.
    pub fn rank(&self, key: Key) -> Option<usize> {
        if usize::from(key.degree) != self.degree {
            return None;
        }
        self.records
            .binary_search_by_key(&key.bytes, |r| r.bytes)
            .ok()
    }

    /// Recover a local basis position from a global rank.
    pub fn position(&self, rank: usize) -> Option<Position> {
        let i = self.records.partition_point(|r| r.end as usize <= rank);
        let key = self.records.get(i)?.key(self.degree);
        Some(Position {
            key,
            local: rank - self.start(i),
        })
    }

    /// Rank a local basis vector. Out-of-range positions return `None`.
    pub fn basis_rank(&self, position: Position) -> Option<usize> {
        self.entry(self.rank(position.key)?)?.1.nth(position.local)
    }

    /// Write the versioned directory. Use a buffered writer for files.
    ///
    /// # Errors
    /// Propagates write failures. Discard partial output on error.
    pub fn write(&self, mut out: impl Write) -> io::Result<()> {
        out.write_all(MAGIC)?;
        out.write_all(&[self.degree as u8])?;
        for r in &self.records {
            out.write_all(&r.bytes[..self.degree])?;
            out.write_all(&r.end.to_le_bytes())?;
        }
        Ok(())
    }

    /// Verify an untrusted file by reproducing and comparing every key
    /// and offset. Use a buffered reader for files.
    ///
    /// # Errors
    /// Rejects invalid headers, different records, or any trailing data.
    pub fn verify(mut input: impl Read) -> io::Result<Self> {
        let degree = read_degree(&mut input)?;
        let atlas = Self::build(degree).map_err(|_| damaged())?;
        for &r in &atlas.records {
            if Record::read(&mut input, degree)? != r {
                return Err(damaged());
            }
        }
        if input.read(&mut [0])? != 0 {
            return Err(damaged());
        }
        Ok(atlas)
    }
}

/// Seek in an already verified index without reading all diagrams.
/// Local checks validate the returned graph and width. Only [`Atlas::verify`]
/// checks the global order, coverage and all preceding offsets.
pub struct AtlasReader<R> {
    input: R,
    degree: usize,
    length: usize,
    dimension: usize,
}

impl<R: Read + Seek> AtlasReader<R> {
    /// Open an unchanged file previously built with [`Atlas::write`] or
    /// checked by [`Atlas::verify`]. Seeks from the start of the stream.
    ///
    /// # Errors
    /// Checks the header, file length and total dimension, and propagates I/O
    /// errors. A successful open does not certify the interior records.
    pub fn open_trusted(mut input: R) -> io::Result<Self> {
        input.rewind()?;
        let degree = read_degree(&mut input)?;
        let (length, dimension) = totals(degree);
        if input.seek(SeekFrom::End(0))? != HEADER + (length * (degree + 4)) as u64 {
            return Err(damaged());
        }
        let mut reader = Self {
            input,
            degree,
            length,
            dimension,
        };
        if reader.get(length - 1)?.end as usize != dimension {
            return Err(damaged());
        }
        Ok(reader)
    }

    /// Number of scalar diagrams.
    pub fn len(&self) -> usize {
        self.length
    }

    /// Every supported degree has a diagram, including the empty matching.
    pub fn is_empty(&self) -> bool {
        self.length == 0
    }

    /// Total number of compact basis vectors.
    pub fn dimension(&self) -> usize {
        self.dimension
    }

    /// Number of vertices per diagram.
    pub fn degree(&self) -> usize {
        self.degree
    }

    fn get(&mut self, rank: usize) -> io::Result<Record> {
        self.input
            .seek(SeekFrom::Start(HEADER + (rank * (self.degree + 4)) as u64))?;
        Record::read(&mut self.input, self.degree)
    }

    fn lower_bound(&mut self, before: impl Fn(Record) -> bool) -> io::Result<usize> {
        let (mut lo, mut hi) = (0, self.length);
        while lo < hi {
            let mid = lo + (hi - lo) / 2;
            if before(self.get(mid)?) {
                lo = mid + 1;
            } else {
                hi = mid;
            }
        }
        Ok(lo)
    }

    /// Retrieve the diagram and basis interval at the given scalar rank.
    ///
    /// # Errors
    /// Reports I/O errors, invalid keys and inconsistent local dimensions.
    pub fn entry(&mut self, rank: usize) -> io::Result<Option<(Topology, Range<usize>)>> {
        if rank >= self.length {
            return Ok(None);
        }
        let row = self.get(rank)?;
        let start = if rank == 0 {
            0
        } else {
            self.get(rank - 1)?.end as usize
        };
        let end = row.end as usize;
        let g = row.key(self.degree).decode().map_err(|_| damaged())?;
        if end > self.dimension || start.checked_add(g.curvature_dimension()) != Some(end) {
            return Err(damaged());
        }
        Ok(Some((g, start..end)))
    }

    /// Find a diagram rank by binary search.
    ///
    /// # Errors
    /// Propagates read and seek errors.
    pub fn rank(&mut self, key: Key) -> io::Result<Option<usize>> {
        if usize::from(key.degree) != self.degree {
            return Ok(None);
        }
        let i = self.lower_bound(|r| r.bytes < key.bytes)?;
        Ok((i < self.length && self.get(i)?.bytes == key.bytes).then_some(i))
    }

    /// Return the global basis rank of a local position, when it exists.
    ///
    /// # Errors
    /// Reports I/O errors, invalid keys and inconsistent local dimensions.
    pub fn basis_rank(&mut self, p: Position) -> io::Result<Option<usize>> {
        let Some(i) = self.rank(p.key)? else {
            return Ok(None);
        };
        let (_, mut range) = self.entry(i)?.ok_or_else(damaged)?;
        Ok(range.nth(p.local))
    }

    fn locate(&mut self, rank: usize) -> io::Result<Option<(Topology, usize, usize)>> {
        if rank >= self.dimension {
            return Ok(None);
        }
        let i = self.lower_bound(|r| r.end as usize <= rank)?;
        let (g, range) = self.entry(i)?.ok_or_else(damaged)?;
        if !range.contains(&rank) {
            return Err(damaged());
        }
        let local = rank - range.start;
        Ok(Some((g, local, range.len())))
    }

    /// Find a local basis position without building its expansion table.
    ///
    /// # Errors
    /// Reports I/O errors, invalid keys and inconsistent local dimensions.
    pub fn position(&mut self, rank: usize) -> io::Result<Option<Position>> {
        Ok(self.locate(rank)?.map(|(g, local, _)| Position {
            key: g.key(),
            local,
        }))
    }

    /// Resolve a global basis rank by binary search and one local solve.
    ///
    /// # Errors
    /// Reports I/O errors, invalid keys and inconsistent local dimensions.
    pub fn basis(&mut self, rank: usize) -> io::Result<Option<(Topology, usize, BasisElement)>> {
        let Some((g, local, width)) = self.locate(rank)? else {
            return Ok(None);
        };
        let basis = g.curvature_basis();
        if basis.dimension() != width {
            return Err(damaged());
        }
        Ok(Some((g, local, basis.elements()[local])))
    }
}
