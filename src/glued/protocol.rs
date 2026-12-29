use super::{Analysis, Gluing, Piece, inverse};
use crate::Sign;
use std::io::{self, Write};

fn row(
    out: &mut impl Write,
    name: &str,
    values: impl IntoIterator<Item = usize>,
) -> io::Result<()> {
    write!(out, "{name}")?;
    for v in values {
        write!(out, " {v}")?;
    }
    writeln!(out)
}

fn piece(out: &mut impl Write, name: &str, side: &Piece) -> io::Result<()> {
    let n = side.mates().len();
    row(out, name, side.mates().iter().map(|m| m.unwrap_or(n)))
}

fn generators(out: &mut impl Write, name: &str, gs: &[Vec<usize>]) -> io::Result<()> {
    writeln!(out, "{name}-generators {}", gs.len())?;
    for g in gs {
        row(out, "", g.iter().copied())?;
    }
    Ok(())
}

impl Gluing {
    /// Write the caller's two partial matchings and their joining for
    /// independent replay. Keep this input separate from the proposed answer.
    ///
    /// # Errors
    /// Propagates write errors.
    pub fn write(&self, mut out: impl Write) -> io::Result<()> {
        writeln!(
            out,
            "quartic-gluing-v1 {} {}",
            self.left.mates().len() / 4,
            self.right.mates().len() / 4
        )?;
        piece(&mut out, "left", &self.left)?;
        piece(&mut out, "right", &self.right)?;
        row(
            &mut out,
            "joining",
            std::iter::once(self.joining.len()).chain(self.joining.iter().copied()),
        )
    }
}

impl Analysis {
    /// Write the proposed answer for `canon-glued-check`. This includes the
    /// closed mate word for the checker to cut back into the caller's input.
    ///
    /// # Errors
    /// Propagates write errors. A partial write is not a certificate.
    pub fn write_certificate(&self, mut out: impl Write) -> io::Result<()> {
        writeln!(out, "glued-v1")?;
        let pull = inverse(&self.transport);
        row(
            &mut out,
            "mates",
            self.transport.iter().map(|&j| pull[self.representative[j]]),
        )?;
        row(
            &mut out,
            "representative",
            self.representative.iter().copied(),
        )?;
        row(&mut out, "transport", self.transport.iter().copied())?;
        writeln!(
            out,
            "orders {} {} {} {} {}",
            self.topology.flag_order(),
            self.topology.orbit_size(),
            self.marked_order(),
            self.placements(),
            self.matchings()
        )?;
        for (name, side) in [("left", &self.left), ("right", &self.right)] {
            writeln!(
                out,
                "{name} {} {} {}",
                side.order(),
                side.image_order(),
                side.kernel_order()
            )?;
        }
        write!(out, "signs")?;
        for sign in self.signs {
            write!(
                out,
                " {}",
                match sign {
                    Sign::Negative => "-",
                    Sign::Zero => "0",
                    Sign::Positive => "+",
                }
            )?;
        }
        writeln!(out)?;
        generators(&mut out, "full", &self.generators)?;
        generators(&mut out, "marked", &self.marked)?;
        generators(&mut out, "left", self.left.generators())?;
        generators(&mut out, "right", self.right.generators())?;
        writeln!(out, "basis {}", self.masks.len())?;
        for (mask, c) in self.masks.iter().zip(&self.coordinates) {
            writeln!(out, "{mask} {} {}", c.numerator, c.denominator)?;
        }
        Ok(())
    }
}
