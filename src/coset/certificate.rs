//! Replayable proof data for a complete coset search.
//!
//! The certificate states a base with strong generators for the group, all
//! derived from the caller's generators. It repeats this for the stabiliser
//! and lists one search tree over the first base. Transports, words, bounds
//! and representatives are left for the reader to compute.

use std::io::{self, Write};

use super::chain::{Chain, Images, Presentation, Step};
use super::search::{Proof, Search, Split};
use super::{Answer, CosetError, SearchStats};
use crate::order::Order;
use crate::{Generator, Sign};

/// A least word with evidence that determines its signs and full stabiliser.
///
/// Write it with [`write_certificate`]. The evidence is relative to the
/// action passed to [`certify`](super::certify) and contains no copy of it.
#[derive(Debug)]
pub struct Certificate {
    answer: Answer,
    group: Presentation,
    stabiliser: Presentation,
    nodes: Vec<Node>,
}

/// A vertex of the search tree in preorder.
#[derive(Debug)]
enum Node {
    Split {
        children: Vec<usize>,
        edges: Vec<(usize, usize)>,
    },
    Leaf,
    Reuse(usize),
}

impl Certificate {
    /// Returns the lexicographically least reachable word.
    pub fn word(&self) -> &[usize] {
        &self.answer.word
    }

    /// Returns the sign of the least word, with zero when both signs reach it.
    pub fn sign(&self) -> Sign {
        self.answer.sign
    }

    /// Returns a signed action taking the input to the least word.
    pub fn transporter(&self) -> &Generator {
        &self.answer.transporter
    }

    /// Returns generators for the subgroup fixing the unsigned input.
    ///
    /// They are listed as in the certificate, which refers to them by index.
    pub fn stabiliser_generators(&self) -> &[Generator] {
        &self.answer.stabiliser_generators
    }

    /// Returns the exact order of the input group.
    pub fn group_order(&self) -> Order {
        self.group.orbit_lengths().product()
    }

    /// Returns the exact order of the subgroup fixing the unsigned input.
    pub fn stabiliser_order(&self) -> Order {
        self.stabiliser.orbit_lengths().product()
    }

    /// Returns the exact number of distinct unsigned words in the orbit.
    pub fn orbit_size(&self) -> Order {
        super::quotient(self.group.orbit_lengths(), self.stabiliser.orbit_lengths())
    }

    /// Returns the number of listed search tree vertices.
    ///
    /// Children excluded directly by their lower bound are not listed.
    pub fn node_count(&self) -> usize {
        self.nodes.len()
    }

    /// Returns the counts for the final pass that recorded this evidence.
    pub fn stats(&self) -> SearchStats {
        self.answer.stats
    }

    /// Turns a finished search into a certificate.
    pub(super) fn new(
        mut search: Search,
        generators: &[Images],
        decode: impl Fn(&[u32]) -> Result<Generator, CosetError>,
        budget: usize,
    ) -> Result<Self, CosetError> {
        search.complete_base();
        let order = search.chain.order.clone();
        let chain = Chain::build(
            order.clone(),
            generators,
            Some(&search.chain.orbit_lengths()),
        );
        let group = Presentation::new(&chain, generators.len());
        drop(chain);

        // Repeat the search with the representatives that a reader will use.
        let input: Vec<_> = search.input_word();
        let mut trace = Search::new(&input, group.to_chain(order), budget);
        let transport = search.transport().clone();
        trace.retrace(&search.best, &transport, std::mem::take(&mut search.fixers))?;
        drop(search);

        // On this base the symmetries found along the path are already a
        // strong generating set. Keep a small one, then any others that an
        // excluded subtree refers to.
        let chain = Chain::build(
            trace.pulled_back_order(),
            &trace.fixers,
            Some(&trace.stabiliser_lengths()),
        );
        let mut stabiliser = Presentation::new(&chain, trace.fixers.len());
        stabiliser.program.clear();
        stabiliser.strong_ids = (1..=stabiliser.strong.len() as u32).collect();
        let mut names: Vec<Option<usize>> = trace
            .fixers
            .iter()
            .map(|fixer| stabiliser.strong.iter().position(|strong| strong == fixer))
            .collect();
        let mut fixers = stabiliser.strong.clone();
        for proof in &mut trace.proofs {
            if let Proof::Split(split) = proof {
                for (_, fixer) in &mut split.edges {
                    let name = *names[*fixer].get_or_insert_with(|| {
                        fixers.push(trace.fixers[*fixer].clone());
                        fixers.len() - 1
                    });
                    *fixer = name;
                }
            }
        }
        trace.fixers = fixers;

        let nodes = preorder(trace.path_splits(), &trace.proofs);
        let stabiliser_generators = trace
            .fixers
            .iter()
            .map(|fixer| decode(fixer))
            .collect::<Result<_, _>>()?;
        let answer = Answer::new(&trace, decode(trace.transport())?, stabiliser_generators);
        Ok(Self {
            answer,
            group,
            stabiliser,
            nodes,
        })
    }
}

/// Lists the incumbent's path and the excluded subtrees. A path split comes
/// before its deeper splits, followed by its other children.
fn preorder(path: Vec<Split>, proofs: &[Proof]) -> Vec<Node> {
    enum Item<'a> {
        Path(usize),
        Proof(&'a Proof, usize),
    }
    let mut names = vec![usize::MAX; proofs.len()];
    let mut nodes = Vec::new();
    let mut stack = vec![Item::Path(0)];
    while let Some(item) = stack.pop() {
        let split = match item {
            Item::Path(depth) => {
                let Some(split) = path.get(depth) else {
                    nodes.push(Node::Leaf);
                    continue;
                };
                for &(_, proof) in split.children[1..].iter().rev() {
                    stack.push(Item::Proof(&proofs[proof], proof));
                }
                stack.push(Item::Path(depth + 1));
                split
            }
            Item::Proof(proof, index) => {
                names[index] = nodes.len();
                match proof {
                    Proof::Leaf => {
                        nodes.push(Node::Leaf);
                        continue;
                    }
                    Proof::Reuse(earlier) => {
                        nodes.push(Node::Reuse(names[*earlier]));
                        continue;
                    }
                    Proof::Split(split) => {
                        for &(_, proof) in split.children.iter().rev() {
                            stack.push(Item::Proof(&proofs[proof], proof));
                        }
                        split
                    }
                }
            }
        };
        nodes.push(Node::Split {
            children: split.children.iter().map(|&(entry, _)| entry).collect(),
            edges: split.edges.clone(),
        });
    }
    nodes
}

/// Writes a certificate in `coset-v1` format.
///
/// To verify it, supply the action from which it was produced.
///
/// # Errors
///
/// Propagates errors from the writer, which may have received part of the
/// certificate.
pub fn write_certificate(output: &mut impl Write, certificate: &Certificate) -> io::Result<()> {
    let answer = &certificate.answer;
    writeln!(output, "coset-v1")?;
    write!(output, "group ")?;
    write_presentation(output, &certificate.group)?;
    writeln!(output, "fixers {}", answer.stabiliser_generators.len())?;
    for fixer in &answer.stabiliser_generators {
        write_element(output, fixer)?;
    }
    write!(output, "stabiliser ")?;
    write_presentation(output, &certificate.stabiliser)?;
    let sign = match answer.sign {
        Sign::Positive => '+',
        Sign::Negative => '-',
        Sign::Zero => '0',
    };
    write!(output, "result {sign}")?;
    for label in &answer.word {
        write!(output, " {label}")?;
    }
    write!(output, "\ntransporter ")?;
    write_element(output, &answer.transporter)?;
    writeln!(output, "search {}", certificate.nodes.len())?;
    for node in &certificate.nodes {
        match node {
            Node::Leaf => writeln!(output, "leaf")?,
            Node::Reuse(earlier) => writeln!(output, "reuse {earlier}")?,
            Node::Split { children, edges } => {
                write!(output, "split {}", children.len())?;
                for entry in children {
                    write!(output, " {entry}")?;
                }
                write!(output, " {}", edges.len())?;
                for (from, fixer) in edges {
                    write!(output, " {from} {fixer}")?;
                }
                writeln!(output)?;
            }
        }
    }
    Ok(())
}

fn write_presentation(output: &mut impl Write, chain: &Presentation) -> io::Result<()> {
    writeln!(output, "program {}", chain.program.len())?;
    for step in &chain.program {
        match step {
            Step::Product(a, b) => writeln!(output, "* {a} {b}")?,
            Step::Quotient(a, b) => writeln!(output, "/ {a} {b}")?,
        }
    }
    write!(output, "strong {}", chain.strong_ids.len())?;
    for id in &chain.strong_ids {
        write!(output, " {id}")?;
    }
    writeln!(output, "\nlevels {}", chain.levels.len())?;
    for level in &chain.levels {
        let edges = &level.orbit.edges;
        write!(
            output,
            "{} {} {}",
            level.base,
            level.generators,
            edges.len()
        )?;
        for (parent, generator) in edges {
            write!(output, " {parent} {generator}")?;
        }
        writeln!(output)?;
    }
    Ok(())
}

fn write_element(output: &mut impl Write, element: &Generator) -> io::Result<()> {
    write!(output, "{}", if element.negative { '-' } else { '+' })?;
    for index in element.positions.iter().chain(&element.labels) {
        write!(output, " {index}")?;
    }
    writeln!(output)
}
