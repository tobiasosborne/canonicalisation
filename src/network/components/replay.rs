//! Evidence for an analysis that can be checked without trusting the search.
//!
//! [`write_network`] writes the caller's problem. [`certify`] produces a coset
//! certificate for every class of components and a move from every component to
//! its class. A checker rebuilds the actions, verifies the certificates and
//! recomputes the orders. The [guide](https://github.com/tobiasosborne/canonicalisation/blob/main/docs/components.md)
//! describes both formats.
//!
//! Certificates contain dense tables for one component, never for the whole
//! network. Components with hundreds of ports can already be too large.

use std::collections::{BTreeMap, HashMap, VecDeque};
use std::io::{self, Write};

use super::assembly::Assembly;
use super::catalogue::Class;
use super::kinds::Kind;
use super::{Analysis, ComponentError};
use crate::Generator;
use crate::coset;
use crate::network::open::{Boundary, OpenKind, PortType, Variance};
use crate::network::{CompiledNetwork, Exchange, SlotGenerator};

/// Largest irregular slot group for which moves are written as products.
const SLOT_GROUP_LIMIT: usize = 100_000;

fn sign(negative: bool) -> char {
    if negative { '-' } else { '+' }
}

/// Writes a network in `network-v1` format. Legs are numbered by increasing
/// name.
///
/// # Errors
/// Returns any error writing to the stream.
pub fn write_network(output: &mut impl Write, assembly: &Assembly) -> io::Result<()> {
    let legs: Vec<_> = assembly.legs().collect();
    let boundary = match assembly.boundary() {
        Boundary::Pinned => "pinned",
        Boundary::Free => "free",
    };
    let (factors, ports) = (assembly.factor_count(), assembly.port_count());
    writeln!(
        output,
        "network-v1 {} {factors} {} {boundary}",
        assembly.kinds.len(),
        legs.len()
    )?;
    write!(output, "types {}", assembly.types.len())?;
    for dual in &assembly.duals {
        write!(output, " {dual}")?;
    }
    writeln!(output)?;
    for entry in &assembly.kinds {
        let declaration = &entry.kind.declaration;
        let exchange = match declaration.exchange {
            Exchange::Distinct => "distinct",
            Exchange::Exchangeable { negative: false } => "+",
            Exchange::Exchangeable { negative: true } => "-",
        };
        let generators = &declaration.slot_generators;
        write!(
            output,
            "kind {} {exchange} {}",
            entry.types.len(),
            generators.len()
        )?;
        for slot_type in &entry.types {
            write!(output, " {slot_type}")?;
        }
        writeln!(output)?;
        for generator in generators {
            write!(output, "{}", sign(generator.negative))?;
            for image in &generator.pushforward {
                write!(output, " {image}")?;
            }
            writeln!(output)?;
        }
    }
    write!(output, "factors")?;
    for kind in &assembly.factor_kinds {
        write!(output, " {kind}")?;
    }
    let marked = |marks: Vec<(usize, u64)>, name: &str, output: &mut dyn Write| {
        write!(output, "\n{name} {}", marks.len())?;
        for (point, mark) in marks {
            write!(output, " {point} {mark}")?;
        }
        io::Result::Ok(())
    };
    let factor_marks = (0..factors).map(|factor| (factor, assembly.factor_mark(factor)));
    marked(
        factor_marks.filter(|pair| pair.1 != 0).collect(),
        "marks",
        output,
    )?;
    let end_marks = (0..ports).map(|port| (port, assembly.end_mark(port as u32)));
    marked(
        end_marks.filter(|pair| pair.1 != 0).collect(),
        "ends",
        output,
    )?;
    write!(output, "\nword")?;
    let mut names = HashMap::new();
    for (rank, &(leg, _)) in legs.iter().enumerate() {
        names.insert(leg, rank);
    }
    for port in 0..ports as u32 {
        match assembly.leg_at(port) {
            Some(leg) => write!(output, " {}", ports + names[&leg])?,
            None => write!(output, " {}", assembly.link(port))?,
        }
    }
    writeln!(output)
}

/// Reads a network in `network-v1` format. Kinds are named by their numbers.
///
/// # Errors
/// Describes the first error in the text or the network.
pub fn parse_network(source: &str) -> Result<Assembly, String> {
    let mut tokens = source.split_ascii_whitespace();
    let mut word = |expected: &str| match tokens.next() {
        Some(token) if token == expected || expected.is_empty() => Ok(token.to_owned()),
        Some(token) => Err(format!("expected {expected:?}, found {token:?}")),
        None => Err(format!("expected {expected:?}, found the end")),
    };
    let number = |token: String| -> Result<usize, String> {
        if token.bytes().all(|byte| byte.is_ascii_digit()) {
            token.parse().map_err(|_| format!("{token} is too large"))
        } else {
            Err(format!("expected a number, found {token:?}"))
        }
    };
    let read_sign = |token: String| match token.as_str() {
        "+" => Ok(false),
        "-" => Ok(true),
        _ => Err(format!("expected a sign, found {token:?}")),
    };
    word("network-v1")?;
    let [kinds, factors, legs] = [number(word("")?)?, number(word("")?)?, number(word("")?)?];
    let boundary = match word("")?.as_str() {
        "pinned" => Boundary::Pinned,
        "free" => Boundary::Free,
        other => return Err(format!("unknown boundary {other:?}")),
    };
    word("types")?;
    let mut duals = Vec::new();
    for _ in 0..number(word("")?)? {
        duals.push(number(word("")?)?);
    }
    let mut types = Vec::new();
    for (index, &dual) in duals.iter().enumerate() {
        if duals.get(dual) != Some(&index) {
            return Err(format!("the dual of type {index} is not an involution"));
        }
        types.push(PortType {
            space: index.min(dual).to_string(),
            variance: match index.cmp(&dual) {
                std::cmp::Ordering::Equal => Variance::SelfDual,
                std::cmp::Ordering::Less => Variance::Lower,
                std::cmp::Ordering::Greater => Variance::Upper,
            },
        });
    }
    let mut declarations = Vec::new();
    for index in 0..kinds {
        word("kind")?;
        let arity = number(word("")?)?;
        let exchange = match word("")?.as_str() {
            "distinct" => Exchange::Distinct,
            "+" => Exchange::Exchangeable { negative: false },
            "-" => Exchange::Exchangeable { negative: true },
            other => return Err(format!("unknown exchange rule {other:?}")),
        };
        let generators = number(word("")?)?;
        let mut slots = Vec::new();
        for _ in 0..arity {
            let slot = number(word("")?)?;
            slots.push(
                types
                    .get(slot)
                    .cloned()
                    .ok_or(format!("unknown type {slot}"))?,
            );
        }
        let mut slot_generators = Vec::new();
        for _ in 0..generators {
            let negative = read_sign(word("")?)?;
            let mut pushforward = Vec::new();
            for _ in 0..arity {
                pushforward.push(number(word("")?)?);
            }
            slot_generators.push(SlotGenerator {
                pushforward,
                negative,
            });
        }
        declarations.push(OpenKind {
            // Equal lengths make the order by name the order by number.
            name: format!("{index:020}"),
            slots,
            slot_generators,
            exchange,
        });
    }
    let text = |error: ComponentError| error.to_string();
    let mut assembly = Assembly::new(declarations, boundary).map_err(text)?;
    word("factors")?;
    for _ in 0..factors {
        let kind = number(word("")?)?;
        assembly.add(&format!("{kind:020}")).map_err(text)?;
    }
    let mut marks: [BTreeMap<usize, u64>; 2] = Default::default();
    for (list, name) in marks.iter_mut().zip(["marks", "ends"]) {
        word(name)?;
        for _ in 0..number(word("")?)? {
            let point = number(word("")?)?;
            let mark = number(word("")?)? as u64;
            if mark == 0
                || list
                    .last_key_value()
                    .is_some_and(|(&last, _)| last >= point)
            {
                return Err(format!("invalid mark at {point}"));
            }
            list.insert(point, mark);
        }
    }
    for (&factor, &mark) in &marks[0] {
        assembly.mark(factor, mark).map_err(text)?;
    }
    word("word")?;
    let ports = assembly.port_count();
    let mut links = Vec::new();
    for _ in 0..ports {
        links.push(number(word("")?)?);
    }
    let mut leg_ports = vec![None; legs];
    for (port, &link) in links.iter().enumerate() {
        if link >= ports {
            match leg_ports.get_mut(link - ports) {
                Some(entry @ None) => *entry = Some(port as u32),
                _ => return Err(format!("invalid or repeated leg at port {port}")),
            }
        } else if links[link] != port {
            return Err(format!("the wire at port {port} is not symmetric"));
        } else if port < link {
            let ends = [port, link].map(|port| assembly.port_at(port as u32));
            assembly.join(ends[0], ends[1]).map_err(text)?;
        } else if port == link {
            return Err(format!("port {port} is joined to itself"));
        }
    }
    let leg_ports: Option<Vec<_>> = leg_ports.into_iter().collect();
    assembly.rename_legs(leg_ports.ok_or("a leg is missing")?);
    if marks[1].keys().any(|&port| port >= ports) {
        return Err("invalid mark at a wire end".into());
    }
    assembly.set_ends(&marks[1]);
    match tokens.next() {
        None => Ok(assembly),
        Some(token) => Err(format!("unexpected {token:?} at the end")),
    }
}

impl Class {
    /// Returns the word action whose stabiliser is the symmetry group of this
    /// class. With `pinned` all legs are told apart, and the stabiliser is the
    /// subgroup fixing them.
    ///
    /// Labels are the ports, the classes of legs, one label for each factor and
    /// the ranks of marks. The word lists the mates, followed by the marks of
    /// all ports if there are any. Generators are the slot moves in order of
    /// factors, then the exchanges of neighbouring factors in one frame.
    pub fn action(&self, pinned: bool) -> CompiledNetwork {
        let ports = self.ports();
        let mut word: Vec<_> = self.word().iter().map(|&mate| mate as usize).collect();
        if pinned {
            let open = word.iter_mut().filter(|mate| **mate >= ports);
            for (rank, mate) in open.enumerate() {
                *mate = ports + rank;
            }
        }
        let legs = word
            .iter()
            .map(|&mate| (mate + 1).saturating_sub(ports))
            .max();
        let hidden = ports + legs.unwrap_or(0);
        let ranks = hidden + self.occurrences();
        let marked = !self.form.ends.is_empty();
        let highest = self
            .form
            .ends
            .iter()
            .max()
            .map_or(0, |&rank| rank as usize + 1);
        word.extend(self.form.ends.iter().map(|&rank| ranks + rank as usize));
        let label_count = ranks + highest;
        let length = word.len();
        let generator = |moved: &[(usize, usize)], factors: Option<usize>, negative| {
            let mut positions: Vec<_> = (0..length).collect();
            let mut labels: Vec<_> = (0..label_count).collect();
            for &(port, image) in moved {
                labels[port] = image;
                positions[image] = port;
                if marked {
                    positions[ports + image] = ports + port;
                }
            }
            if let Some(factor) = factors {
                labels.swap(hidden + factor, hidden + factor + 1);
            }
            Generator {
                negative,
                positions,
                labels,
            }
        };
        let kinds: Vec<_> = self
            .kinds
            .iter()
            .flat_map(|(kind, count)| std::iter::repeat_n(kind, *count))
            .collect();
        let mut generators = Vec::new();
        for (factor, kind) in kinds.iter().enumerate() {
            let start = self.slots(factor).start;
            for element in &kind.declaration.slot_generators {
                let images = element.pushforward.iter().enumerate();
                let moved: Vec<_> = images.map(|(a, &b)| (start + a, start + b)).collect();
                generators.push(generator(&moved, None, element.negative));
            }
        }
        for (factor, pair) in self.form.frames.windows(2).enumerate() {
            if pair[0] == pair[1] {
                let (a, b) = (self.slots(factor), self.slots(factor + 1));
                let moved: Vec<_> = a.clone().zip(b.clone()).chain(b.zip(a)).collect();
                generators.push(generator(&moved, Some(factor), kinds[factor].is_odd()));
            }
        }
        CompiledNetwork {
            word,
            label_count,
            generators,
        }
    }
}

/// A class with its certificates and the components that belong to it.
#[derive(Debug)]
struct Record {
    class: std::sync::Arc<Class>,
    /// For the action of the class, then with separate legs if that differs.
    proofs: Vec<coset::Certificate>,
}

/// Evidence for the classes, orders and signs of one network.
#[derive(Debug)]
pub struct Certificate {
    /// Kind of each slot move and its word in the generators of the kind.
    moves: Vec<(u32, Vec<usize>)>,
    records: Vec<Record>,
    /// Number of the assembly's kind for each factor of each class.
    kinds: Vec<Vec<u32>>,
    /// Class, then the factor and slot move for each factor of the class.
    components: Vec<(usize, Vec<(u32, usize)>)>,
}

/// Certifies an analysis. `budget` bounds the nodes of each coset search.
///
/// # Errors
/// Returns an error if a search exceeds the budget, or if an irregular slot
/// group has more than 100,000 elements.
pub fn certify(analysis: &Analysis<'_>, budget: usize) -> Result<Certificate, ComponentError> {
    let assembly = analysis.assembly();
    let mut result = Certificate {
        moves: Vec::new(),
        records: Vec::new(),
        kinds: Vec::new(),
        components: Vec::new(),
    };
    let mut classes = HashMap::new();
    let mut moves: HashMap<(u32, Vec<u32>), usize> = HashMap::new();
    let mut words: HashMap<u32, Words> = HashMap::new();
    for entry in analysis.classes() {
        let class = entry.class();
        let members = entry.members();
        let number = match classes.get(&std::sync::Arc::as_ptr(class)) {
            Some(&number) => number,
            None => {
                let mut proofs = Vec::new();
                let pinned = [false, true];
                let both = class.is_open() && assembly.boundary() == Boundary::Free;
                for &pinned in &pinned[..1 + usize::from(both)] {
                    let action = class.action(pinned);
                    proofs.push(coset::certify(
                        &action.word,
                        action.label_count,
                        &action.generators,
                        budget,
                    )?);
                }
                let number = result.records.len();
                classes.insert(std::sync::Arc::as_ptr(class), number);
                result.records.push(Record {
                    class: std::sync::Arc::clone(class),
                    proofs,
                });
                result.kinds.push(Vec::new());
                number
            }
        };
        for &member in members {
            let ports = analysis.ports(member);
            let mut factors = analysis.factors(member);
            for (place, factor) in factors.iter_mut().enumerate() {
                let kind = assembly.factor_kinds[factor.0 as usize];
                // The canonical slot of each slot of the network.
                let mut images = vec![0; class.slots(place).len()];
                for (slot, port) in class.slots(place).enumerate() {
                    images[(ports[port] - assembly.starts[factor.0 as usize]) as usize] =
                        slot as u32;
                }
                let key = (kind, images);
                factor.1 = match moves.get(&key) {
                    Some(&known) => known,
                    None => {
                        let table = words
                            .entry(kind)
                            .or_insert_with(|| Words::new(&assembly.kinds[kind as usize].kind));
                        let word = table.word(&key.1).ok_or(ComponentError::TooLarge)?;
                        result.moves.push((kind, word));
                        moves.insert(key, result.moves.len() - 1);
                        result.moves.len() - 1
                    }
                };
            }
            if result.kinds[number].is_empty() {
                let kinds = factors.iter().map(|f| assembly.factor_kinds[f.0 as usize]);
                result.kinds[number] = kinds.collect();
            }
            result.components.push((number, factors));
        }
    }
    Ok(result)
}

impl Certificate {
    /// Writes the evidence in `components-v1` format.
    ///
    /// # Errors
    /// Returns any error writing to the stream.
    pub fn write(&self, output: &mut impl Write) -> io::Result<()> {
        writeln!(
            output,
            "components-v1 {} {} {}",
            self.moves.len(),
            self.records.len(),
            self.components.len()
        )?;
        for (kind, word) in &self.moves {
            write!(output, "move {kind} {}", word.len())?;
            for generator in word {
                write!(output, " {generator}")?;
            }
            writeln!(output)?;
        }
        for (record, kinds) in self.records.iter().zip(&self.kinds) {
            let form = &record.class.form;
            write!(output, "class {}", kinds.len())?;
            let numbers = kinds.iter().chain(&form.frames).chain(&form.word);
            for number in numbers {
                write!(output, " {number}")?;
            }
            write!(output, " {}", usize::from(!form.ends.is_empty()))?;
            for rank in &form.ends {
                write!(output, " {rank}")?;
            }
            writeln!(output)?;
            for proof in &record.proofs {
                coset::write_certificate(output, proof)?;
            }
        }
        for (class, factors) in &self.components {
            write!(output, "component {class}")?;
            for (factor, element) in factors {
                write!(output, " {factor} {element}")?;
            }
            writeln!(output)?;
        }
        Ok(())
    }
}

/// Writes slot permutations as products of the declared generators.
struct Words<'a> {
    generators: &'a [SlotGenerator],
    arity: usize,
    symmetric: bool,
    /// All permutations of an irregular group with the last generator used.
    known: HashMap<Vec<u32>, Option<usize>>,
}

impl<'a> Words<'a> {
    fn new(kind: &'a Kind) -> Self {
        let mut result = Self {
            generators: &kind.declaration.slot_generators,
            arity: kind.slots.arity(),
            symmetric: kind.slots.is_symmetric(),
            known: HashMap::new(),
        };
        if !result.symmetric {
            let identity: Vec<_> = (0..result.arity as u32).collect();
            let mut queue = VecDeque::from([identity.clone()]);
            result.known.insert(identity, None);
            while let Some(images) = queue.pop_front() {
                if result.known.len() > SLOT_GROUP_LIMIT {
                    result.known.clear();
                    break;
                }
                for (name, generator) in result.generators.iter().enumerate() {
                    let next: Vec<_> = images
                        .iter()
                        .map(|&slot| generator.pushforward[slot as usize] as u32)
                        .collect();
                    if !result.known.contains_key(&next) {
                        result.known.insert(next.clone(), Some(name));
                        queue.push_back(next);
                    }
                }
            }
        }
        result
    }

    /// Returns a word whose product sends each slot to its image. The word has
    /// the sign of a permitted move.
    fn word(&self, images: &[u32]) -> Option<Vec<usize>> {
        if self.symmetric {
            return Some(self.route(images));
        }
        let mut word = Vec::new();
        let mut at = images.to_vec();
        while let Some(name) = *self.known.get(&at)? {
            word.push(name);
            let generator = &self.generators[name].pushforward;
            let mut back = vec![0; self.arity];
            for (slot, &image) in generator.iter().enumerate() {
                back[image] = slot as u32;
            }
            at = at.iter().map(|&slot| back[slot as usize]).collect();
        }
        word.reverse();
        Some(word)
    }

    /// Moves every slot to its image along the declared transpositions. These
    /// contain a spanning tree of every orbit. The slot for a leaf of the tree
    /// is moved first, and the leaf is then removed.
    fn route(&self, images: &[u32]) -> Vec<usize> {
        // Parent of each slot in a spanning forest, with the generator used.
        let mut parents = vec![None; self.arity];
        let mut order = Vec::with_capacity(self.arity);
        let mut seen = vec![false; self.arity];
        for root in 0..self.arity {
            if std::mem::replace(&mut seen[root], true) {
                continue;
            }
            let mut next = order.len();
            order.push(root);
            while next < order.len() {
                let at = order[next];
                next += 1;
                for (name, generator) in self.generators.iter().enumerate() {
                    let to = generator.pushforward[at];
                    let moved = generator.pushforward.iter().enumerate();
                    let swap = moved.filter(|(slot, image)| slot != *image).count() == 2;
                    if swap && !std::mem::replace(&mut seen[to], true) {
                        parents[to] = Some((at, name));
                        order.push(to);
                    }
                }
            }
        }
        // The destination of the slot that is now at each place.
        let mut wanted: Vec<_> = images.iter().map(|&image| image as usize).collect();
        let mut word = Vec::new();
        for &leaf in order.iter().rev() {
            let mut at = wanted.iter().position(|&target| target == leaf);
            let up = |mut place: usize| {
                let mut path = vec![place];
                while let Some((parent, _)) = parents[place] {
                    path.push(parent);
                    place = parent;
                }
                path
            };
            let here = up(at.take().expect("the images are a permutation"));
            let there = up(leaf);
            // Walk up to the first common place, then down to the leaf.
            let meet = here.iter().position(|place| there.contains(place));
            let meet = meet.expect("an orbit has one tree");
            let down = there.iter().position(|place| *place == here[meet]);
            let down = down.expect("the paths meet");
            let path: Vec<_> = here[..=meet]
                .iter()
                .chain(there[..down].iter().rev())
                .copied()
                .collect();
            for step in path.windows(2) {
                let edge = [(step[0], step[1]), (step[1], step[0])]
                    .into_iter()
                    .find_map(|(child, parent)| {
                        parents[child]
                            .filter(|edge| edge.0 == parent)
                            .map(|edge| edge.1)
                    });
                word.push(edge.expect("the path uses edges of the tree"));
                wanted.swap(step[0], step[1]);
            }
        }
        word
    }
}
