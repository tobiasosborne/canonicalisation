//! Checks coset results against evidence that shares no code with the search.
//!
//! `replay` reads `coset-v1` text and tests each condition of the format with
//! direct definitions. Small groups are also enumerated in full, and large
//! families are compared with closed formulas.

#![forbid(unsafe_code)]

use std::collections::{BTreeMap, BTreeSet, HashMap};

use canonicalisation::coset::{Certificate, CosetError, canonicalise, certify, write_certificate};
use canonicalisation::order::Order;
use canonicalisation::paired;
use canonicalisation::{Generator, Sign};

/// Pushforward images of positions, labels, then two sign points.
type Element = Vec<usize>;

fn embed(generator: &Generator) -> Element {
    let n = generator.positions.len();
    let sign = n + generator.labels.len();
    let mut images = vec![0; n];
    for (output, &source) in generator.positions.iter().enumerate() {
        images[source] = output;
    }
    images.extend(generator.labels.iter().map(|label| n + label));
    images.extend(if generator.negative {
        [sign + 1, sign]
    } else {
        [sign, sign + 1]
    });
    images
}

fn mul(a: &[usize], b: &[usize]) -> Element {
    a.iter().map(|&point| b[point]).collect()
}

fn inv(a: &[usize]) -> Element {
    let mut result = vec![0; a.len()];
    for (point, &image) in a.iter().enumerate() {
        result[image] = point;
    }
    result
}

fn is_one(a: &[usize]) -> bool {
    a.iter().enumerate().all(|(point, &image)| point == image)
}

/// The word with entry `q(x[i])` at output position `p(i)`.
fn act(word: &[usize], element: &[usize]) -> Vec<usize> {
    let n = word.len();
    let mut result = vec![usize::MAX; n];
    for (source, &label) in word.iter().enumerate() {
        result[element[source]] = element[n + label] - n;
    }
    result
}

struct Reader<'a>(std::str::SplitAsciiWhitespace<'a>);

type Checked<T> = Result<T, &'static str>;

fn need(condition: bool, reason: &'static str) -> Checked<()> {
    condition.then_some(()).ok_or(reason)
}

impl Reader<'_> {
    fn word(&mut self) -> Checked<&str> {
        self.0.next().ok_or("missing token")
    }

    fn expect(&mut self, literal: &str) -> Checked<()> {
        need(self.word()? == literal, "unexpected keyword")
    }

    fn number(&mut self) -> Checked<usize> {
        self.word()?.parse().map_err(|_| "expected a number")
    }

    fn numbers(&mut self, count: usize) -> Checked<Vec<usize>> {
        (0..count).map(|_| self.number()).collect()
    }

    fn element(&mut self, n: usize, m: usize) -> Checked<Element> {
        let negative = match self.word()? {
            "+" => false,
            "-" => true,
            _ => return Err("expected a sign"),
        };
        let positions = self.numbers(n)?;
        let labels = self.numbers(m)?;
        for table in [&positions, &labels] {
            let distinct: BTreeSet<_> = table.iter().collect();
            need(
                distinct.len() == table.len() && table.iter().all(|&v| v < table.len()),
                "not a permutation",
            )?;
        }
        Ok(embed(&Generator {
            negative,
            positions,
            labels,
        }))
    }
}

struct Level {
    base: usize,
    generators: Vec<Element>,
    points: Vec<usize>,
    representatives: Vec<Element>,
}

struct Chain(Vec<Level>);

impl Chain {
    /// Reads and checks a base and strong generating set for `inputs`.
    fn read(reader: &mut Reader, degree: usize, inputs: &[Element]) -> Checked<Self> {
        reader.expect("program")?;
        let mut elements = vec![(0..degree).collect::<Element>()];
        elements.extend(inputs.iter().cloned());
        for _ in 0..reader.number()? {
            let quotient = match reader.word()? {
                "*" => false,
                "/" => true,
                _ => return Err("unknown program step"),
            };
            let (a, b) = (reader.number()?, reader.number()?);
            let a = elements.get(a).ok_or("later program operand")?;
            let b = elements.get(b).ok_or("later program operand")?;
            let value = if quotient { mul(a, &inv(b)) } else { mul(a, b) };
            elements.push(value);
        }
        reader.expect("strong")?;
        let count = reader.number()?;
        let strong = reader
            .numbers(count)?
            .into_iter()
            .map(|id| elements.get(id).cloned().ok_or("unknown strong generator"))
            .collect::<Checked<Vec<_>>>()?;

        reader.expect("levels")?;
        let mut levels: Vec<Level> = Vec::new();
        for _ in 0..reader.number()? {
            let base = reader.number()?;
            need(base < degree, "base out of range")?;
            let count = reader.number()?;
            let previous = levels.last().map_or(strong.len(), |l| l.generators.len());
            need(count <= previous, "residual generators must be nested")?;
            let generators = strong[..count].to_vec();
            for level in &levels {
                need(
                    generators.iter().all(|g| g[level.base] == level.base),
                    "residual generator moves an earlier base",
                )?;
            }
            let mut points = vec![base];
            let mut representatives = vec![elements[0].clone()];
            for _ in 0..reader.number()? {
                let (parent, name) = (reader.number()?, reader.number()?);
                let generator = generators.get(name).ok_or("unknown edge generator")?;
                let from = *points.get(parent).ok_or("unknown edge parent")?;
                need(!points.contains(&generator[from]), "repeated orbit point")?;
                points.push(generator[from]);
                representatives.push(mul(&representatives[parent], generator));
            }
            for point in &points {
                need(
                    generators.iter().all(|g| points.contains(&g[*point])),
                    "open orbit",
                )?;
            }
            levels.push(Level {
                base,
                generators,
                points,
                representatives,
            });
        }

        let chain = Self(levels);
        for (depth, level) in chain.0.iter().enumerate() {
            for (point, representative) in level.points.iter().zip(&level.representatives) {
                for generator in &level.generators {
                    let to = level
                        .points
                        .iter()
                        .position(|p| *p == generator[*point])
                        .ok_or("open orbit")?;
                    let relation = mul(
                        &mul(representative, generator),
                        &inv(&level.representatives[to]),
                    );
                    need(
                        chain.contains(depth + 1, relation),
                        "relation fails to sift",
                    )?;
                }
            }
        }
        need(
            inputs.iter().all(|g| chain.contains(0, g.clone())),
            "generator outside the chain",
        )?;
        Ok(chain)
    }

    fn contains(&self, depth: usize, mut element: Element) -> bool {
        for level in &self.0[depth.min(self.0.len())..] {
            let Some(entry) = level.points.iter().position(|p| *p == element[level.base]) else {
                return false;
            };
            element = mul(&element, &inv(&level.representatives[entry]));
        }
        is_one(&element)
    }

    fn residual(&self, depth: usize) -> &[Element] {
        self.0.get(depth).map_or(&[], |level| &level.generators)
    }

    fn order(&self) -> Order {
        self.0.iter().map(|level| level.points.len()).product()
    }
}

/// What an accepted certificate establishes.
#[derive(Debug, PartialEq)]
struct Claim {
    sign: char,
    word: Vec<usize>,
    group: Order,
    stabiliser: Order,
}

struct Tree<'a> {
    input: &'a [usize],
    best: Vec<usize>,
    transport: Element,
    fixers: Vec<Element>,
    group: Chain,
    stabiliser: Chain,
    seen: Vec<(usize, Element)>,
    left: usize,
    /// The least point in each orbit of the residual group at each depth.
    minima: Vec<Vec<usize>>,
}

impl Tree<'_> {
    fn prunable(&self, depth: usize, transport: &[usize]) -> bool {
        let word = act(self.input, transport);
        let n = word.len();
        let minima = &self.minima[depth];
        let mut least = BTreeMap::new();
        for (position, label) in word.iter().enumerate() {
            let entry = least.entry(minima[position]).or_insert(usize::MAX);
            *entry = minima[n + label].min(*entry);
        }
        let bound: Vec<_> = (0..n).map(|p| least[&minima[p]] - n).collect();
        bound > self.best
    }

    fn visit(&mut self, reader: &mut Reader, depth: usize, transport: Element) -> Checked<()> {
        need(self.left > 0, "too many vertices")?;
        self.left -= 1;
        self.seen.push((depth, transport.clone()));
        match reader.word()? {
            "prune" => need(self.prunable(depth, &transport), "bound does not prune"),
            "leaf" => {
                let word = act(self.input, &transport);
                let residual = self.group.residual(depth);
                need(
                    residual.iter().all(|g| act(&word, g) == word),
                    "leaf is not fixed",
                )?;
                need(word >= self.best, "leaf is below the result")?;
                if word > self.best {
                    return Ok(());
                }
                let back = inv(&transport);
                need(
                    self.stabiliser
                        .contains(0, mul(&transport, &inv(&self.transport)))
                        && residual
                            .iter()
                            .all(|g| self.stabiliser.contains(0, mul(&mul(&transport, g), &back))),
                    "missing stabiliser element",
                )
            }
            "reuse" => {
                let earlier = reader.number()?;
                need(earlier + 1 < self.seen.len(), "reuse must refer back")?;
                let (level, other) = &self.seen[earlier];
                need(*level == depth, "reuse at another depth")?;
                need(
                    act(self.input, other) == act(self.input, &transport),
                    "reuse of another word",
                )?;
                need(
                    self.stabiliser.contains(0, mul(&transport, &inv(other))),
                    "missing stabiliser element",
                )
            }
            "split" => self.split(reader, depth, transport),
            _ => Err("unknown vertex"),
        }
    }

    fn split(&mut self, reader: &mut Reader, depth: usize, transport: Element) -> Checked<()> {
        need(depth < self.group.0.len(), "split below the last level")?;
        let points = self.group.0[depth].points.clone();
        let count = reader.number()?;
        let children = reader.numbers(count)?;
        need(children.iter().all(|&c| c < points.len()), "unknown child")?;
        let mut reached = children.clone();
        let back = inv(&transport);
        for _ in 0..reader.number()? {
            let (from, name) = (reader.number()?, reader.number()?);
            let from = *reached.get(from).ok_or("later symmetry source")?;
            let fixer = self.fixers.get(name).ok_or("unknown symmetry")?;
            let moved = mul(&mul(&back, fixer), &transport);
            need(
                self.group.0[..depth]
                    .iter()
                    .all(|l| moved[l.base] == l.base),
                "symmetry leaves the coset",
            )?;
            let to = points.iter().position(|p| *p == moved[points[from]]);
            reached.push(to.ok_or("symmetry leaves the orbit")?);
        }
        let step = |entry: usize| inv(&self.group.0[depth].representatives[entry]);
        let steps: Vec<_> = children
            .iter()
            .map(|&c| mul(&transport, &step(c)))
            .collect();
        for entry in (0..points.len()).filter(|entry| !reached.contains(entry)) {
            need(
                self.prunable(depth + 1, &mul(&transport, &step(entry))),
                "uncovered child",
            )?;
        }
        for child in steps {
            self.visit(reader, depth + 1, child)?;
        }
        Ok(())
    }
}

fn replay(input: &[usize], m: usize, generators: &[Generator], text: &str) -> Checked<Claim> {
    let n = input.len();
    let degree = n + m + 2;
    let mut reader = Reader(text.split_ascii_whitespace());
    reader.expect("coset-v1")?;
    reader.expect("group")?;
    let inputs: Vec<_> = generators.iter().map(embed).collect();
    let group = Chain::read(&mut reader, degree, &inputs)?;
    reader.expect("fixers")?;
    let mut fixers = Vec::new();
    for _ in 0..reader.number()? {
        let fixer = reader.element(n, m)?;
        need(group.contains(0, fixer.clone()), "fixer outside the group")?;
        need(act(input, &fixer) == input, "fixer moves the input")?;
        fixers.push(fixer);
    }
    reader.expect("stabiliser")?;
    let stabiliser = Chain::read(&mut reader, degree, &fixers)?;
    reader.expect("result")?;
    let sign = match reader.word()? {
        "+" => '+',
        "-" => '-',
        "0" => '0',
        _ => return Err("unknown result sign"),
    };
    let best = reader.numbers(n)?;
    reader.expect("transporter")?;
    let transport = reader.element(n, m)?;
    need(group.contains(0, transport.clone()), "transport outside")?;
    need(
        act(input, &transport) == best,
        "transport misses the result",
    )?;
    let odd = |element: &Element| element[n + m] != n + m;
    let expected = if fixers.iter().any(odd) {
        '0'
    } else if odd(&transport) {
        '-'
    } else {
        '+'
    };
    need(sign == expected, "wrong sign")?;

    // Orbit minima by relaxation to a fixed point.
    let minima = (0..=group.0.len())
        .map(|depth| {
            let mut least: Vec<_> = (0..degree).collect();
            loop {
                let before = least.clone();
                for generator in group.residual(depth) {
                    for point in 0..degree {
                        let joined = least[point].min(least[generator[point]]);
                        least[point] = joined;
                        least[generator[point]] = joined;
                    }
                }
                if least == before {
                    break least;
                }
            }
        })
        .collect();
    reader.expect("search")?;
    let left = reader.number()?;
    let mut tree = Tree {
        input,
        best,
        transport,
        fixers,
        group,
        stabiliser,
        seen: Vec::new(),
        left,
        minima,
    };
    tree.visit(&mut reader, 0, (0..degree).collect())?;
    need(tree.left == 0, "missing vertices")?;
    need(reader.0.next().is_none(), "trailing tokens")?;
    Ok(Claim {
        sign,
        word: tree.best,
        group: tree.group.order(),
        stabiliser: tree.stabiliser.order(),
    })
}

fn text(certificate: &Certificate) -> String {
    let mut output = Vec::new();
    write_certificate(&mut output, certificate).unwrap();
    String::from_utf8(output).unwrap()
}

fn symbol(sign: Sign) -> char {
    match sign {
        Sign::Positive => '+',
        Sign::Negative => '-',
        Sign::Zero => '0',
    }
}

/// Solves with both entry points, replays the evidence and compares them.
fn solve(input: &[usize], m: usize, generators: &[Generator]) -> (Claim, Certificate) {
    const BUDGET: usize = 1_000_000;
    let certificate = certify(input, m, generators, BUDGET).unwrap();
    let claim = replay(input, m, generators, &text(&certificate)).unwrap();
    assert_eq!(claim.sign, symbol(certificate.sign()));
    assert_eq!(claim.word, certificate.word());
    assert_eq!(claim.group, certificate.group_order());
    assert_eq!(claim.stabiliser, certificate.stabiliser_order());

    let result = canonicalise(input, m, generators, BUDGET).unwrap();
    assert_eq!(claim.sign, symbol(result.sign()));
    assert_eq!(claim.word, result.word());
    assert_eq!(claim.group, result.group_order());
    assert_eq!(claim.stabiliser, result.stabiliser_order());
    assert_eq!(result.orbit_size(), certificate.orbit_size());
    assert_eq!(
        act(input, &embed(result.transporter())),
        claim.word,
        "the transporter reaches the word"
    );
    assert_eq!(result.odd_stabiliser().is_some(), claim.sign == '0');
    for fixer in result.stabiliser_generators() {
        assert_eq!(act(input, &embed(fixer)), input);
    }
    (claim, certificate)
}

/// Lists a group, or returns `None` beyond the limit.
fn enumerate(degree: usize, generators: &[Element], limit: usize) -> Option<BTreeSet<Element>> {
    let one: Element = (0..degree).collect();
    let mut group = BTreeSet::from([one.clone()]);
    let mut pending = vec![one];
    while let Some(element) = pending.pop() {
        for generator in generators {
            let product = mul(&element, generator);
            if !group.contains(&product) {
                if group.len() == limit {
                    return None;
                }
                group.insert(product.clone());
                pending.push(product);
            }
        }
    }
    Some(group)
}

/// Compares every claim with a listing of the whole group.
fn check_exhaustively(input: &[usize], m: usize, generators: &[Generator]) -> Option<Claim> {
    let n = input.len();
    let degree = n + m + 2;
    let embedded: Vec<_> = generators.iter().map(embed).collect();
    let group = enumerate(degree, &embedded, 3_000)?;
    let words: BTreeMap<Vec<usize>, BTreeSet<bool>> =
        group.iter().fold(BTreeMap::new(), |mut words, element| {
            words
                .entry(act(input, element))
                .or_default()
                .insert(element[n + m] != n + m);
            words
        });
    let (least, signs) = words.first_key_value().unwrap();
    let sign = match (signs.contains(&false), signs.contains(&true)) {
        (true, true) => '0',
        (true, false) => '+',
        _ => '-',
    };
    let fixing: BTreeSet<_> = group
        .iter()
        .filter(|element| act(input, element) == input)
        .cloned()
        .collect();

    let (claim, certificate) = solve(input, m, generators);
    assert_eq!(&claim.word, least);
    assert_eq!(claim.sign, sign);
    assert_eq!(claim.group.to_string(), group.len().to_string());
    assert_eq!(claim.stabiliser.to_string(), fixing.len().to_string());
    assert_eq!(
        certificate.orbit_size().to_string(),
        words.len().to_string()
    );
    let result = canonicalise(input, m, generators, 1_000_000).unwrap();
    for fixers in [
        certificate.stabiliser_generators(),
        result.stabiliser_generators(),
    ] {
        let fixers: Vec<_> = fixers.iter().map(embed).collect();
        assert_eq!(enumerate(degree, &fixers, 3_000).unwrap(), fixing);
    }
    assert!(group.contains(&embed(certificate.transporter())));
    Some(claim)
}

struct Random(u64);

impl Random {
    fn below(&mut self, bound: usize) -> usize {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        (self.0 >> 20) as usize % bound
    }

    fn permutation(&mut self, size: usize) -> Vec<usize> {
        let mut images: Vec<_> = (0..size).collect();
        for last in (1..size).rev() {
            images.swap(last, self.below(last + 1));
        }
        images
    }
}

/// A move of ports. The label at a port names its partner and moves with it.
fn port_move(images: Vec<usize>, m: usize, negative: bool) -> Generator {
    let positions = inv(&images);
    let mut labels = images;
    labels.extend(labels.len()..m);
    Generator {
        negative,
        positions,
        labels,
    }
}

fn swap(size: usize, pairs: &[(usize, usize)]) -> Vec<usize> {
    let mut images: Vec<_> = (0..size).collect();
    for &(a, b) in pairs {
        images.swap(a, b);
    }
    images
}

/// Interchangeable vertices with fully symmetric or antisymmetric slots.
fn network(vertices: usize, arity: usize, negative: bool) -> Vec<Generator> {
    let n = vertices * arity;
    let mut generators = Vec::new();
    for vertex in 0..vertices {
        for slot in 1..arity {
            let port = vertex * arity + slot;
            generators.push(port_move(swap(n, &[(port - 1, port)]), n, negative));
        }
    }
    for vertex in 1..vertices {
        let start = vertex * arity;
        let pairs: Vec<_> = (start..start + arity).map(|p| (p - arity, p)).collect();
        generators.push(port_move(swap(n, &pairs), n, false));
    }
    generators
}

fn matching(pairs: impl Iterator<Item = (usize, usize)>, n: usize) -> Vec<usize> {
    let mut word = vec![usize::MAX; n];
    for (a, b) in pairs {
        word[a] = b;
        word[b] = a;
    }
    word
}

#[test]
fn random_actions_match_complete_enumeration() {
    let mut random = Random(0x5eed_0001);
    // Unique negative signs are rare here, so sample until each kind is common.
    let mut signs = BTreeMap::from([('+', 0), ('-', 0), ('0', 0)]);
    while signs.values().any(|&count| count < 40) {
        let n = random.below(6);
        let m = 1 + random.below(5);
        let coupled = m >= n && random.below(3) == 0;
        let input: Vec<_> = (0..n).map(|_| random.below(m)).collect();
        let generators: Vec<_> = (0..random.below(4))
            .map(|_| {
                let negative = random.below(2) == 1;
                if coupled {
                    return port_move(random.permutation(n), m, negative);
                }
                // Mixing in identities gives independent and invisible moves.
                let identity = |size| (0..size).collect();
                Generator {
                    negative,
                    positions: match random.below(3) {
                        0 => identity(n),
                        _ => random.permutation(n),
                    },
                    labels: match random.below(3) {
                        0 => identity(m),
                        _ => random.permutation(m),
                    },
                }
            })
            .collect();
        if let Some(claim) = check_exhaustively(&input, m, &generators) {
            *signs.entry(claim.sign).or_insert(0) += 1;
        }
    }
}

#[test]
fn small_networks_match_complete_enumeration() {
    let mut random = Random(0x5eed_0002);
    for (vertices, arity) in [(2, 3), (3, 2), (4, 2), (2, 4)] {
        for negative in [false, true] {
            for _ in 0..12 {
                let n = vertices * arity;
                let ports = random.permutation(n);
                let input = matching(ports.chunks(2).map(|p| (p[0], p[1])), n);
                check_exhaustively(&input, n, &network(vertices, arity, negative)).unwrap();
            }
        }
    }
}

#[test]
fn an_equivalent_input_has_the_same_answer() {
    let mut random = Random(0x5eed_0003);
    for _ in 0..12 {
        let generators = network(6, 3, true);
        let ports = random.permutation(18);
        let input = matching(ports.chunks(2).map(|p| (p[0], p[1])), 18);
        let (claim, _) = solve(&input, 18, &generators);
        let mut moved = input;
        let mut odd = false;
        for _ in 0..60 {
            let generator = &generators[random.below(generators.len())];
            moved = act(&moved, &embed(generator));
            odd ^= generator.negative;
        }
        let (other, _) = solve(&moved, 18, &generators);
        assert_eq!(claim.word, other.word);
        assert_eq!(claim.stabiliser, other.stabiliser);
        let flipped = match (claim.sign, odd) {
            ('+', true) => '-',
            ('-', true) => '+',
            (sign, _) => sign,
        };
        assert_eq!(flipped, other.sign);
    }
}

fn pair_symmetries(pairs: usize) -> Vec<Generator> {
    let n = 2 * pairs;
    let identity: Vec<_> = (0..n).collect();
    let mut generators = Vec::new();
    let mut side = |images: Vec<usize>, negative| {
        generators.push(Generator {
            negative,
            positions: images.clone(),
            labels: identity.clone(),
        });
        generators.push(Generator {
            negative: false,
            positions: identity.clone(),
            labels: images,
        });
    };
    for pair in 0..pairs {
        side(swap(n, &[(2 * pair, 2 * pair + 1)]), true);
    }
    for pair in 1..pairs {
        let port = 2 * pair;
        side(swap(n, &[(port - 2, port), (port - 1, port + 1)]), false);
    }
    generators
}

#[test]
fn twenty_port_wirings_match_their_closed_classification() {
    // One wiring per class, scrambled by a random boundary symmetry.
    let mut random = Random(0x5eed_0004);
    let generators = pair_symmetries(10);
    let embedded: Vec<_> = generators.iter().map(embed).collect();
    let mut words = HashMap::new();
    let mut surviving = 0;
    let mut total = Order::zero();
    for signature in paired::signatures(10).unwrap() {
        let mut input = signature.representative();
        for _ in 0..80 {
            input = act(&input, &embedded[random.below(embedded.len())]);
        }
        let result = canonicalise(&input, 20, &generators, 20_000).unwrap();
        let class = paired::canonicalise(&input).unwrap();
        assert_eq!(class.signature(), &signature);
        assert_eq!(result.sign() == Sign::Zero, !signature.survives());
        assert_eq!(
            result.stabiliser_order(),
            signature.exact_stabiliser_order()
        );
        assert_eq!(result.orbit_size(), signature.exact_orbit_size());
        assert_eq!(result.group_order().to_string(), "13807847410237440000");
        let least = paired::canonicalise(result.word()).unwrap();
        assert_eq!(least.signature(), &signature);
        surviving += usize::from(result.sign() != Sign::Zero);
        total += &result.orbit_size();
        assert_eq!(words.insert(result.word().to_vec(), signature), None);
    }
    assert_eq!((words.len(), surviving), (42, 7));
    assert_eq!(total, (1..=20).product());
}

#[test]
fn paired_certificates_replay() {
    let mut random = Random(0x5eed_0005);
    for pairs in [1, 2, 3, 5] {
        let generators = pair_symmetries(pairs);
        for _ in 0..4 {
            let input = random.permutation(2 * pairs);
            let signature = paired::canonicalise(&input).unwrap().signature().clone();
            let (claim, _) = solve(&input, 2 * pairs, &generators);
            assert_eq!(claim.stabiliser, signature.exact_stabiliser_order());
            assert_eq!(claim.sign == '0', !signature.survives());
        }
    }
}

#[test]
fn repeated_components_need_one_branch_per_symmetry_class() {
    // Eight copies of two vertices joined by three lines. Each pair has 3!
    // rearrangements of its lines and an exchange of its ends.
    let n = 48;
    let input = matching((0..n).filter(|p| p % 6 < 3).map(|p| (p, p + 3)), n);
    let mut moved = input;
    let mut random = Random(0x5eed_0006);
    for negative in [false, true] {
        let generators = network(16, 3, negative);
        for _ in 0..100 {
            moved = act(&moved, &embed(&generators[random.below(generators.len())]));
        }
        let result = canonicalise(&moved, n, &generators, 600).unwrap();
        // Each line moves both of its ports, so the fixers are all even.
        assert_ne!(result.sign(), Sign::Zero);
        let expected: Order = (1..=8).flat_map(|copy| [copy, 12]).product();
        assert_eq!(result.stabiliser_order(), expected);
    }
}

#[test]
fn interchangeable_slots_sort_the_word() {
    let mut random = Random(0x5eed_0007);
    for (n, m, negative) in [(24, 3, false), (24, 3, true), (12, 40, true)] {
        let input: Vec<_> = (0..n).map(|_| random.below(m)).collect();
        let generators: Vec<_> = (1..n)
            .map(|slot| Generator {
                negative,
                positions: swap(n, &[(slot - 1, slot)]),
                labels: (0..m).collect(),
            })
            .collect();
        let (claim, _) = solve(&input, m, &generators);
        let mut sorted = input.clone();
        sorted.sort_unstable();
        assert_eq!(claim.word, sorted);
        let multiplicities: Vec<_> = sorted.chunk_by(|a, b| a == b).map(<[_]>::len).collect();
        let expected: Order = multiplicities.iter().flat_map(|&k| 1..=k).product();
        assert_eq!(claim.stabiliser, expected);
        let inversions = (0..n)
            .flat_map(|j| (0..j).map(move |i| (i, j)))
            .filter(|&(i, j)| input[i] > input[j])
            .count();
        let sign = if !negative {
            '+'
        } else if multiplicities.iter().any(|&k| k > 1) {
            '0'
        } else if inversions % 2 == 1 {
            '-'
        } else {
            '+'
        };
        assert_eq!(claim.sign, sign);
    }
}

#[test]
fn labels_that_never_occur_leave_no_trace() {
    // Label 5 is absent and fixed, while 7 and 8 are absent but exchanged.
    let generators = [
        Generator {
            negative: true,
            positions: vec![1, 0, 2],
            labels: vec![0, 1, 2, 3, 4, 5, 6, 8, 7, 9],
        },
        Generator {
            negative: false,
            positions: vec![0, 1, 2],
            labels: vec![0, 1, 6, 3, 4, 5, 2, 7, 8, 9],
        },
    ];
    let claim = check_exhaustively(&[9, 6, 6], 10, &generators).unwrap();
    assert_eq!((claim.word, claim.sign), (vec![2, 9, 2], '-'));
    assert_eq!(claim.group.to_string(), "4");
    assert_eq!(claim.stabiliser, Order::one());

    // Gaps between used labels have to survive in both directions.
    let mut random = Random(0x5eed_0008);
    for _ in 0..100 {
        let (n, m) = (1 + random.below(5), 20 + random.below(20));
        let pool = [random.below(m), random.below(m), random.below(m)];
        let input: Vec<_> = (0..n).map(|_| pool[random.below(3)]).collect();
        let generators: Vec<_> = (0..2)
            .map(|_| Generator {
                negative: random.below(3) == 0,
                positions: swap(n, &[(random.below(n), random.below(n))]),
                labels: swap(m, &[(pool[random.below(3)], random.below(m))]),
            })
            .collect();
        check_exhaustively(&input, m, &generators).unwrap();
    }
}

#[test]
fn a_changed_token_cannot_change_an_accepted_claim() {
    let four_cycle = matching([(0, 2), (3, 4), (5, 6), (7, 1)].into_iter(), 8);
    let cases = [
        (vec![1, 0], 2, network(1, 2, true)),
        (vec![0, 1, 2], 3, gluing(3)),
        (four_cycle, 8, network(4, 2, true)),
        (vec![3, 0, 1, 1], 5, noncommuting()),
        (vec![2, 5, 0, 3, 1, 4], 6, pair_symmetries(3)),
    ];
    for (input, m, generators) in cases {
        let (claim, certificate) = solve(&input, m, &generators);
        let text = text(&certificate);
        let tokens: Vec<_> = text.split_ascii_whitespace().collect();
        let mut rejected = 0;
        let mut tried = 0;
        for index in 0..tokens.len() {
            let options: Vec<String> = match tokens[index].parse::<usize>() {
                Ok(value) => (0..=6)
                    .chain([value + 1, usize::MAX])
                    .filter(|&other| other != value)
                    .map(|other| other.to_string())
                    .collect(),
                Err(_) => ["+", "-", "0", "*", "/", "leaf", "prune", "split"]
                    .into_iter()
                    .filter(|&other| other != tokens[index])
                    .map(Into::into)
                    .collect(),
            };
            for option in options {
                let mut changed: Vec<&str> = tokens.clone();
                changed[index] = &option;
                tried += 1;
                match replay(&input, m, &generators, &changed.join(" ")) {
                    // Another route or generating set can also be valid.
                    Ok(other) => assert_eq!(other, claim, "token {index} as {option}"),
                    Err(_) => rejected += 1,
                }
            }
            let mut shorter = tokens.clone();
            shorter.remove(index);
            if let Ok(other) = replay(&input, m, &generators, &shorter.join(" ")) {
                assert_eq!(other, claim, "without token {index}");
            }
        }
        assert!(10 * rejected > 9 * tried, "{rejected} of {tried}");
    }
}

fn gluing(n: usize) -> Vec<Generator> {
    let identity: Vec<_> = (0..n).collect();
    (1..n)
        .flat_map(|port| {
            let images = swap(n, &[(port - 1, port)]);
            [
                (images.clone(), identity.clone()),
                (identity.clone(), images),
            ]
        })
        .enumerate()
        .map(|(index, (positions, labels))| Generator {
            negative: index % 2 == 0,
            positions,
            labels,
        })
        .collect()
}

fn noncommuting() -> Vec<Generator> {
    vec![
        Generator {
            negative: true,
            positions: vec![1, 2, 3, 0],
            labels: vec![1, 2, 3, 0, 4],
        },
        Generator {
            negative: true,
            positions: vec![1, 0, 2, 3],
            labels: vec![0, 2, 1, 3, 4],
        },
    ]
}

#[test]
fn a_hand_written_certificate_replays() {
    let swap = network(1, 2, true);
    // The labels stay put, unlike in `network`, so only the word is reversed.
    let generators = [Generator {
        labels: vec![0, 1],
        ..swap[0].clone()
    }];
    let text = "coset-v1 group program 0 strong 1 1 levels 1 0 1 1 0 0 \
                fixers 0 stabiliser program 0 strong 0 levels 0 \
                result - 0 1 transporter - 1 0 0 1 search 2 split 1 1 0 leaf";
    let claim = replay(&[1, 0], 2, &generators, text).unwrap();
    assert_eq!((claim.sign, claim.word), ('-', vec![0, 1]));
    for (from, to, reason) in [
        ("split 1 1 0", "split 1 0 0", "uncovered child"),
        ("result - 0 1", "result + 0 1", "wrong sign"),
        ("1 0 1 1 0 0", "0", "generator outside the chain"),
        ("leaf", "leaf leaf", "trailing tokens"),
    ] {
        assert!(text.contains(from));
        let changed = text.replacen(from, to, 1);
        assert_eq!(
            replay(&[1, 0], 2, &generators, &changed),
            Err(reason),
            "{changed}"
        );
    }
}

#[test]
fn budgets_and_invalid_actions_fail_without_a_certificate() {
    let generators = network(4, 2, false);
    let input = matching([(0, 2), (3, 4), (5, 6), (7, 1)].into_iter(), 8);
    let needed = canonicalise(&input, 8, &generators, 1_000).unwrap().stats();
    for budget in 0..needed.visited {
        for error in [
            canonicalise(&input, 8, &generators, budget).unwrap_err(),
            certify(&input, 8, &generators, budget).unwrap_err(),
        ] {
            assert!(
                matches!(error, CosetError::NodeBudgetExceeded { node_budget } if node_budget == budget)
            );
        }
    }
    assert!(certify(&input, 8, &generators, needed.visited).is_ok());
    assert!(matches!(
        certify(&[2], 2, &[], 1),
        Err(CosetError::InvalidAction(_))
    ));
}
