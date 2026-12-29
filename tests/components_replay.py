"""Check component evidence without using the Rust analysis.

usage: components_replay.py PRODUCER CANON_CHECK [WORKERS]

Three readers of the same networks are compared with the producer's answer.

1. `verify` replays the evidence. It rebuilds each class action, sends the coset
   certificates to the Lean checker, and recomputes every order from them.
2. `enumerate_moves` ignores the evidence. It lists every declared move of the
   whole flat network and counts those that preserve it.
3. The mutations at the end damage the evidence and must all be rejected.
"""

from collections import Counter, defaultdict
from concurrent.futures import ThreadPoolExecutor
from itertools import permutations, product
from math import factorial, prod
from pathlib import Path
import re
import subprocess
import sys
import tempfile


class Invalid(Exception):
    """The evidence or the problem is not acceptable."""


def require(condition, message):
    if not condition:
        raise Invalid(message)


class Reader:
    def __init__(self, text):
        self.tokens = text.split()
        self.at = 0

    def word(self, expected=None):
        require(self.at < len(self.tokens), "unexpected end")
        token = self.tokens[self.at]
        self.at += 1
        require(expected is None or token == expected, f"expected {expected}, found {token}")
        return token

    def number(self, bound=None):
        token = self.word()
        require(re.fullmatch("[0-9]+", token), f"expected a number, found {token}")
        value = int(token)
        require(bound is None or value < bound, f"{value} is out of range")
        return value

    def numbers(self, count, bound=None):
        return [self.number(bound) for _ in range(count)]

    def sign(self):
        token = self.word()
        require(token in "+-", f"expected a sign, found {token}")
        return token == "-"

    def end(self):
        require(self.at == len(self.tokens), "unexpected tokens at the end")


class Network:
    """A flat network. All permutations are lists of images."""

    def __init__(self, text):
        read = Reader(text)
        read.word("network-v1")
        kinds, factors, legs = read.numbers(3)
        self.boundary = read.word()
        require(self.boundary in ("free", "pinned"), "unknown boundary")
        read.word("types")
        types = read.number()
        dual = read.numbers(types, types)
        require(all(dual[dual[t]] == t for t in range(types)), "duals are not an involution")
        self.kinds = []
        for _ in range(kinds):
            read.word("kind")
            arity, exchange, count = read.number(), read.word(), read.number()
            require(exchange in ("distinct", "+", "-"), "unknown exchange rule")
            slots = read.numbers(arity, types)
            moves = []
            for _ in range(count):
                negative, images = read.sign(), read.numbers(arity, arity)
                require(sorted(images) == list(range(arity)), "not a permutation")
                require(all(slots[i] == slots[images[i]] for i in range(arity)), "type changed")
                moves.append((tuple(images), negative))
            self.kinds.append((slots, exchange, moves))
        read.word("factors")
        self.factors = read.numbers(factors, kinds)
        self.starts = [0]
        self.owners, self.port_types = [], []
        for factor, kind in enumerate(self.factors):
            slots = self.kinds[kind][0]
            self.owners += [factor] * len(slots)
            self.port_types += slots
            self.starts.append(len(self.owners))
        self.ports, self.legs = len(self.owners), legs
        self.marks = self.read_marks(read, "marks", factors)
        self.ends = self.read_marks(read, "ends", self.ports)
        read.word("word")
        self.word = read.numbers(self.ports, self.ports + legs)
        read.end()
        named = sorted(mate - self.ports for mate in self.word if mate >= self.ports)
        require(named == list(range(legs)), "legs are not used once each")
        for port, mate in enumerate(self.word):
            if mate < self.ports:
                require(mate != port and self.word[mate] == port, "wires are not symmetric")
                require(self.port_types[mate] == dual[self.port_types[port]], "types not dual")
        seen = Counter()
        self.identities = []
        for kind in self.factors:
            seen[kind] += 1
            self.identities.append(seen[kind] if self.kinds[kind][1] == "distinct" else 0)

    @staticmethod
    def read_marks(read, name, count):
        read.word(name)
        marks, last = [0] * count, -1
        for _ in range(read.number()):
            point, mark = read.number(count), read.number()
            require(point > last and mark > 0, "marks are not in order")
            marks[point], last = mark, point
        return marks


def compose(images, negative, move):
    return tuple(move[0][i] for i in images), negative ^ move[1]


def skip_coset(read, positions, labels):
    """Return the tokens of one coset-v1 certificate."""
    start = read.at

    def chain():
        read.word("program")
        for _ in range(read.number()):
            require(read.word() in "*/", "unknown step")
            read.numbers(2)
        read.word("strong")
        read.numbers(read.number())
        read.word("levels")
        for _ in range(read.number()):
            read.numbers(2)
            read.numbers(2 * read.number())

    row = 1 + positions + labels
    read.word("coset-v1")
    read.word("group")
    chain()
    read.word("fixers")
    for _ in range(read.number() * row):
        read.word()
    read.word("stabiliser")
    chain()
    read.word("result")
    for _ in range(1 + positions):
        read.word()
    read.word("transporter")
    for _ in range(row):
        read.word()
    read.word("search")
    for _ in range(read.number()):
        node = read.word()
        if node == "split":
            read.numbers(read.number())
            read.numbers(2 * read.number())
        elif node == "reuse":
            read.number()
        else:
            require(node in ("leaf", "prune"), "unknown node")
    return " ".join(read.tokens[start:read.at])


def class_action(network, kinds, frames, word, ends, separate):
    """The word action of a class, with rows of action-v1."""
    ports = len(word)
    if separate:
        names = iter(range(ports, 2 * ports))
        word = [mate if mate < ports else next(names) for mate in word]
    legs = max([mate - ports + 1 for mate in word if mate >= ports], default=0)
    hidden = ports + legs
    ranks = hidden + len(kinds)
    labels = ranks + max(ends, default=-1) + 1
    starts = [0]
    for kind in kinds:
        starts.append(starts[-1] + len(network.kinds[kind][0]))
    rows = []

    def add(port_map, factor_map, negative):
        images = list(range(labels))
        images[:ports] = port_map
        images[hidden:ranks] = [hidden + image for image in factor_map]
        back = [0] * ports
        for port, image in enumerate(port_map):
            back[image] = port
        if ends:
            back += [ports + port for port in back]
        rows.append(f"{'-' if negative else '+'} {' '.join(map(str, back + images))}")

    identity = list(range(len(kinds)))
    for factor, kind in enumerate(kinds):
        for images, negative in network.kinds[kind][2]:
            port_map = list(range(ports))
            for slot, image in enumerate(images):
                port_map[starts[factor] + slot] = starts[factor] + image
            add(port_map, identity, negative)
    for factor in range(len(kinds) - 1):
        if frames[factor] == frames[factor + 1]:
            port_map, arity = list(range(ports)), len(network.kinds[kinds[factor]][0])
            for slot in range(arity):
                a, b = starts[factor] + slot, starts[factor + 1] + slot
                port_map[a], port_map[b] = b, a
            swapped = identity[:]
            swapped[factor], swapped[factor + 1] = factor + 1, factor
            add(port_map, swapped, network.kinds[kinds[factor]][1] == "-")
    full = word + [ranks + rank for rank in ends]
    header = f"action-v1 {len(full)} {labels} {len(rows)}\n{' '.join(map(str, full))}\n"
    return header + "\n".join(rows) + "\n", len(full), labels


ANSWER = re.compile(r"verified ([+0-]) \[(.*)\] \(group \d+, stabiliser (\d+), \d+ unsigned states\)")


def verify(network, text, checker, folder):
    """Replay the evidence. Returns the three answer lines."""
    read = Reader(text)
    read.word("components-v1")
    move_count, class_count, component_count = read.numbers(3)

    moves = []
    for _ in range(move_count):
        read.word("move")
        kind = read.number(len(network.kinds))
        slots, _, generators = network.kinds[kind]
        images = tuple(range(len(slots)))
        for name in read.numbers(read.number(), 2 * len(generators)):
            step = generators[name % len(generators)][0]
            if name >= len(generators):
                step = tuple(step.index(slot) for slot in range(len(step)))
            images = tuple(step[slot] for slot in images)
        moves.append((kind, images))

    bare_kinds = [has_bare_sign(moves, len(slots)) for slots, _, moves in network.kinds]
    classes = []
    for number in range(class_count):
        read.word("class")
        size = read.number()
        require(size > 0, "empty class")
        kinds, frames = read.numbers(size, len(network.kinds)), read.numbers(size)
        arities = [len(network.kinds[kind][0]) for kind in kinds]
        starts = [0]
        for arity in arities:
            starts.append(starts[-1] + arity)
        ports = starts[-1]
        word = read.numbers(ports)
        marked = read.number(2) == 1
        ends = read.numbers(ports) if marked else []
        require(frames[0] == 0, "frames do not start at zero")
        for a in range(size - 1):
            require(kinds[a] <= kinds[a + 1], "kinds are not sorted")
            step = frames[a + 1] - frames[a]
            require(step == 1 or (step == 0 and kinds[a] == kinds[a + 1]), "invalid frames")
        for port, mate in enumerate(word):
            require(mate >= ports or (mate != port and word[mate] == port), "invalid class wire")
        open_ports = [port for port, mate in enumerate(word) if mate >= ports]
        legs = [word[port] - ports for port in open_ports]
        if network.boundary == "free":
            require(all(leg == 0 for leg in legs), "free legs are told apart")
        else:
            require(sorted(legs) == list(range(len(legs))), "pinned legs are not numbered")
        require(set(ends) == set(range(max(ends, default=-1) + 1)), "unused mark rank")
        owner = [factor for factor, arity in enumerate(arities) for _ in range(arity)]
        reached, queue = {0}, [0]
        for factor in queue:
            for port in range(starts[factor], starts[factor + 1]):
                if word[port] < ports and owner[word[port]] not in reached:
                    reached.add(owner[word[port]])
                    queue.append(owner[word[port]])
        require(len(reached) == size, "a class is not connected")

        answers = []
        for separate in [False] + [True] * (network.boundary == "free" and bool(legs)):
            action, positions, labels = class_action(network, kinds, frames, word, ends, separate)
            proof = skip_coset(read, positions, labels)
            paths = [folder / f"class-{number}-{int(separate)}.{end}" for end in ("action", "coset")]
            paths[0].write_text(action)
            paths[1].write_text(proof)
            done = subprocess.run([checker, *paths], capture_output=True, text=True)
            match = ANSWER.fullmatch(done.stdout.strip())
            require(done.returncode == 0 and match, f"rejected certificate: {done.stderr.strip()}")
            answers.append((match[1] == "0", match[2], int(match[3])))
        bare = any(bare_kinds[kind] for kind in kinds)
        odd, least, order = answers[0]
        odd_kernel, _, kernel = answers[-1]
        classes.append({
            "kinds": kinds, "frames": frames, "word": word, "ends": ends, "starts": starts,
            "marked": marked, "open": bool(legs), "bare": bare, "odd": odd, "odd_kernel": odd_kernel,
            "order": order // (1 + bare), "kernel": kernel // (1 + bare),
            "exchange": sum(network.kinds[kind][1] == "-" for kind in kinds) % 2 == 1,
            "key": (tuple(kinds), tuple(frames), len(set(legs)), len(set(ends)), least),
        })
    require(len({c["key"] for c in classes}) == class_count, "two classes are equivalent")

    used, groups = set(), {}
    for _ in range(component_count):
        read.word("component")
        number = read.number(class_count)
        entry = classes[number]
        factors = []
        for kind in entry["kinds"]:
            factor, move = read.number(len(network.factors)), read.number(move_count)
            require(factor not in used, "a factor occurs twice")
            require(network.factors[factor] == kind == moves[move][0], "wrong kind")
            used.add(factor)
            factors.append((factor, moves[move][1]))
        # names of the frames: identity of a distinct factor and mark
        names = [(network.identities[f], network.marks[f]) for f, _ in factors]
        frames = entry["frames"]
        for a in range(len(factors) - 1):
            same = names[a] == names[a + 1] and names[a][0] == 0
            if entry["kinds"][a] == entry["kinds"][a + 1]:
                require((frames[a] == frames[a + 1]) == same, "wrong frame")
                require(same or names[a] < names[a + 1], "frames are not ordered")
        port_of = [0] * len(entry["word"])
        for place, (factor, images) in enumerate(factors):
            for slot, image in enumerate(images):
                port_of[entry["starts"][place] + image] = network.starts[factor] + slot
        leg_names, mark_names = [], {}
        for port, mate in enumerate(entry["word"]):
            actual = network.word[port_of[port]]
            if mate < len(port_of):
                require(actual == port_of[mate], "wires disagree")
            else:
                require(actual >= network.ports, "a leg is missing")
                leg_names.append((mate, actual))
            mark = network.ends[port_of[port]]
            if entry["ends"]:
                require(mark_names.setdefault(entry["ends"][port], mark) == mark, "marks disagree")
            else:
                require(mark == 0, "a mark is missing")
        leg_names = [actual for _, actual in sorted(leg_names)]
        if network.boundary == "pinned":
            require(leg_names == sorted(leg_names), "legs are not ordered")
        else:
            leg_names = []
        mark_list = [mark_names[rank] for rank in sorted(mark_names)]
        require(all(a < b for a, b in zip(mark_list, mark_list[1:])), "marks are not ordered")
        # Two notations for no marks would split a class.
        require(entry["marked"] == any(mark_list), "marks are claimed without need")
        if not any(identity or mark for identity, mark in names):
            names = []
        key = (number, tuple(names), tuple(leg_names), tuple(mark_list))
        groups[key] = groups.get(key, 0) + 1
    read.end()
    require(len(used) == len(network.factors), "a factor is missing")
    require(len({key[0] for key in groups}) == class_count, "a class is not used")

    bare = any(classes[key[0]]["bare"] for key in groups)
    vanishing, alternating = bare, False
    symmetries = [str(1 + bare)]
    kernel = [str(1 + bare)]
    for (number, *_), copies in groups.items():
        entry = classes[number]
        exchange = entry["exchange"] and copies > 1
        vanishing |= entry["odd_kernel"] or (exchange and not entry["open"])
        alternating |= entry["odd"] or exchange
        symmetries += [f"{entry['order']}^{copies}", f"{copies}!"]
        kernel += [f"{entry['kernel']}^{copies}"] + [f"{copies}!"] * (not entry["open"])
    sign = "vanishing" if vanishing else "alternating" if alternating else "trivial"
    return [f"verified {sign} {component_count} components in {class_count} classes",
            "symmetries " + " * ".join(symmetries), "kernel " + " * ".join(kernel)]


def closure(generators, arity):
    found = [(tuple(range(arity)), False)]
    seen = set(found)
    for images, negative in found:
        for move in generators:
            new = compose(images, negative, move)
            if new not in seen:
                seen.add(new)
                found.append(new)
    return found


def has_bare_sign(generators, arity):
    return (tuple(range(arity)), True) in closure(generators, arity)


def parity(images):
    return sum(images[a] > images[b] for b in range(len(images)) for a in range(b)) % 2 == 1


def enumerate_moves(network, limit):
    """Count the symmetries by trying every declared move of the flat network."""
    groups = [closure(moves, len(slots)) for slots, _, moves in network.kinds]
    blocks = defaultdict(list)
    for factor, kind in enumerate(network.factors):
        key = (kind, network.marks[factor], network.identities[factor])
        blocks[key].append(factor)
    size = prod(len(groups[kind]) for kind in network.factors)
    size *= prod(factorial(len(block)) for block in blocks.values())
    if size > limit:
        return None
    # A leg move is determined by the port move, and exists for a free boundary
    # if every open port goes to an open port. Slot moves preserve the types.
    symmetries, kernel, kernel_odd = set(), set(), False
    for places in product(*(permutations(block) for block in blocks.values())):
        target = list(range(len(network.factors)))
        sign = False
        for (key, block), images in zip(blocks.items(), places):
            for factor, image in zip(block, images):
                target[factor] = image
            if network.kinds[key[0]][1] == "-":
                sign ^= parity([block.index(image) for image in images])
        for local in product(*(groups[kind] for kind in network.factors)):
            ports = [0] * network.ports
            negative = sign
            for factor, (images, odd) in enumerate(local):
                negative ^= odd
                for slot, image in enumerate(images):
                    ports[network.starts[factor] + slot] = network.starts[target[factor]] + image
            fixed = True
            for port, mate in enumerate(network.word):
                image = network.word[ports[port]]
                if mate < network.ports:
                    good = image == ports[mate]
                else:
                    good = image == mate or (image >= network.ports and network.boundary == "free")
                    fixed &= image == mate
                if not good or network.ends[ports[port]] != network.ends[port]:
                    break
            else:
                element = (tuple(target), tuple(ports), negative)
                symmetries.add(element)
                if fixed:
                    kernel.add(element)
                    kernel_odd |= negative
    sign = "trivial"
    if kernel_odd:
        sign = "vanishing"
    elif any(element[2] for element in symmetries):
        sign = "alternating"
    return sign, len(symmetries), len(kernel)


def value(line):
    """Evaluate `D * u^m * m! * ...` after the first word."""
    total = 1
    for factor in line.split(" ", 1)[1].split(" * "):
        if factor.endswith("!"):
            total *= factorial(int(factor[:-1]))
        else:
            base, _, exponent = factor.partition("^")
            total *= int(base) ** int(exponent or 1)
    return total


def mutations(problem, evidence):
    """Damaged pairs. Each changes a claim, not only its notation."""
    lines = evidence.splitlines()
    parts = [index for index, line in enumerate(lines) if line.startswith("component ")]
    head = lines[0].split()
    yield "extra token", problem, evidence + " 0"
    if parts:
        fewer = " ".join([*head[:3], str(int(head[3]) - 1)])
        yield "missing component", problem, "\n".join([fewer, *lines[1:-1]])
        yield "repeated component", problem, "\n".join([*lines[:-1], lines[parts[0]], ""]) \
            if len(parts) > 1 else evidence + lines[parts[0]]
    for index in parts:
        fields = lines[index].split()
        if len(fields) > 6 and fields[2] != fields[4]:
            swapped = fields[:]
            swapped[2], swapped[4] = fields[4], fields[2]
            damaged = lines[:index] + [" ".join(swapped)] + lines[index + 1:]
            yield "factors swapped", problem, "\n".join(damaged)
            break
    for index, line in enumerate(lines):
        fields = line.split()
        # A class of one factor without slots reads `class 1 kind 0 0`.
        if len(fields) == 5 and fields[0] == "class":
            damaged = [*lines[:index], " ".join([*fields[:4], "1"]), *lines[index + 1:]]
            yield "marks without need", problem, "\n".join(damaged)
            break
    words = problem.splitlines()
    mates = words[-1].split()[1:]
    ports, wires = len(mates), []
    for port, mate in enumerate(map(int, mates)):
        if port < mate < ports:
            wires.append((port, mate))
    if len(wires) > 1:
        (a, b), (c, d) = wires[0], wires[-1]
        for x, y in ((a, d), (c, b)):
            mates[x], mates[y] = str(y), str(x)
        yield "rewired problem", "\n".join([*words[:-1], "word " + " ".join(mates)]), evidence


def check_split_classes(checker, folder):
    """Two equal factors must not be put into two classes with valid certificates."""

    def proof(word, labels):
        chain, places = "program 0 strong 0 levels 0", range(len(word))
        result = " ".join(map(str, word))
        identity = " ".join(map(str, [*places, *range(labels)]))
        return (f"coset-v1 group {chain} fixers 0 stabiliser {chain} result + {result} "
                f"transporter + {identity} search 1 leaf ")

    network = Network("network-v1 1 2 2 free types 1 0 kind 1 + 0 0 factors 0 0 "
                      "marks 0 ends 0 word 2 3")
    plain = "class 1 0 0 1 0 " + proof([1], 3) * 2
    # The same class with the marks of all ports listed, which are all zero.
    marked = "class 1 0 0 1 1 0 " + proof([1, 3], 4) * 2
    move = "move 0 0 "
    honest = f"components-v1 1 1 2 {move}{plain}component 0 0 0 component 0 1 0"
    assert verify(network, honest, checker, folder)[1] == "symmetries 1 * 1^2 * 2!"
    for components in ("component 0 0 0 component 1 1 0", "component 0 0 0 component 0 1 0"):
        try:
            verify(network, f"components-v1 1 2 2 {move}{plain}{marked}{components}", checker, folder)
        except Invalid:
            continue
        raise AssertionError("accepted a class written twice")


def check_case(problem, checker, folder):
    text, evidence = problem.read_text(), problem.with_suffix(".components").read_text()
    expected = problem.with_suffix(".answer").read_text().splitlines()
    network = Network(text)
    result = verify(network, evidence, checker, folder)
    if result != expected:
        raise AssertionError(f"{problem.name}: {result} != {expected}")
    listed = enumerate_moves(network, 60_000)
    if listed is not None:
        sign, order, kernel = listed
        found = (expected[0].split()[1], value(expected[1]), value(expected[2]))
        if found != (sign, order, kernel):
            raise AssertionError(f"{problem.name}: enumeration gives {listed}, not {found}")
    rejected = Counter()
    for name, damaged_problem, damaged in mutations(text, evidence):
        try:
            outcome = verify(Network(damaged_problem), damaged, checker, folder)
        except Invalid:
            rejected[name] += 1
            continue
        # A swap by a symmetry, or a wiring that happens to agree, is no damage.
        if name not in ("factors swapped", "rewired problem"):
            raise AssertionError(f"{problem.name}: accepted {name}")
        same = damaged_problem == text or Network(damaged_problem).word == network.word
        if outcome != expected or not (same or name == "factors swapped"):
            raise AssertionError(f"{problem.name}: accepted {name}")
    return listed is not None, rejected


def main():
    producer, checker = (Path(path).resolve() for path in sys.argv[1:3])
    workers = int(sys.argv[3]) if len(sys.argv) > 3 else 2
    with tempfile.TemporaryDirectory(prefix="canon-components-") as work:
        folder = Path(work)
        subprocess.run([producer, "--cases", folder], check=True)
        problems = sorted(folder.glob("*.network"))
        check_split_classes(checker, folder)

        def run(problem):
            place = folder / problem.stem
            place.mkdir()
            return check_case(problem, checker, place)

        with ThreadPoolExecutor(workers) as pool:
            outcomes = list(pool.map(run, problems))
        rejected = sum((outcome[1] for outcome in outcomes), Counter())
        enumerated = sum(outcome[0] for outcome in outcomes)
        # The command-line form has to reproduce the evidence.
        problem = problems[0]
        done = subprocess.run([producer, problem, "100000"], capture_output=True, text=True, check=True)
        network = Network(problem.read_text())
        assert verify(network, done.stdout, checker, folder) == done.stderr.splitlines()
    assert enumerated > len(problems) // 2, f"only {enumerated} cases were enumerated"
    print(f"{len(problems)} networks replayed, {enumerated} confirmed by enumeration")
    print("rejected " + ", ".join(f"{count} x {name}" for name, count in sorted(rejected.items())))


if __name__ == "__main__":
    main()
