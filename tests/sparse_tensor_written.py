"""Compare signed tensor coverage with the four written rules, on random products.

Nothing here comes from the compiled action. A breadth-first search applies single
rules to written factor lists and records the sign of each path. A second enumeration
lists every signed map of the normal frame that fixes the word. The products mix
loops, parallel contractions, names, repeated components, grades, ordered factors,
several index types and slot moves that change just the sign.
"""

from collections import Counter, defaultdict, namedtuple
from concurrent.futures import ThreadPoolExecutor
from itertools import combinations, permutations, product
from pathlib import Path
import random
import subprocess
import sys
import tempfile

# types (metric, pairs), names (fixed, type), moves (bit, pull). Bit 1 is minus.
Kind = namedtuple("Kind", "ordered odd slots moves")
Context = namedtuple("Context", "types kinds names")
LIMIT = 3000


def pairs(ctx):
    return [(t, m) for t, (m, count) in enumerate(ctx.types) for _ in range(count)]


def text(ctx, term):
    out = [f"tensor-v1\ntypes {len(ctx.types)}"] + [f"{m} {n}" for m, n in ctx.types]
    out.append(f"kinds {len(ctx.kinds)}")
    for k in ctx.kinds:
        out.append(" ".join(map(str, ("ordered" if k.ordered else "commuting", "+-"[k.odd],
                                      len(k.slots), *k.slots, len(k.moves)))))
        out += [" ".join(map(str, ("+-"[bit], *pull))) for bit, pull in k.moves]
    out += [f"names {len(ctx.names)}"] + [f"{'fixed' if f else 'free'} {t}" for f, t in ctx.names]
    out += [f"factors {len(term)}"] + [" ".join(map(str, (k, *labels))) for k, labels in term]
    return "\n".join(out) + "\n"


def rules(ctx, term):
    """Apply R1 to R4 of docs/proofs/tensor-model.md once, in every possible place."""
    for i, (k, labels) in enumerate(term):
        for bit, pull in ctx.kinds[k].moves:
            yield term[:i] + ((k, tuple(labels[j] for j in pull)),) + term[i+1:], bit
    for i, (a, b) in enumerate(zip(term, term[1:])):
        x, y = ctx.kinds[a[0]], ctx.kinds[b[0]]
        if not (x.ordered and y.ordered):
            yield term[:i] + (b, a) + term[i+2:], x.odd & y.odd

    def rename(f):
        return tuple((k, tuple(f.get(x, x) for x in labels)) for k, labels in term)
    ends = pairs(ctx)
    for i, (t, metric) in enumerate(ends):
        u = len(ctx.names) + 2 * i
        if metric != "0":
            yield rename({u: u+1, u+1: u}), int(metric == "-")
        for j in range(i):
            if ends[j][0] == t:
                v = len(ctx.names) + 2 * j
                yield rename({u: v, v: u, u+1: v+1, v+1: u+1}), 0


def written_class(ctx, term):
    """Every product reached from this one with a sign, and whether a negative loop exists."""
    signs, todo, zero = {term: 0}, [term], False
    while todo:
        x = todo.pop()
        for y, bit in rules(ctx, x):
            bit ^= signs[x]
            if y not in signs:
                signs[y] = bit
                todo.append(y)
                if len(signs) > LIMIT:
                    return None
            zero |= signs[y] != bit
    return signs, zero


def generated(identity, step, generators):
    seen, todo = {identity}, [identity]
    while todo:
        x = todo.pop()
        for g in generators:
            y = step(x, g)
            if y not in seen:
                seen.add(y)
                todo.append(y)
    return seen


def odd(p):
    return sum(x > y for x, y in combinations(p, 2)) & 1


def local(kind):
    """All signed slot pulls that the declared moves generate."""
    out = defaultdict(set)
    for pull, bit in generated((tuple(range(len(kind.slots))), 0),
                               lambda x, g: (tuple(x[0][j] for j in g[1]), x[1] ^ g[0]), kind.moves):
        out[pull].add(bit)
    return out


def normal(ctx, term):
    return tuple(sorted(term, key=lambda f: 0 if ctx.kinds[f[0]].ordered else f[0] + 1))


def fixers(ctx, frame):
    """List factor permutations and slot pulls. The word then determines the labels."""
    word = [x for _, labels in frame for x in labels]
    names, ends, size = len(ctx.names), pairs(ctx), len(frame)
    start = [sum(len(labels) for _, labels in frame[:i]) for i in range(size)]
    pulls = {k: local(ctx.kinds[k]) for k, _ in frame}
    pure = any(len(bits) == 2 for p in pulls.values() for bits in p.values())
    out = set()
    for source in permutations(range(size)):
        if any(i != j and (frame[i][0] != frame[j][0] or ctx.kinds[frame[i][0]].ordered)
               for i, j in enumerate(source)):
            continue
        graded = odd([j for j in source if ctx.kinds[frame[j][0]].odd])
        for choice in product(*(pulls[k] for k, _ in frame)):
            positions = tuple(start[j] + a for j, p in zip(source, choice) for a in p)
            labels, sign = list(range(names + 2 * len(ends))), graded
            for (k, _), p in zip(frame, choice):
                sign ^= min(pulls[k][p])
            send = {}
            if any(send.setdefault(word[s], x) != x for s, x in zip(positions, word)):
                continue
            if any(x != y for x, y in send.items() if x < names):
                continue
            for x, y in send.items():
                labels[x] = y
            legal = True
            for i, (t, metric) in enumerate(ends):
                x, y = (labels[names + 2*i + e] - names for e in (0, 1))
                legal &= x >= 0 and x ^ 1 == y and ends[x // 2][0] == t and not (metric == "0" and x % 2)
                sign ^= int(metric == "-") & x
            if legal:
                labels += [names + 2 * len(ends) + source.index(i) for i in range(size)]
                out |= {(positions, tuple(labels), sign ^ e) for e in range(1 + pure)}
    return out


def then(a, b):
    return (tuple(a[0][i] for i in b[0]), tuple(b[1][i] for i in a[1]), a[2] ^ b[2])


def full_moves(rng, rank, alternating):
    """One of three presentations of the symmetric or alternating full slot group."""
    start = tuple(range(rank))

    def exchange(i, j):
        p = list(start)
        p[i], p[j] = j, i
        return tuple(p)
    pulls = rng.choice(([exchange(i, i+1) for i in range(rank-1)],
                        [exchange(0, i) for i in range(rank-1, 0, -1)],
                        [exchange(0, 1), start[1:] + (0,)] if rank > 1 else []))
    return [(alternating & odd(p), p) for p in pulls]


def random_context(rng):
    metrics = [rng.choice("++--0") for _ in range(rng.choice((1, 1, 2)))]
    kinds = []
    for _ in range(rng.choice((1, 2, 2, 3))):
        rank = rng.choice((0, 1, 1, 2, 2, 3))
        moves = full_moves(rng, rank, rng.randrange(2))
        if rng.random() < 0.1:
            moves.append((1, tuple(range(rank))))
        kinds.append(Kind(int(rng.random() < 0.2), rng.randrange(2),
                          (rng.randrange(len(metrics)),) * rank, moves))
    names = [(int(rng.random() < 0.6), rng.randrange(len(metrics))) for _ in range(rng.choice((0, 0, 1, 2)))]
    return metrics, kinds, names


def random_terms(rng, metrics, kinds, names, count):
    """Fill one frame several times with the same numbers of pairs."""
    frame = [rng.randrange(len(kinds)) for _ in range(rng.choice((1, 2, 2, 3, 3, 4)))]
    if sum(len(kinds[k].slots) for k in frame) > 7:
        return None
    pool, types, base = {}, [], len(names)
    for t, metric in enumerate(metrics):
        free = [j for j, (fixed, u) in enumerate(names) if not fixed and u == t]
        fixed = [j for j, (fixed, u) in enumerate(names) if fixed and u == t]
        left = sum(kinds[k].slots.count(t) for k in frame) - len(free)
        if left < 0 or (left % 2 and not fixed):
            return None
        used = left % 2 + 2 * rng.randrange(left // 2 + 1) if fixed else 0
        size = left - used
        types.append((metric, size // 2))
        pool[t] = free + [rng.choice(fixed) for _ in range(used)] + list(range(base, base + size))
        base += size
    terms = []
    for _ in range(count):
        deal = {t: rng.sample(v, len(v)) for t, v in pool.items()}
        terms.append(tuple((k, tuple(deal[t].pop() for t in kinds[k].slots))
                           for k in rng.sample(frame, len(frame))))
    return Context(types, kinds, names), terms


def solve(producer, checker, folder, ctx, term, signs, zero):
    """Replay one product. Its answer must agree with both enumerations."""
    source, proof = folder / "x.tensor", folder / "x.cover"
    source.write_text(text(ctx, term))
    raw = subprocess.check_output([producer, "--tensor", source, "10000"],
                                  text=True, stderr=subprocess.PIPE, timeout=20)
    proof.write_text(raw)
    result = subprocess.check_output([checker, "--tensor", source, proof], text=True, timeout=20)
    lines = raw.splitlines()
    sign, order = lines[1].split()[1], int(lines[2].split()[1])
    word = tuple(map(int, lines[3].split()[1:]))
    where = text(ctx, term) + raw
    assert f"sign {sign}, order {order}," in result, where
    frame, n = normal(ctx, term), len(word)

    def record(row):
        bit, *values = row.split()
        return tuple(map(int, values[:n])), tuple(map(int, values[n:])), int(bit == "-")
    listed = [record(row) for row in lines[6:lines.index("sparse-cover-v1")]]
    identity = tuple(range(n)), tuple(range(len(ctx.names) + 2 * len(pairs(ctx)) + len(frame))), 0
    group = fixers(ctx, frame)
    assert generated(identity, then, listed) == group and order == len(group), where
    assert (sign == "0") == zero == any(bit for *_, bit in group), where
    letters = iter(word)
    image = tuple((k, tuple(next(letters) for _ in labels)) for k, labels in frame)
    assert image in signs and (zero or signs[image] == int(sign == "-")), where
    return tuple(k for k, _ in frame), word


def batch(producer, checker, seed, wanted):
    rng, counts = random.Random(seed), Counter()
    with tempfile.TemporaryDirectory() as folder:
        while counts["products"] < wanted:
            made = random_terms(rng, *random_context(rng), 2)
            if made is None:
                continue
            ctx, terms = made
            classes = [written_class(ctx, term) for term in terms]
            if None in classes:
                continue
            answers = []
            for term, (signs, zero) in zip(terms, classes):
                answers.append(solve(producer, checker, Path(folder), ctx, term, signs, zero))
                # Any other way to write the product has the same representative.
                moved = rng.choice(sorted(signs))
                again = {x: bit ^ signs[moved] for x, bit in signs.items()}
                assert solve(producer, checker, Path(folder), ctx, moved, again, zero) == answers[-1]
                owner = {x: i for i, (_, labels) in enumerate(term) for x in labels}
                lines = [tuple(sorted((owner[x], owner[x+1])))
                         for x in range(len(ctx.names), len(ctx.names) + 2 * len(pairs(ctx)), 2)]
                counts.update({"products": 2, "zero": 2 * zero, "loops": any(a == b for a, b in lines),
                               "parallel": len(set(lines)) < len(lines),
                               "pure signs": any(len(b) == 2 for k, _ in term for b in local(ctx.kinds[k]).values())})
            same = terms[1] in classes[0][0]
            assert (answers[0] == answers[1]) == same, (text(ctx, terms[0]), text(ctx, terms[1]))
            counts["equivalent pairs" if same else "distinct pairs"] += 1
    return counts


def main():
    producer, checker = (Path(p).resolve() for p in sys.argv[1:])
    with ThreadPoolExecutor(4) as pool:
        total = sum(pool.map(lambda seed: batch(producer, checker, seed, 100), range(4)), Counter())
    # A family that disappears from the sample would leave its case untested.
    assert min(total[k] for k in ("zero", "loops", "parallel", "pure signs", "equivalent pairs",
                                  "distinct pairs")) >= 10, total
    print("signed coverage agrees with the written rules:", ", ".join(f"{n} {k}" for k, n in total.items()))


if __name__ == "__main__":
    main()
