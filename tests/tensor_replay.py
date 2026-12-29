"""Enumerate the written tensor relations directly. Compare every laid-out move."""

from argparse import ArgumentParser
from itertools import permutations, product
from pathlib import Path
from tempfile import TemporaryDirectory
from typing import NamedTuple

from coset_replay import check_claim, closure
from roundtrip import Action, Generator, Word, read_example, rejected, require, run


class Kind(NamedTuple):
    ordered: bool
    odd: bool
    slots: Word
    moves: tuple[tuple[bool, Word], ...]


class Product(NamedTuple):
    spaces: tuple[tuple[str, int], ...]
    kinds: tuple[Kind, ...]
    names: tuple[tuple[str, int], ...]
    factors: tuple[tuple[int, Word], ...]


def read(text: str) -> Product:
    tokens = iter(text.split())
    number = lambda: int(next(tokens))
    indices = lambda n: tuple(number() for _ in range(n))
    require(next(tokens) == 'tensor-v1' and next(tokens) == 'types', 'tensor header')
    spaces = tuple((next(tokens), number()) for _ in range(number()))
    require(next(tokens) == 'kinds', 'kinds')
    kinds = []
    for _ in range(number()):
        ordered, odd = next(tokens) == 'ordered', next(tokens) == '-'
        slots = indices(number())
        moves = tuple((next(tokens) == '-', indices(len(slots))) for _ in range(number()))
        kinds.append(Kind(ordered, odd, slots, moves))
    require(next(tokens) == 'names', 'names')
    names = tuple((next(tokens), number()) for _ in range(number()))
    require(next(tokens) == 'factors', 'factors')
    factors = []
    for _ in range(number()):
        k = number()
        factors.append((k, indices(len(kinds[k].slots))))
    require(next(tokens, None) is None, 'trailing tensor data')
    return Product(spaces, tuple(kinds), names, tuple(factors))


def oracle(p: Product, a: Action) -> tuple[bytes, Product]:
    """Moves remember occurrence identity even with no slots. No action table
    is used in the traversal. Slot permutations travel with written factors."""
    def kind(i):
        return p.kinds[p.factors[i][0]]

    def key(i):
        return -1 if kind(i).ordered else p.factors[i][0]

    origin = tuple((i, tuple(range(len(labels)))) for i, (_, labels) in enumerate(p.factors))
    n = len(p.names)
    relabel = []
    for metric, pairs in p.spaces:
        for i in range(n, n+2*pairs, 2):
            if metric != '0':
                relabel.append((metric == '-', {i:i+1, i+1:i}))
            # All transpositions, including nonadjacent pairs.
            for j in range(n, i, 2):
                relabel.append((False, {i:j, j:i, i+1:j+1, j+1:i+1}))
        n += 2*pairs
    start = origin, tuple(range(n)), False

    def moves(seq, labels, bit):
        for j, (i, slots) in enumerate(seq):
            for neg, pull in kind(i).moves:
                new = i, tuple(slots[t] for t in pull)
                yield seq[:j] + (new,) + seq[j+1:], labels, bit ^ neg
            if j:
                left = kind(seq[j-1][0])
                if not (left.ordered and kind(i).ordered):
                    yield (seq[:j-1] + (seq[j], seq[j-1]) + seq[j+1:], labels,
                           bit ^ (left.odd and kind(i).odd))
        for neg, mapping in relabel:
            yield seq, tuple(mapping.get(i, i) for i in labels), bit ^ neg

    seen, pending = {start}, [start]
    while pending:
        for v in moves(*pending.pop()):
            if v not in seen:
                pending.append(v)
                seen.add(v)
    order = sorted(range(len(origin)), key=key)
    parity = sum(kind(i).odd and kind(j).odd and key(i) > key(j)
                 for j in range(len(order)) for i in range(j)) % 2 == 1
    frame = tuple(p.factors[i][0] for i in order)
    word = tuple(x for i in order for x in p.factors[i][1])
    require(a.word == word and a.alphabet == n + len(order), 'layout or hidden alphabet')
    positions = [(i, s) for i in order for s in range(len(kind(i).slots))]
    laid_out, images = set(), set()
    for seq, labels, bit in seen:
        if tuple(p.factors[i][0] for i, _ in seq) != frame:
            continue
        occ = [i for i, _ in seq]
        pull = tuple(positions.index((i,s)) for i, slots in seq for s in slots)
        push = labels + tuple(n + occ.index(i) for i in order)
        laid_out.add(Generator(bit ^ parity, pull, push))
        images.add((tuple(labels[p.factors[i][1][s]] for i, slots in seq for s in slots), bit))
    require(laid_out == closure(a, a.generators), f'wrong generated group for {p}')
    least = min(w for w, _ in images)
    sign = '-' if (least, False) not in images else '0' if (least, True) in images else '+'
    size = len(laid_out)
    stabiliser = size // len({w for w, _ in images})
    fields = [sign, size, stabiliser, len(frame), *frame, len(least), *least]
    it = iter(least)
    factors = tuple((i, tuple(next(it) for _ in p.kinds[i].slots)) for i in frame)
    return (' '.join(map(str, fields)) + '\n').encode(), p._replace(factors=factors)


AVV = 'tensor-v1 types 1 + 2 kinds 2 commuting + 2 0 0 1 - 1 0 commuting + 1 0 0 names 0 factors 3 1 2 0 3 0 1 1'
GRADED = 'tensor-v1 types 0 kinds 2 commuting - 0 0 ordered - 0 0 names 0 factors 2 0 1'
BARE = 'tensor-v1 types 0 kinds 1 commuting + 0 1 - names 0 factors 1 0'


def cases():
    yield AVV
    yield GRADED
    yield BARE
    yield 'tensor-v1 types 0 kinds 0 names 0 factors 0'
    # Nonzero offsets for mixed dummy types, a nullary occurrence, and
    # a type-preserving pullback behind an ordered grade crossing.
    for sign in '+-':
        yield (f'tensor-v1 types 2 - 1 + 2 kinds 3 commuting - 0 0 ordered - 1 0 0 '
               f'commuting + 3 1 0 1 1 {sign} 2 1 0 names 2 fixed 0 free 0 '
               'factors 5 0 2 7 3 6 1 1 2 5 2 4 1 0')
    yield 'tensor-v1 types 2 - 1 + 1 kinds 1 commuting + 2 0 1 0 names 0 factors 2 0 1 3 0 0 2'
    yield 'tensor-v1 types 1 + 0 kinds 1 ordered - 3 0 0 0 1 + 2 0 1 names 3 free 0 free 0 free 0 factors 1 0 2 1 0'
    yield 'tensor-v1 types 1 + 0 kinds 1 commuting + 2 0 0 1 - 1 0 names 2 fixed 0 fixed 0 factors 1 0 0 0'
    yield 'tensor-v1 types 1 - 3 kinds 1 ordered + 6 0 0 0 0 0 0 0 names 0 factors 1 0 5 0 2 1 3 4'
    for mode, grade in product(('commuting','ordered'), '+-'):
        yield f'tensor-v1 types 0 kinds 1 {mode} {grade} 0 0 names 0 factors 3 0 0 0'
    for seq in permutations(range(4)):
        suffix = ' '.join(f'{i} {3-i}' for i in seq)
        yield ('tensor-v1 types 1 0 0 kinds 4 commuting - 1 0 0 ordered - 1 0 0 '
               'commuting + 1 0 0 ordered - 1 0 0 names 4 free 0 free 0 free 0 free 0 factors 4 ' + suffix)
    for metric, slot, grade, mode, labels in product('0+-','+-','+-',('commuting','ordered'),
                                                     ('0 3 1 2','2 3 0 1')):
        i,j,k,l = labels.split()
        yield (f'tensor-v1 types 1 {metric} 2 kinds 1 {mode} {grade} 2 0 0 1 {slot} 1 0 '
               f'names 0 factors 2 0 {i} {j} 0 {k} {l}')


def invalid():
    for old,new in [('tensor-v1','tensor-v2'), ('+ 2 kinds','bad 2 kinds'),
                    ('+ 2 kinds','+ 999999999999999999999999999 kinds'),
                    ('types 1','types 1_0'), ('types 1','types １'),
                    ('commuting','mixed'), ('commuting +','commuting 0'),
                    ('1 - 1 0','1 - 1 1'), ('1 - 1 0','1 + 2 0'),
                    ('2 0 0 1 -','2 0 1 1 -'), ('1 2 0 3','1 4 0 3'),
                    ('1 2 0 3','1 3 0 3'), ('1 2 0 3','2 2 0 3'),
                    ('names 0','names 1 fixed 1'), ('names 0','names 1 other 0')]:
        yield AVV.replace(old,new)
    yield AVV + ' tail'
    yield AVV[:-1]
    yield AVV.replace('types 1','types 2 0 0').replace('2 0 0 1 -','2 0 1 1 -')
    yield 'tensor-v1 types 1 0 0 kinds 0 names 1 free 0 factors 0'
    yield 'tensor-v1 types 1 0 0 kinds 1 ordered + 2 0 0 0 names 1 free 0 factors 1 0 0 0'
    yield 'tensor-v1 types 2 0 0 0 0 kinds 1 ordered + 1 0 0 names 1 fixed 1 factors 1 0 0'


def success(case, *args):
    result = run(case, *args)
    require(result.returncode == 0 and not result.stderr, f'{case}: {result}')
    return result.stdout


def main():
    parser = ArgumentParser()
    parser.add_argument('coset', type=Path)
    parser.add_argument('checker', type=Path)
    parser.add_argument('tensor', type=Path, nargs='?')
    args = parser.parse_args()
    with TemporaryDirectory() as folder:
        d = Path(folder)
        inp, action, proof, can = [d / name for name in ('input.tensor','input.action','proof.coset','out.tensor')]
        proofs = {}
        for count, text in enumerate(cases(), 1):
            inp.write_text(text)
            raw = success(text, args.checker, '--action', inp)
            action.write_bytes(raw)
            a = read_example(action)
            answer, normal = oracle(read(text), a)
            evidence = success(text, args.coset, action, '10000')
            proof.write_bytes(evidence)
            check_claim(text, a, evidence.decode())
            if text in (GRADED, BARE, AVV):
                proofs[text] = evidence
            require(success(text, args.checker, inp, proof) == b'verified ' + answer, text)
            decoded = success(text, args.checker, '--canonical', inp, proof)
            require(read(decoded.decode()) == normal, f'{text}: decoded Lean product')
            if args.tensor:
                require(success(text, args.tensor, '--action', inp) == raw, f'{text}: action')
                require(success(text, args.tensor, inp, '10000') == evidence, f'{text}: proof')
                require(success(text, args.tensor, '--answer', inp, '10000') == answer, f'{text}: answer')
                can.write_bytes(success(text, args.tensor, '--canonical', inp, '10000'))
                require(read(can.read_text()) == normal, f'{text}: canonical monomial')
                require(success(text, args.tensor, '--answer', can, '10000') == answer.replace(b'-',b'+'),
                        f'{text}: second pass')
        for bad, text in enumerate(invalid(), 1):
            inp.write_text(text)
            rejected(text, run(text, args.checker, '--action', inp), b'canon-tensor-check:')
            if args.tensor:
                rejected(text, run(text, args.tensor, '--action', inp), b'canon-tensor:')
        # A reordering with the same layout can reuse evidence. Recompute the parity independently.
        proof.write_bytes(proofs[GRADED])
        inp.write_text(GRADED[:-3] + '1 0')
        require(success('regraded', args.checker, inp, proof) == b'verified + 1 1 2 1 0 0\n', 'regrading')
        avv = proofs[AVV]
        mutations = [
            (AVV, avv.replace(b'result 0',b'result +')),
            (AVV, avv.replace(b'result 0 0',b'result 0 1')),
            (AVV, avv.replace(b'transporter +',b'transporter -')),
            (AVV, avv + b' tail'), (AVV, avv.split(b'search')[0]),
            (AVV.replace('+ 2 kinds','0 2 kinds'), avv),
            (AVV.replace('- 1 0','+ 1 0'), avv),
            (AVV.replace('1 2 0 3','1 3 0 2'), avv),
            (AVV.replace('commuting + 1','ordered + 1'), avv),
            (BARE.replace('1 -','1 +'), proofs[BARE]),
        ]
        for text, evidence in mutations:
            inp.write_text(text)
            proof.write_bytes(evidence)
            rejected(text, run(text, args.checker, inp, proof), b'canon-tensor-check:')
            rejected(text, run(text, args.checker, '--canonical', inp, proof), b'canon-tensor-check:')
        print(f'tensor replay: {count} full written-product oracles, {bad} malformed inputs, '
              f'{len(mutations)} proof/input mutations, 1 signed reuse')


if __name__ == '__main__':
    main()
