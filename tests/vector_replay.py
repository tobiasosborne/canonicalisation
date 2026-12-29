"""Cross-check compact vector claims with dense actions and their Lean replay."""

from argparse import ArgumentParser
from itertools import permutations, product
from math import factorial
from pathlib import Path
from tempfile import TemporaryDirectory

from roundtrip import rejected, require, run
from tensor_replay import success


def tensor(m, odd, labels):
    return (f'tensor-v1 types 1 {m} {len(labels)//2} kinds 1 commuting {odd} 1 0 0 '
            f'names 0 factors {len(labels)} ' + ' '.join(f'0 {j}' for j in labels))


def main():
    parser = ArgumentParser()
    for arg in ('producer', 'checker', 'tensor', 'dense'):
        parser.add_argument(arg, type=Path)
    args = parser.parse_args()
    with TemporaryDirectory() as folder:
        d = Path(folder)
        inp, compact, proof = [d / name for name in ('input.tensor','claim.vector','proof.coset')]
        count = 0
        # All six theories and all words on zero, one and two pairs.
        for n in range(3):
            for m, grade, labels in product('0+-','+-',permutations(range(2*n))):
                text = tensor(m, grade, labels)
                inp.write_text(text)
                claim = success(text, args.producer, inp)
                compact.write_bytes(claim)
                proof.write_bytes(success(text, args.tensor, inp, '10000'))
                dense = success(text, args.dense, inp, proof).decode().split()
                output = success(text, args.checker, inp, compact)
                require(dense[0] == 'verified' and int(dense[4]) == 2*n
                        and list(map(int,dense[5:])) == [0]*(2*n) + [2*n] + list(range(2*n)),
                        f'{text}: dense frame or image {dense}')
                group, stabiliser = map(int,dense[2:4])
                require(stabiliser == factorial(n) * (1 if m == '0' else 2**n)
                        and group == factorial(2*n)*stabiliser, f'{text}: wrong orders')
                flips = '' if m == '0' else f'2^{n} * '
                expect = (f'verified {dense[1]} range {2*n} (group {2*n}! * {flips}{n}!, '
                          f'stabiliser {flips}{n}!)\n')
                inv = sum(x > y for i,x in enumerate(labels) for y in labels[i+1:]) % 2
                require(claim.decode() == f'vector-v1 {n} {"+-"[inv]} {dense[1]}\n'
                        and output.decode() == expect, f'{text}: {claim!r} {output!r}')
                count += 1

        text = tensor('-', '-', [1,2,3,0])
        inp.write_text(text)
        claim = 'vector-v1 2 - -'
        invalid = [claim + ' extra', claim[:-2], 'vector-v1 3 - -', 'vector-v1 2 + -',
                   'vector-v1 2 - +', 'vector-v1 2 - 0', 'vector-v1 2 0 -', 'vector-v2 2 - -']
        for bad in invalid:
            compact.write_text(bad)
            rejected(bad, run(bad, args.checker, inp, compact), b'canon-vector-check:')
        compact.write_text(claim)
        wrong = [
            text + ' extra', text[:-2], text.replace('commuting','ordered'),
            text.replace('1 0 0 names','1 0 1 + 0 names'),
            text.replace('- 2 kinds','- 3 kinds'), text.replace('types 1','types 2 0 0'),
            text.replace('names 0','names 1 fixed 0'), text.replace('factors 4 0','factors 4 1'),
            tensor('-','-',[2,1,1,0]), tensor('-','-',[2,3,4,0]),
            text.replace('- 2 kinds','- 99999999999999999999999999999 kinds'),
        ]
        for bad in wrong:
            inp.write_text(bad)
            rejected(bad, run(bad, args.checker, inp, compact), b'canon-vector-check:')
            rejected(bad, run(bad, args.producer, inp), b'canon-vector:')
        # A legal context change preserves the permutation but changes its sign classification.
        inp.write_text(text.replace('types 1 -', 'types 1 +'))
        rejected(text, run(text, args.checker, inp, compact), b'canon-vector-check:')
        print(f'vector replay: {count} compact vs dense, {len(invalid)+len(wrong)+1} rejections')


if __name__ == '__main__':
    main()
