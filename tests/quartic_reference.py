"""Print the tiny glued-quartic reference data as JSON. Uses only Python's stdlib."""

from fractions import Fraction
from itertools import permutations, product
import json
from math import gcd, lcm


SLOTS = tuple(range(4))
LOCAL = tuple(permutations(SLOTS))
IDENTITY = (0, 1)
EXCHANGE = (1, 0)
FLAGS = tuple(range(8))
CYCLE = (0, 3, 1, 2)  # The pushforward that reads abcd as acdb.


def pairings(flags):
    if not flags:
        yield ()
        return
    first, *rest = flags
    for i, other in enumerate(rest):
        for tail in pairings(rest[:i] + rest[i + 1:]):
            yield ((first, other), *tail)


def mate_word(pairs):
    mates = [None] * len(FLAGS)
    for a, b in pairs:
        mates[a], mates[b] = b, a
    return tuple(mates)


def flag_move(vertices, locals_):
    return tuple(4 * v + i for v, local in zip(vertices, locals_, strict=True) for i in local)


def at(vertex, local):
    return flag_move(IDENTITY, (local, SLOTS) if vertex == 0 else (SLOTS, local))


def moved(mates, move):
    image = [None] * len(mates)
    for a, b in enumerate(mates):
        image[move[a]] = move[b]
    return tuple(image)


def odd(move):
    return sum(a > b for i, a in enumerate(move) for b in move[i + 1:]) % 2 == 1


def child(mates, vertex):
    offset = 4 * vertex
    free = tuple(i for i in SLOTS if mates[offset + i] // 4 != vertex)
    loops = tuple((i, mates[offset + i] - offset) for i in SLOTS
                  if i < mates[offset + i] - offset < 4)

    def relabel(move):
        return tuple(sorted(tuple(sorted((move[a], move[b]))) for a, b in loops))

    actions = [p for p in LOCAL if relabel(p) == loops]
    image = {tuple(p[i] for i in free) for p in actions}
    kernel = [p for p in actions if tuple(p[i] for i in free) == free]
    return free, loops, {
        "labelled_partial_matchings": len({relabel(p) for p in LOCAL}),
        "boundary_image_order": len(image),
        "boundary_kernel_order": len(kernel),
        "alternating_negative_kernel_count": sum(map(odd, kernel)),
    }


def fixed_child_gluings(free_left, loops_left, free_right, loops_right):
    internal = loops_left + tuple((a + 4, b + 4) for a, b in loops_right)
    return {mate_word((*internal, *zip(free_left, right)))
            for right in permutations(i + 4 for i in free_right)}


def gluing_input(mates, left, right):
    return {
        "left": [None if i in left else mates[i] for i in SLOTS],
        "right": [None if i in right else mates[i + 4] - 4 for i in SLOTS],
        "joining": [right.index(mates[i] - 4) for i in left],
    }


def remainder(row, pivots):
    """Reduce a sparse row using equations whose largest column has coefficient one."""
    row = {i: Fraction(c) for i, c in row.items() if c}
    for pivot in sorted(pivots, reverse=True):
        c = row.get(pivot, 0)
        if c:
            for i, d in pivots[pivot].items():
                value = row.get(i, 0) - c * d
                if value:
                    row[i] = value
                else:
                    row.pop(i, None)
    return row


def literal_curvature(words):
    """Use one column per raw mate word and impose the literal equations over Q."""
    words = sorted(words)
    columns = {word: i for i, word in enumerate(words)}
    pivots = {}

    def impose(word, terms):
        row = {columns[word]: 1}
        for move, coefficient in terms:
            i = columns[moved(word, move)]
            row[i] = row.get(i, 0) + coefficient
        row = remainder(row, pivots)
        if row:
            pivot = max(row)
            pivots[pivot] = {i: c / row[pivot] for i, c in row.items()}

    swap_first = (1, 0, 2, 3)
    swap_last = (0, 1, 3, 2)
    swap_pairs = (2, 3, 0, 1)
    twice = (0, 2, 3, 1)  # Reads abcd as adbc.
    exchange = flag_move(EXCHANGE, (SLOTS, SLOTS))
    signed = [(exchange, -1)]
    signed.extend((at(v, p), c) for v in IDENTITY
                  for p, c in ((swap_first, 1), (swap_last, 1), (swap_pairs, -1)))
    bianchi = [[(at(v, CYCLE), 1), (at(v, twice), 1)] for v in IDENTITY]
    for word in words:
        for relation in signed:
            impose(word, [relation])
    signed_dimension = len(words) - len(pivots)
    for word in words:
        for relation in bianchi:
            impose(word, relation)
    basis = [i for i in range(len(words)) if i not in pivots]
    assert len(basis) == 1
    coordinates = {word: remainder({i: 1}, pivots).get(basis[0], Fraction(0))
                   for word, i in columns.items()}
    return signed_dimension, [words[i] for i in basis], coordinates


def mask_word(mates, mask):
    orders = (SLOTS, CYCLE)
    return moved(mates, flag_move(IDENTITY, (orders[mask & 1], orders[mask >> 1])))


def ordinary_mask(representative, literal_coordinates):
    # Give the four binary words primitive integer coordinates on the line.
    # The first odd coordinate chooses the ordinary basis for these fixtures.
    coordinates = [literal_coordinates[mask_word(representative, m)] for m in range(4)]
    denominator = lcm(*(c.denominator for c in coordinates))
    integers = [int(c * denominator) for c in coordinates]
    divisor = gcd(*integers)
    return next(i for i, c in enumerate(integers) if c // divisor % 2)


def curvature(words, crosses):
    signed_dimension, basis, coordinates = literal_curvature(words)
    representative = min(words)
    mask = ordinary_mask(representative, coordinates)
    ordinary = coordinates[representative] / coordinates[mask_word(representative, mask)]
    result = {
        "dimension_before_bianchi": signed_dimension,
        "dimension": len(basis),
        "basis_mates": basis,
        "ordinary_basis_masks": [mask],
        "representative_ordinary_coordinates": [str(ordinary)],
    }
    if crosses == 4:
        crossed = mask_word(representative, 2)
        result["crossed_mates"] = crossed
        result["crossed_coordinates"] = [str(coordinates[crossed])]
    return result


def fixture(words, crosses, moves):
    representative = min(words)
    marked_orbit = set()
    cut_placements = set()
    marked_order = full_order = mixed_odd_count = 0
    alternating_count = 0
    odd_witness = None
    exchange_witness = None
    for vertices, local, move in moves:
        image = moved(representative, move)
        if vertices == IDENTITY:
            marked_orbit.add(image)
        if image != representative:
            continue
        full_order += 1
        cut_placements.add(vertices[0])
        alternating_count += odd(local[0]) != odd(local[1])
        if vertices == IDENTITY:
            marked_order += 1
            if odd(local[0]):
                mixed_odd_count += 1
                if odd_witness is None:
                    odd_witness = move
        elif exchange_witness is None:
            exchange_witness = move

    left, left_loops, left_data = child(representative, 0)
    right, right_loops, right_data = child(representative, 1)
    labelled_gluings = fixed_child_gluings(left, left_loops, right, right_loops)
    assert {representative} <= labelled_gluings <= words
    assert marked_orbit == words
    assert full_order == marked_order * len(cut_placements)
    assert len(words) * marked_order == len(LOCAL) ** 2
    assert len(words) == (left_data["labelled_partial_matchings"]
                          * right_data["labelled_partial_matchings"] * len(labelled_gluings))
    assert left_data == right_data
    return {
        "crossing_edges": crosses,
        "representative_mates": representative,
        "gluing": gluing_input(representative, left, right),
        "child_boundary": left_data,
        "labelled_gluings_per_fixed_children": len(labelled_gluings),
        "labelled_pairings": len(words),
        "scalar": {
            "marked_order": marked_order,
            "full_order": full_order,
            "cut_left_vertex_choices": sorted(cut_placements),
            "side_exchange_witness_pushforward": exchange_witness,
            "symmetry_weight": str(Fraction(1, full_order)),
        },
        "alternating_slots": {
            "negative_stabiliser_count": alternating_count,
            "representative_sign": 0 if alternating_count else 1,
        },
        "alternating_vertex_exchange": {
            "negative_stabiliser_count": full_order - marked_order,
            "representative_sign": 0 if exchange_witness is not None else 1,
        },
        "alternating_left_symmetric_right": {
            "order_before_and_after_forgetting_cut": marked_order,
            "cut_left_vertex_choices": [0],
            "negative_stabiliser_count": mixed_odd_count,
            "odd_witness_pushforward": odd_witness,
            "vanishes": odd_witness is not None,
        },
        "curvature": curvature(words, crosses),
    }


def topology_words():
    groups = {crosses: set() for crosses in (4, 2, 0)}
    for pairs in pairings(FLAGS):
        groups[sum(a // 4 != b // 4 for a, b in pairs)].add(mate_word(pairs))
    return groups


def quartic_moves():
    return [(vertices, local, flag_move(vertices, local))
            for vertices in (IDENTITY, EXCHANGE) for local in product(LOCAL, repeat=2)]


def reference():
    groups = topology_words()
    moves = quartic_moves()
    return {
        "labelled_pairings_total": sum(map(len, groups.values())),
        "fixtures": [fixture(words, crosses, moves) for crosses, words in groups.items()],
    }


if __name__ == "__main__":
    print(json.dumps(reference(), indent=2))
