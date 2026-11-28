"""Two independent finite cross-checks of counterexamples and weight bounds."""
from itertools import combinations, product


def corrected_cosets():
    rows = (3, 5, 9)
    even_words = {0}
    for row in rows:
        even_words |= {word ^ row for word in even_words}
    zero_coset = set(product(even_words, repeat=3))
    corrected = {(a ^ 1, b, c) for a, b, c in zero_coset}
    dual = [z for z in range(1, 16) if all((z & row).bit_count() % 2 == 0 for row in rows)]
    assert min(z.bit_count() for z in dual) == 4
    assert len(even_words) == 8 and len(corrected) == 512
    assert corrected.isdisjoint(zero_coset)
    print("Four-qubit code: d_Z=4, w_X=2, logical X maps the vacuum to a disjoint coset.")


def quadratic_moments():
    coordinates = [sum(((x >> k) & 1) << x for x in range(16)) for k in range(4)]
    monomials = [65535, *coordinates, *(a & b for a, b in combinations(coordinates, 2))]
    counts = {}
    for word in range(65536):
        if all((word & monomial).bit_count() % 2 == 0 for monomial in monomials):
            weight = word.bit_count()
            counts[weight] = counts.get(weight, 0) + 1
    assert counts == {0: 1, 8: 30, 16: 1}
    print("Four-cube: all 65,536 supports tested against 11 moments. Weight counts:", counts)


if __name__ == "__main__":
    corrected_cosets()
    quadratic_moments()
