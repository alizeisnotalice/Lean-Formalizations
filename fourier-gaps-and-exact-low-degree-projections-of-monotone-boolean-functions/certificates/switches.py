"""Exact finite examples for PTZ-648. Python 3.9+, standard library."""
from collections import Counter
from itertools import combinations, product
from math import comb


def signed_points(k):
    for mask in product((0, 1), repeat=k):
        # An opposite pair for every bit of the component label.
        markers = sum(1 << (3*k + 2*i + flag) for i, flag in enumerate(mask))
        for choices in product((0, 1), repeat=k):
            x = markers
            for i, plus in enumerate(choices):
                if plus:
                    x |= 1 << (k+i)
                    if mask[i]:
                        x |= 1 << i
                else:
                    x |= 1 << (2*k+i)
            yield x, (-1)**(sum(mask) + sum(choices))


def check(k):
    points = list(signed_points(k))
    assert len(points) == 4**k
    moments = Counter()
    for i, (x, sign) in enumerate(points):
        for y, _ in points[:i]:
            assert x & ~y and y & ~x
        active = [b for b in range(5*k) if x >> b & 1]
        for h in range(k+1):
            for m in combinations(active, h):
                moments[m] += sign
    assert {m: z for m, z in moments.items() if z} == {tuple(range(k)): 1}
    total = sum(comb(5*k, h) for h in range(k+1))
    print(f"k={k}  points={len(points)}  monomials={total}  unique unit change OK")


if __name__ == "__main__":
    for order in range(6):
        check(order)
