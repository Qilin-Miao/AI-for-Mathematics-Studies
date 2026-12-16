"""Exact enumeration for the stabilization theorem. Author: Qilin Miao.

Python 3.10+. Only the Python standard library is required.
A nondecreasing list is the unique sorted representative of a multiset.
"""

import argparse
from fractions import Fraction
from functools import lru_cache
import json


@lru_cache(maxsize=80000)
def count(b: int, length: int, target: Fraction) -> int:
    """Count reciprocal sums by branching on the least denominator."""
    if length == 0:
        return int(target == 0)
    if target <= 0 or b * target > length:
        return 0
    if length == 1:
        return int(target.numerator == 1 and target.denominator >= b)
    if b * target == length:
        return 1
    # The first reciprocal is strictly below the target, and at least
    # target/length. These bounds leave a finite interval of denominators.
    p, q = target.numerator, target.denominator
    lo, hi = max(b, q // p + 1), length * q // p
    if length == 2:
        # For the first denominator d the second must be q*d/(p*d-q).
        return sum(q*d % (p*d-q) == 0 for d in range(lo, hi+1))
    return sum(count(d, length-1, target-Fraction(1, d)) for d in range(lo, hi+1))


def C(b: int, length: int, k: int) -> int:
    if b < 1 or length < 0 or k < 0:
        raise ValueError("Require b >= 1, length >= 0 and k >= 0.")
    return count(b, length, Fraction(k))


def gap(n: int, r: int) -> int:
    if not 1 <= r < n:
        raise ValueError("Require 1 <= r < n.")
    return sum(C(2, 2*n-j, n-j) for j in range(r))


def plateau(r: int) -> int:
    return sum(C(2, 3*j, j) for j in range(r))


def check(ok, *details):
    if not ok:
        raise ArithmeticError(details)


def survey():
    steps = direct = jumps = 0
    for b in range(1, 6):
        for k in range(3):
            for length in range(max(0, b*k-1), (b+1)*k+2):
                x, y = C(b, length, k), C(b, length+b, k+1)
                check(y >= x and ((x == y) == (length <= (b+1)*k)), b, length, k, x, y)
                steps += 1
    # Verify the layer identity by a separate enumeration allowing ones.
    for n in range(2, 6):
        base = C(1, 2*n, n)
        for r in range(1, n):
            check(base-C(1, 2*n-r, n-r) == gap(n, r), n, r)
            direct += 1
    rows = []
    for r in range(1, 6):
        terminal = plateau(r)
        values = {}
        for n in range(r+1, 11):
            g, g1 = gap(n, r), gap(n+1, r)
            check(g >= r and (g1 > g) == (n < 2*(r-1)), n, r)
            check(g1-g >= max(0, r-1-n//2), n, r)
            check((g == terminal) == (n >= 2*(r-1)), n, r)
            values[str(n)] = g
            jumps += 1
        rows.append(dict(r=r, first_admissible_plateau=max(r+1, 2*(r-1)),
                         plateau=terminal, gaps_by_n=values))
    return dict(one_step_checks=steps, direct_gap_checks=direct,
                transition_checks=jumps, layers=[C(2, 3*j, j) for j in range(5)],
                results=rows, discrepancies=0)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    args = parser.add_mutually_exclusive_group()
    args.add_argument("--case", nargs=2, type=int, metavar=("N", "R"))
    args.add_argument("--count", nargs=3, type=int, metavar=("B", "L", "K"))
    opts = parser.parse_args()
    if opts.case:
        n, r = opts.case
        result = dict(n=n, r=r, gap=gap(n, r), next_gap=gap(n+1, r), plateau=plateau(r))
    elif opts.count:
        result = dict(count=C(*opts.count))
    else:
        result = survey()
    print(json.dumps(result, indent=2))
