# Author: Qilin Miao
"""Exact factorial divisibility by prime valuations. Python 3.10+, standard library only."""

import argparse
import json
from math import factorial, isqrt


def primes(limit):
    sieve = bytearray(b"\1") * (limit + 1)
    sieve[:2] = b"\0\0"
    for p in range(2, isqrt(limit) + 1):
        if sieve[p]:
            sieve[p*p::p] = bytes((limit-p*p)//p + 1)
    return [p for p in range(2, limit + 1) if sieve[p]]


def valuation(m, p):
    total = 0
    while m:
        m //= p
        total += m
    return total


def bound(n, c, r):
    return sum(n**(r-1-j)*c**j for j in range(r))


def evaluate(n, r, ps=None):
    if n < 2 or r < 2:
        raise ValueError("Both n and r must be at least 2.")
    if ps is None:
        ps = primes(n)
    target = n**r
    k, p = min((valuation(target, p)//valuation(n, p), p) for p in ps if p <= n)
    pp = sum(n % q == 0 for q in ps if q <= n) == 1
    base = bound(n, 1, r)
    floor = base if pp else bound(n, 2, r)
    if k < floor or (k == base) != pp:
        raise ArithmeticError((n, r, k, floor, pp))
    return dict(n=n, r=r, prime_power=pp, maximum=k, lower_bound=floor,
                excess=k-floor, limiting_prime=p, numerator_valuation=valuation(target, p),
                denominator_valuation=valuation(n, p))


def run():
    ps = primes(500)
    rows = [evaluate(n, r, ps) for r in range(2, 9) for n in range(2, 501)]
    direct = 0
    for r, limit in ((2, 30), (3, 12), (4, 6)):
        for n in range(2, limit+1):
            k = evaluate(n, r, ps)["maximum"]
            a, b = factorial(n**r), factorial(n)
            if a % b**k or not a % b**(k+1):
                raise ArithmeticError((n, r, k))
            direct += 1
    sharp = 0
    for r in range(2, 9):
        for p in [p for p in ps if p > 2**r][:3]:
            for e in [1, 2]:
                n = 2 * p**e
                # A valuation at p certifies the upper bound, even for large n.
                if valuation(n**r, p) != bound(n, 2, r)*valuation(n, p):
                    raise ArithmeticError((p, e, r))
                sharp += 1
    return {"domains": {"n": [2, 500], "r": [2, 8]}, "valuation_checks": len(rows),
            "prime_power_cases": sum(x["prime_power"] for x in rows),
            "non_prime_power_equality_cases": sum(not x["prime_power"] and not x["excess"] for x in rows),
            "direct_factorial_checks": direct, "sharp_family_valuation_checks": sharp,
            "discrepancies": 0, "examples": [evaluate(n, 3, ps) for n in [6, 8, 15, 22, 30]]}


if __name__ == "__main__":
    user = argparse.ArgumentParser(description=__doc__)
    user.add_argument("--case", nargs=2, type=int, metavar=("N", "R"))
    args = user.parse_args()
    if args.case and min(args.case) < 2:
        user.error("Both N and R must be at least 2.")
    print(json.dumps(evaluate(*args.case) if args.case else run(), indent=2))
