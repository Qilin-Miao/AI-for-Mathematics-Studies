# Author: Qilin Miao
"""Reproduce OEIS A002742 terms and check the signed congruence on a finite range."""

from fractions import Fraction
from json import dumps
from math import factorial


def normalized(n: int) -> int:
    """Evaluate the integer sum of the falling-product contributions."""
    product = 1
    total = 0
    for j in range(1, n + 1):
        product *= n - j + 1
        if j % 2:
            total += 2 * product
        else:
            quotient, remainder = divmod(product, j // 2)
            if remainder:
                raise ArithmeticError("The even-index contribution must be integral")
            total += quotient
    return total


def egf_coefficient(n: int) -> Fraction:
    """Evaluate n! times the coefficient of G(t) exp(-t) by convolution."""
    coefficient = Fraction(0)
    for j in range(1, n + 1):
        g_j = Fraction(2) if j % 2 else Fraction(-2, j)
        coefficient += g_j * Fraction((-1) ** (n - j), factorial(n - j))
    return factorial(n) * coefficient


def main() -> None:
    max_start, max_shift = 60, 30
    values = [(-1) ** (n + 1) * normalized(n) for n in range(max_start + max_shift + 1)]
    mismatches = sum(value != egf_coefficient(n) for n, value in enumerate(values))
    failures = sum(
        (values[n + d] - (-1) ** d * values[n]) % d != 0
        for n in range(max_start + 1)
        for d in range(1, max_shift + 1)
    )
    print(dumps({
        "a_1_through_a_8": values[1:9],
        "coefficient_comparisons": len(values),
        "coefficient_mismatches": mismatches,
        "starts": [0, max_start],
        "shifts": [1, max_shift],
        "congruence_checks": (max_start + 1) * max_shift,
        "congruence_failures": failures,
    }, indent=2))
    if mismatches or failures:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
