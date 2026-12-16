"""Replay a bounded comparison with two external OEIS b-files. Author: Qilin Miao."""
from pathlib import Path
from hashlib import sha256
import argparse
import json
from examples import C, check


def read_table(path):
    return {int(row[0]): int(row[1]) for line in path.read_text().splitlines()
            if (row := line.split()) and not row[0].startswith("#")}


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("triangle", type=Path, help="b156869.txt")
    cli.add_argument("diagonal", type=Path, help="b156870.txt")
    args = cli.parse_args()
    t, a = read_table(args.triangle), read_table(args.diagonal)
    tested = 0
    for length in range(1, 7):
        for k in range(1, length+1):
            index = (length-1)*length//2+k
            check(C(1, length, k) == t[index], length, k)
            tested += 1
    for n in range(1, 6):
        check(C(1, 2*n, n) == a[n], n)
    print(json.dumps({"A156869_rows_1_to_6": tested, "A156870_indices_1_to_5": 5,
                      "discrepancies": 0, "b156869_sha256": sha256(args.triangle.read_bytes()).hexdigest(),
                      "b156870_sha256": sha256(args.diagonal.read_bytes()).hexdigest()}, indent=2))


if __name__ == "__main__":
    main()
