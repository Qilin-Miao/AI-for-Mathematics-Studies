# Author: Qilin Miao
"""Compare with an independently downloaded OEIS b-file, supplied as a local path."""
from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path
import json
from examples import evaluate, primes

if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("file", type=Path, help="Local b096127.txt from https://oeis.org/A096127/b096127.txt")
    args = parser.parse_args()
    data = args.file.read_bytes()
    rows = [tuple(map(int, line.split())) for line in data.decode().splitlines()
            if line.strip() and not line.lstrip().startswith("#")]
    table = dict(rows)
    ps = primes(5000)
    mismatches = [n for n in range(2, 5001) if table.get(n) != evaluate(n, 2, ps)["maximum"]]
    print(json.dumps(dict(source="https://oeis.org/A096127/b096127.txt", sha256=sha256(data).hexdigest(),
                          n_min=2, n_max=5000, comparisons=4999, missing_or_different=mismatches), indent=2))
    if mismatches:
        raise SystemExit(1)
