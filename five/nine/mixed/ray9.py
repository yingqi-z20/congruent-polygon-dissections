"""Strict verification of the two residual upper bounds on lambda."""

import gzip
import json
from fractions import Fraction
from pathlib import Path

from sector9 import Proof, check, cos2, sin2, linear, prod, strict_ok


def strong(t, phase, coeff):
    points = {1: 1, 0: -1} if phase == 110 else {6: 1}
    x, y = [
        linear((a * coeff.numerator, table[i]) for i, a in points.items())
        for table in (cos2, sin2)
    ]
    faces = {}
    for j, u, v, c in t.normals:
        b = 2 * coeff.denominator * c + prod(x, u)[0] + prod(y, v)[0]
        faces[j] = min(b, faces.get(j, b))
    strict_ok(faces)


if __name__ == "__main__":
    data = json.loads(
        gzip.decompress(Path(__file__).with_name("ray9.json.gz").read_bytes())
    )
    for phase, start, end in (
        (110, Fraction(123, 500), Fraction(2, 7)),
        (240, Fraction(101, 1000), Fraction(1)),
    ):
        z = start
        trees = nodes = 0
        for a, l, u, proof in data:
            if a != phase:
                continue
            y = Fraction(*u)
            check(z == Fraction(*l) and y > z)
            t = Proof(proof)
            strong(t, a, z)
            strong(t, a, y)
            z = y
            trees += 1
            nodes += t.n
        check(z == end)
        print(phase, start, end, "trees", trees, "nodes", nodes)
