#!/usr/bin/env python3
"""Reproduce the packed tables in Poly.OctRankBasic and Poly.OctRankData.

Run with Python 3.10+ and the standard library. By default compare the
generated constants with the two source files. Pass --print to show them.
Lean checks the certificates without invoking this program.
"""
from __future__ import annotations

import argparse
import sys
from pathlib import Path

FORMAL = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(FORMAL.parent / "hexagon"))
import octagon as octa

D = sum(octa.BIT[i, i, j, j] for i in range(4) for j in range(4) if i != j)
SIZE = len(octa.M)


def backsolve(basis: dict[int, int], selected: int) -> int:
    """Assign the indicated free bits, then back-substitute pivot bits."""
    for bit in sorted(basis, reverse=True):
        if (selected & basis[bit]).bit_count() % 2:
            selected |= bit
    return selected


def constant(base) -> list[int]:
    """Equal mixed coefficients admit a fixed functional, even with every
    coefficient of degrees 3 and 4 left unrestricted.
    """
    basis = {}
    for _, col in octa.columns(base, True):
        octa.add_column(basis, col)
    for w in octa.words((1, 2, 3), 3, 4):
        for _, col in octa.columns([w], False):
            octa.add_column(basis, col)
    target = octa.normal_form(basis, D)
    if not target:
        raise ValueError("The constant certificate is inconsistent")
    return [backsolve(basis, target & -target)]


def affine(base, cubic, quartic) -> list[int]:
    """Find f = f₀ + Σ αᵢfᵢ by linear equations over F₂.

    First restrict all fᵢ to vanish on the common subspace: long shifts
    and arbitrary changes of quartic coefficients within the profile.
    The remaining columns take the form C = C₀ + Σ αᵢCᵢ.
    """
    common = {}
    for long_shift, col in octa.columns(base, True):
        if long_shift:
            octa.add_column(common, col)
    for v in quartic:
        for _, col in octa.columns(v, False):
            octa.add_column(common, col)

    target = octa.normal_form(common, D)
    short = [
        [octa.normal_form(common, c) for _, c in octa.columns(v, False)]
        for v in [base, *cubic]
    ]
    # One block for each functional, and an extra bit for the RHS.
    equations = {}
    rhs = 1 << (SIZE * len(short))
    for i in range(len(short)):
        octa.add_column(equations, (target << (SIZE * i)) | (rhs if i == 0 else 0))
    for c0, *changes in zip(*short, strict=True):
        octa.add_column(equations, c0)
        for i, ci in enumerate(changes, start=1):
            # f₀(Cᵢ) + fᵢ(C₀) = 0 and fᵢ(Cⱼ) = 0 for every j > 0.
            octa.add_column(equations, ci ^ (c0 << (SIZE * i)))
            for cj in changes:
                octa.add_column(equations, cj << (SIZE * i))

    if rhs in equations:
        raise ValueError("The affine certificate is inconsistent")
    sol = backsolve(equations, rhs)
    return [
        backsolve(common, (sol >> (SIZE * i)) % (1 << SIZE))
        for i in range(len(short))
    ]


def pack_profile(forms) -> int:
    return sum(
        1 << (33 * sum(c * 3**j for j, c in enumerate(w)) + k)
        for k, form in enumerate(forms)
        for w in form
    )


def pack_dual(forms) -> int:
    return sum(
        1 << (9 * sum((c + 1) * 4**j for j, c in enumerate(w)) + k)
        for k, form in enumerate(forms)
        for w in octa.M if octa.BIT[w] & form
    )


def tables() -> dict[str, str]:
    selected, cubic, quartic = octa.profiles()
    profile = ["def packed : Bool → Bool → ℕ"]
    dual = {}
    for state, base in selected:
        a, b = (1, 2) in state, (2, 3) in state
        value = pack_profile([base, *cubic, *quartic])
        profile.append(f"  | {str(a).lower()}, {str(b).lower()} => {value:#x}")
        forms = constant(base) if a == b else affine(base, cubic, quartic)
        dual[a, b] = pack_dual(forms)
    if dual[False, False] != dual[True, True]:
        raise ValueError("The two equal cases produced different functionals")
    values = {
        "dualEq": dual[False, False],
        "dualMix": dual[False, True],
        "change": dual[False, True] ^ dual[True, False],
    }
    return {
        "OctRankBasic": "\n".join(profile),
        "OctRankData": "\n".join(
            f"def {key} : ℕ :=\n  {value:#x}" for key, value in values.items()
        ),
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--print", action="store_true", help="show Lean declarations")
    group.add_argument("--check", action="store_true", help="compare both tables (default)")
    args = parser.parse_args()
    for module, text in tables().items():
        if args.print:
            print(text)
            continue
        path = FORMAL / "Poly" / f"{module}.lean"
        source = path.read_text(encoding="utf-8")
        # Visibility annotations may change independently of table contents.
        if text.replace("private def ", "def ") not in source.replace("private def ", "def "):
            raise SystemExit(f"{module}: generated table differs from source")
        print(f"{module}: reproduced")


if __name__ == "__main__":
    main()
