"""Generate the exploratory (28,22) profile 9 grid independently of scratch files."""
import grid
import tube
from proof.field28 import A, B, C, L, J
from math import cos, pi


def selected():
    d = grid.value(L)
    q = [A, B, C]
    return {9: (17, True, (8, 4, 2), q, J, [grid.value(t)/d for t in q],
                2*cos(pi/28)/d)}


if __name__ == '__main__':
    grid.read = tube.read = selected
    tube.generate(1.4, 1, 3, .001, 9, 3, 4)
