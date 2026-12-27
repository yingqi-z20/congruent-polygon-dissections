#!/usr/bin/env python3
"""Exhaust the two exceptional hexagons for the fixed tile P from squares.py."""
from functools import lru_cache
from itertools import product
from squares import P, apply, board, require

def exhaust(side):
    region = {cell: i for i,cell in enumerate(sorted(board(side)))}
    masks = set()
    for pose in product(range(12),range(-side,side+1),range(-side,side+1)):
        piece = apply(P,pose)
        if all(c in region for c in piece):
            masks.add(sum(1<<region[c] for c in piece))
    by_cell = [[] for c in region]
    for m in sorted(masks):
        for i in range(len(region)):
            if m>>i & 1:
                by_cell[i].append(m)

    @lru_cache(None)
    def possible(rest):
        if rest==0:
            return True
        best = None
        todo = rest
        while todo:
            bit = todo & -todo
            todo -= bit
            j = bit.bit_length()-1
            choices = [m for m in by_cell[j] if rest&m==m]
            if not choices:
                return False
            if best is None or len(choices)<len(best):
                best = choices
        return any(possible(rest^piece) for piece in best)

    result = possible((1<<len(region))-1)
    print(f'H_{side} · {len(masks)} placements · '
          f'{possible.cache_info().misses} distinct remainders · possible = {result}')
    return result

if __name__=='__main__':
    for s in (1,2,3,4,5):
        require(exhaust(s) == (s not in (1,4)), 'unexpected exact-cover result')
