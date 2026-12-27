#!/usr/bin/env python3
"""Integer tests on three orbits of placed pieces under the hexagon group."""
from itertools import combinations_with_replacement
from math import gcd

def rows(weights, total):
    """All nonnegative integer solutions to weights . row = total."""
    if not weights:
        if total == 0:
            yield ()
        return
    for x in range(total // weights[0] + 1):
        for r in rows(weights[1:],total - weights[0]*x):
            yield (x,)+r

def admissible(weights, order=12):
    k=sum(weights)
    # Subtract (order/k,order/k) from the first two coordinates, then scale by k.
    points=[(k*x-order,k*y-order) for x,y,_ in rows(weights,order)]
    if not points:
        return False
    if (0,0) in points:
        return True
    for x,y in points:
        cross=[x*v-y*u for u,v in points]
        if min(cross)<0<max(cross):
            continue
        # A supporting line through the origin. Only points lying on it
        # could participate in a convex combination equal to the origin.
        along=[x*u+y*v for u,v in points if x*v==y*u]
        return min(along)<=0<=max(along)
    return True

def triples(k,order=12):
    return [w for w in combinations_with_replacement(range(1,order+1),3)
            if sum(w)==k and admissible(w,order)]

if __name__=='__main__':
    for k in range(11,37):
        if gcd(k,12)==1:
            print(k,triples(k))
