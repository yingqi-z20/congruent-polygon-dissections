"""Pointwise congestion proof, independent of the source of the weights."""
from geometry import (I, lo, hi, hull, raw, SCALE, require, vmax, vmin,
                      sqrt, sn, high_data, Profile)
from collections import defaultdict
from fractions import Fraction


def high_boxes(g):
    """[angle l, angle r], signed-distance tolerance, density, charge."""
    L,h,z=g.disk.L,g.disk.h,g.disk.z
    sl,sh,J,K=g.key
    bottom,top,cmax,phi,slope=high_data(*g.key)
    density=hi(1/((top-bottom)*(1-slope)))
    for depth,w in ((0,g.total),(1,2*g.v)):
        for l,r in ((bottom-phi,top),(bottom,top+phi)):
            a=lo(sn(l))
            b=hi(sn(r))
            for inner in (0,1):
                w0=hi(g.P+L*h*(depth*K+I('.5')+(inner+I('.5'))*J*z))
                require(a*L-vmax(g.A*a,g.C)-w0>0)
                yield a,b,w0,density,w


def high_steps(g,nsteps):
    """Mesh cells are used for the refinement terms only. Every point in a
    cell is charged its uniform bound, no estimate from point samples."""
    L=lo(g.disk.L)
    A,C=hi(g.A),hi(g.C)
    M=hi(g.disk.L)
    for a,b,w,density,weight in high_boxes(g):
        i0=max(0,(a*L-vmax(A*a,C)-w).lo*nsteps//SCALE)
        i1=min(nsteps,(b*M+vmax(A*b,C)+w).hi*nsteps//SCALE)
        for i in range(i0,i1+1):
            q=I(i)/nsteps
            y=I(i+1)/nsteps
            v=lo(vmin((q-w)/(M+A),(q-w-C)/M))
            u=hi(vmax((y+w)/(L-A),(y+w+C)/L))
            # Four slopes. The untruncated difference of the upper and
            # lower envelopes is nondecreasing until clipped to the box.
            vy=lo(vmin((y-w)/(M+A),(y-w-C)/M))
            diam=vmin(b-vmax(a,v),u-a,u-vy)
            if diam.hi<=0:
                continue
            factor=hi(vmin(1,density*diam/sqrt(1-vmin(b,u)**2)))
            if factor.hi:
                yield i,hi(weight*factor)


def certificate(d,rows,nsteps=160,profile=Profile):
    """Rows contain seven integer parameters and a positive integer weight."""
    require(rows and all(len(v)==8 and all(type(w) is int for w in v)
                         and v[-1]>0 for v in rows))
    total=sum(r[-1] for r in rows)
    events=defaultdict(int)
    steps=[0]*(nsteps+1)
    tail=0
    for row in rows:
        g=profile(d,tuple(row[:-1]))
        gain=I(row[-1])/total
        tail+=(gain*g.tail).hi
        for l,r,c in g.grid_strips():
            fee=(gain*c).hi
            events[l]+=fee
            # Grid endpoints are on the 10^-15 lattice. Add one whole unit,
            # so that the next half-open step cannot omit a closed endpoint.
            events[r+1]-=fee
        for i,c in high_steps(g,nsteps):
            steps[i]+=(gain*c).hi
    for i,x in enumerate(steps):
        events[(i*SCALE)//nsteps]+=x
        # When nsteps divides SCALE, two adjacent bins meet exactly. In
        # general both bins contain the shared outward-rounded interval.
        events[((i+1)*SCALE)//nsteps]-=x
    require(SCALE%nsteps==0)
    load=tail
    worst=Fraction(0)
    at=0
    for q,w in sorted(events.items()):
        if q>d.M.hi:
            break
        load+=w
        if Fraction(load,d.capacity(q).lo)>worst:
            worst=Fraction(load,d.capacity(q).lo)
            at=q
    return worst,at,len(events)
