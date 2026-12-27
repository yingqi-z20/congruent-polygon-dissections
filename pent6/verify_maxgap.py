"""Seven-site obstruction for n odd >=17 and common-center exponents 0,m-1,m.
All calculations on Laurent polynomials at R=-exp(-pi*i/n).
Use integer arithmetic; assertions must be enabled.
"""
if not __debug__:
    raise RuntimeError('Enable assertions')
from functools import lru_cache
from math import comb

# z is represented by a tuple (exponent, coefficient) of terms.
def add(*args):
    d={}
    for z in args:
        for k,x in z:
            d[k]=d.get(k,0)+x
    return tuple((k,x) for k,x in sorted(d.items()) if x)

def mult(z,w):
    return add(tuple((j+k,x*y) for j,x in z for k,y in w))

def shift(z,s=0,t=1):
    return tuple((j+s,x*t) for j,x in z)

def conjugate(z):
    return tuple((-j,x) for j,x in z)

# Put u=2+R+R^(-1).  Values H(k) are (R^k-R^(-k))/(R-R^(-1)).
@lru_cache(None)
def H(k):
    if k<0:return shift(H(-k),0,-1)
    if k==0:return ()
    if k==1:return ((0,1),)
    t=H(k-1)
    return add(shift(t,1),shift(t,0,-2),shift(H(k-2),0,-1))

def bound(poly):
    # u=10 v/(289(1+v)), v>0. Multiply by (289(1+v))^d.
    if not poly:return 0
    d=poly[-1][0]
    p=[sum(x*10**k*289**(d-k)*comb(d-k,j-k) for k,x in poly if k<=j)
       for j in range(d+1)]
    if min(p)>=0 and max(p)>0:return 1
    if max(p)<=0 and min(p)<0:return -1
    return None

def face(z,s):
    return bound(add(*(shift(H(k+s),0,x) for k,x in z)))

def distance(z):
    # 2500 - z*conjugate(z) = 2500 - sum d_k(R^k+R^-k) - d_0.
    d=dict(mult(z,conjugate(z)))
    p=((0,2500-d.get(0,0)),)
    for k,x in d.items():
        if k>0:
            assert d[-k]==x
            p=add(p,shift(H(k+1),0,-x),shift(H(k-1),0,x))
    return bound(add(p))

# (j,z) denotes R^(j+5)[1 + (R-R^-1) z/(25 T)].
E=(0,3,1)
def trimer(site,role):
    j,z=site
    i,f=divmod(role,2)
    tri=[]
    for a in E:
        h=(a-E[i])*(-1)**f
        # (R^-h-1)/(1-R^-1)
        g=tuple((k,-25) for k in range(1-h,1)) if h>0 else tuple((k,25) for k in range(1,1-h))
        tri.append((j+h,add(z,shift(g,-j-f-5))))
    return tuple(tri)

def move(word):
    site=(0,((1,13),))
    for ch in word:
        i=int(ch)
        site=trimer(site,i//2)[(i//4+1+i%2)%3]
    return site

def label(t):
    return 'PN'[t%2]+str(t//2)

words=['','4','44','4445','452','4526','452667']
sites=[move(w) for w in words]
ids={v:i for i,v in enumerate(sites)}
rows=[]
for i,site in enumerate(sites):
    j,z=site
    print(i,'in',face(z,1),face(z,-1),distance(z))
    assert face(z,1) in (-1,0) and face(z,-1) in (-1,0) and distance(z)==1
    row={}
    for t in range(6):
        tri=trimer(site,t)
        if any(face(u,s)==1 for k,u in tri for s in (-1,1)):continue
        row[label(t)]=tuple(ids.setdefault(v,len(ids)) for v in tri)
    print(i,row)
    rows.append(row)

def search(i,taken):
    if i==len(sites):return True
    if i in taken:return search(i+1,taken)
    return any(not taken.intersection(T) and search(i+1,taken.union(T)) for T in rows[i].values())
assert not search(0,set())
print('Verified for every odd n >= 17.')
