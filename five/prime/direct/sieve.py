"""Integer verification for U(x) < 2 log x. No floating-point arithmetic."""
A = 1 << 22
D = 10**15
s = bytearray(A+1)
total = count = 0
for p in range(2,A+1):
    if s[p]:
        continue
    count += 1
    if p*p <= A:
        s[p*p::p] = b'\1' * ((A-p*p)//p+1)
    q, j = p, 1
    while q <= A:
        total += (D+j*q-1)//(j*q)
        q *= p
        j += 1
print("A", A, "primes", count, "upper for log product (prime powers <= A)", total, "/", D)
# The expressions below are all rational upper or lower bounds.
from fractions import Fraction as Q
def exp_upper(x, n=30):
    t = a = Q(1)
    for j in range(1,n+1):
        t *= x/j
        a += t
    assert 0 <= x < n+2
    return a+t*x/(n+1)/(1-x/(n+2))
L = Q(22*693,1000)
assert exp_upper(Q(693,1000)) < 2
bound = Q(total,D) + Q(1501,1000)/L + Q(4,2048)
n = exp_upper(bound)/L
print("log A lower",L,"constant <", (100000*n.numerator+n.denominator-1)//n.denominator, "/ 100000")
assert n < 2
