"""Support and load bounds for one choice of angles, all a >= 3800."""
from functools import lru_cache
from intervals import I, pi, require, sin, cos, asin, vmax, vmin, sqrt, hypot
from initial import N, E, R, T, D, L, eps, M

# h bounds the actual angular mesh. W is the error radius after three digits.
h = 2*pi/N
U = I('1.1')
rho = 8*h
W = U*L*h*16*h*rho
tiny = I('0.0000000001')
one = I(1)


def put(events, lo, hi, cost):
    require(lo > 0, 'axis sign')
    require(lo < hi and cost > 0)
    events.append((lo,hi,cost))


def centered(events, mid, span, cost):
    put(events, mid-span, mid+span, cost)


def norm(z, x, y):
    return hypot(L*(1-cos(z))+x, L*sin(z)+y)


@lru_cache(maxsize=2048)
def main_grid(b,f):
    B = I(b)/1000
    F = I(f)/1000
    require(B >= '.31' and B <= '.76')
    A = F*D
    psi = asin(A/(2*T*sin(B)))
    d = 2*T*sin(psi)
    C = d*cos(B)
    err_d = L*h+tiny
    da = err_d*sin(B+h/2)+d*h/2
    dc = err_d*cos(B-h/2)+d*h/2
    ap,am = A+da,A-da
    cp,cm = C+dc,C-dc
    dp,dm = d+err_d,d-err_d
    pp = psi+h/2
    require(am > 0 and cm > 0 and cp < '.23' and pp < '.13' and B > pp+h)
    require(ap+cp*cp/2+eps < D-tiny, 'entry radius')
    s2 = sin(2*B-h)
    k = I(1) if f < 645 else I('.75')
    eta = W/(dm*s2)
    delta = U*L*h + W
    require(eta < '.00002')
    require(cos(B-h/2)+(dp+L*h)/(2*L) < U)
    require(pp < B-h)
    zm = B+psi+h
    require(zm < '.9')
    require(L-(k+eta+I('.5'))*ap-delta > M, 'coarse inner')
    for i,j in [(k+I('.5')+eta,k+eta-I('.5')), (k+eta-I('.5'),k+I('.5')+eta)]:
        require(hypot(L+i*ap,j*cp)+delta < R-eps, 'coarse outer')
        require(norm(zm,i*ap,j*cp)+delta < 1-eps, 'coarse source')
    theta = asin(cm/(R+eps))
    count = 2*(theta/h-1)
    require(count > 50)
    X = D+eps+M*(1-cos(theta))+tiny
    ratio = X/am
    require(ratio < 2)
    require(hypot(vmax(X,L*(1-cos(zm))+D+eps+tiny),L*sin(zm)+cp) < 1-eps, 'entry source')
    # The nominal timing error and the probability of seeing both timings.
    lam = dp/(L*cos(pp)) * ((I('.5') + L*h/(2*dm))/(2*s2) + eta/h)
    require(lam < '.25')
    extra = 2*((I('.5')+lam)*(I('.25')+eta)/cos(pp) + L*h/(4*dm))
    # Costs expressed after multiplication by a.
    entry = E/count
    v = (I(365)*(1+2/count)+I(25)/count)*W/(2*am*cm)
    # Each horizontal level contributes at most once. Width < 4*am;
    # require the stronger asymmetric width bound before charging only 3.
    mult = 3 if X + D+eps+tiny < 3*am else 4
    price = mult*entry+v*(1+rho)
    events=[]
    for sig in (-1,1):
        m = T*sin(B+sig*psi)-sig*d*cos(psi)/2
        wig = dp*(abs(cos(2*B+sig*psi))+I('1.5')*h)
        er = L*h+(err_d+d*h/2)/2+tiny
        # Last entry step, and the possible additional first step.
        centered(events,m,dp/2+wig/2+er,entry)
        big=dp*ratio/2+wig*(1+ratio)/2+er
        z0=B+sig*psi-h-asin(cp/(1-eps))
        put(events,vmax(m-big,(1-eps)*sin(z0)),m+big,entry)
        # Wrap, separately localizing a coincidence of the two timings.
        centered(events,m,dp*(k-I('.5')+eta)+wig/2+er+delta,price)
        if f >= 645:
            centered(events,m,wig/2+er+2*delta/s2,price*extra)
        # First digit, in eight equal ranges of |s_i|.
        for j in range(8):
            l,r=I(j)/16,I(j+1)/16
            mid = T*sin(B)
            width = vmin(I('.5')+r/2,k-l/2)+eta
            zlo = asin(l*sin(psi-h/2))
            zhi = asin(r*sin(pp))
            m2 = vmax(abs(cos(2*B+sig*zlo)),abs(cos(2*B+sig*zhi))) + h
            diff = r*(1-cos(B+h/2))+eta
            e0 = delta + (R+delta)*I('.75')*h + L*h/2 + tiny
            lo = mid*cos(zhi)-dp*(width+m2/2+(diff if sig==1 else eta)/2)-e0
            hi = mid*cos(zlo)+dp*(width+m2/2+(diff if sig==-1 else eta)/2)+e0
            put(events,lo,hi,price/8)
    return ap,cp,count,v,mult,events


def profile(b,f,s,k=7):
    ap,cp,count,v,mult,base=main_grid(b,f)
    events=list(base)
    S = I(s)/1000
    require(S > '.25' and S < '.78' and k in range(4,11))
    c = k*L*h
    kmin = k*(1-(k*h/2)**2/6)
    # The sum of a pair of short chords is at most m*c.
    m = U/(kmin*sin(2*S))+h/2
    require(m < '.5')
    prefix = (1+I('2.1')*m)*c
    require(1+(2+16*h)/(1-16*h)*m < 1+I('2.1')*m)
    require(vmax(hypot(L,cp),L+ap)+prefix < R-eps, 'micro outer')
    require(L-ap-prefix > M, 'micro inner')
    err = k*cos(S)+sqrt(1+cos(2*S)+h)*(U/sqrt(1-cos(2*S))+k*h/sqrt(I(2)))/2
    require(err < U*8*(1-(8*h)**2/6), 'radix')
    u3 = err/(16*(1-(8*h)**2/6))
    # For rounds 6 onward, a fixed set of nine pivots.
    require(cp < '.224')
    for j in range(5):
        bottom = vmax(0, (2*j-1)*I('.028'))
        if bottom > cp:
            continue
        g = I('.056')*j
        loss = L-sqrt(L*L-g*g)
        pivot = hypot(ap*(1-bottom/cp)+loss,I('.028')) + L*h/2
        if j == 0:
            # Convexity on each edge, including the vertex on the real axis.
            pivot = vmax(ap, hypot(ap*(1-I('.028')/cp),I('.028')))
        require(pivot + prefix < D-eps-tiny, 'pivot')
    for depth in range(4):
        rot = (0,8,12,16)[depth]
        ang = asin((u3 if depth==1 else U)/(2*kmin*sin(2*S)))
        # The angle difference was rounded to h, the mean to the parity lattice.
        # Both endpoints together need a further 3h/4.
        dt = (I('.75')+rot+I(k)/2)*h
        z = S+ang+dt
        require(z < '.9')
        require(vmax(norm(z,ap,0),norm(z,0,cp))+I('3.1')*m*c < 1-eps, 'micro source')
        for sig in (-1,1):
            left = S-dt+(0 if sig==1 else -ang)
            right = S+dt+(ang if sig==1 else 0)
            require(left > 0)
            lo = L*sin(left) - vmax(ap*sin(left),cp*cos(left)) - prefix
            hi = L*sin(right) + vmax(ap*sin(right),cp*cos(right)) + prefix
            cost = mult*E/count if depth < 2 else 0
            if depth < 3:
                cost += v
            cost += v*rho
            put(events,lo,hi,2*2**depth*cost)
    # Uniform overhead for rounds m>=6, with up to 9 choices of pivot.
    tail = 9*8*2**6*v*rho**2/(1-2*rho)
    return events,tail
