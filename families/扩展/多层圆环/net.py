"""Each candidate controls all a >= n. See 多层短弦.md for the path bounds."""
from functools import lru_cache
from bounds import Ring, Thin
from intervals import I, require, sin, cos, asin, vmax, vmin, sqrt, hypot

tiny = I('1e-10')
U = I('.80')
end = 7


def put(events, lo, hi, cost):
    require(lo > 0, 'axis sign')
    require(lo < hi and cost > 0)
    events.append((lo,hi,cost))


def centered(events, mid, span, cost):
    put(events, mid-span, mid+span, cost)


def norm(L,z,x,y):
    return hypot(L*(1-cos(z))+x, L*sin(z)+y)


@lru_cache(maxsize=1024)
def main_grid(ring,b,f,t):
    u,h,M,L,T,R,D,eps,E = (ring.u,ring.h,ring.M,ring.L,ring.T,ring.R,ring.D,ring.e,ring.E)
    thin = isinstance(ring,Thin)
    th = I(t)/10000
    require(th > h and th < I('.415'))
    ei = sin(th+h/2)/u
    ka = asin((ei+I('.84')*h)/U)
    rho = 2*(ka+h)
    W = U*L*h*rho**2
    require(32*rho < 1 and W < I('.00001') and W < h/10)
    require(2*L*sin(th+h/2)+D < 1-eps,'indirect')
    B = I(b)/1000
    F = I(abs(f))/1000
    require(B >= I('.21') and B <= I('.78') and F > 0 and F < 1)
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
    require(am > 0 and cm > 0 and cp < I('.23') and pp < I('.13') and B > pp+h)
    require(ap+cp*cp/2+eps < D-tiny, 'entry radius')
    require(psi-h/2 > h and B+h/2 < I('.785') and dm > 0)
    s2 = sin(2*B-h)
    k = I(1) if f < 0 else I('.75')
    eta = W/(dm*s2)
    radius = 1/(2*cos(B+h/2))
    single = vmin(I(1),radius/s2)+(dp+2*L*h)/(4*L)
    delta = vmax(U,single)*L*h+W
    require(eta < I('.0002'))
    # Coupled rounding on the two triangles in a rhombus.
    require(1/(2*cos(B+h/2))+2*(1-cos(pp+h/2))+(dp+2*L*h)/(2*L) < U, 'first')
    zm = B+psi+h
    require(zm < I('.9'))
    require(L-(k+eta+I('.5'))*ap-delta > M, 'coarse inner')
    for i,j in [(k+I('.5')+eta,k+eta-I('.5')), (k+eta-I('.5'),k+I('.5')+eta)]:
        require(hypot(L+i*ap,j*cp)+delta < R-eps, 'coarse outer')
        require(norm(L,zm,i*ap,j*cp)+delta < 1-eps, 'coarse source')
    theta = asin(cm if thin else cm/(R+eps))
    lower = cm/(R+eps) if thin else theta
    count = 2*(lower/h-1)
    require(count > 4)
    X = D+eps+M*(1-cos(theta))+tiny
    ratio = X/am
    require(ratio < 2)
    require(hypot(vmax(X,L*(1-cos(zm))+D+eps+tiny),L*sin(zm)+cp) < 1-eps, 'entry source')
    entry = E/count
    v = (ring.osc*(1+2/count)+I(25)/count)*W/(2*am*cm)
    mult = 3 if X + D+eps+tiny < 3*am else 4
    price = mult*entry+v/(1-rho)
    events = []
    for sig in (-1,1):
        m = T*sin(B+sig*psi)-sig*d*cos(psi)/2
        wig = dp*(abs(cos(2*B+sig*psi))+I('1.5')*h)
        er = L*h+(err_d+d*h/2)/2+tiny
        if thin:
            m = (T+1)*sin(B)/2
            wig = dp*(vmax(abs(cos(2*B)),abs(cos(2*B+sig*psi)))+I('1.5')*h)
            er += (T-1)*sin(B)/2+T*sin(B)*(1-cos(psi))+d*(1-cos(B))/2
        # Last entry step, and the possible additional first step.
        centered(events,m,dp/2+wig/2+er,entry)
        big = dp*ratio/2+wig*(1+ratio)/2+er
        z0 = B+(0 if thin and sig>0 else sig*psi)-h-asin(cp/(1-eps))
        put(events,vmax(m-big,(1-eps)*sin(z0)),m+big,entry)
        # Wrap, separately localizing a coincidence of the two timings.
        centered(events,m,dp*(k-I('.5')+eta)+wig/2+er+delta,price)
        if f > 0:
            centered(events,m,wig/2+er+2*delta/s2,price*(I('.5')+2*eta))
        # First digit in eight equal ranges. Endpoint angular error <= h.
        for j in range(8):
            l,r = I(j)/16,I(j+1)/16
            mid = T*sin(B)
            width = vmin(I('.5')+r/2,k-l/2)+eta
            zlo = I(0) if thin else asin(l*sin(psi-h/2))
            zhi = asin(r*sin(pp))
            m2 = vmax(abs(cos(2*B+sig*zlo)),abs(cos(2*B+sig*zhi))) + h
            diff = r*(1-cos(B+h/2))+eta
            e0 = delta + (R+delta)*h + L*h/2 + tiny
            lo = (sin(B) if thin else mid)*cos(zhi)-dp*(width+m2/2+(diff if sig==1 else eta)/2)-e0
            hi = mid*cos(zlo)+dp*(width+m2/2+(diff if sig==-1 else eta)/2)+e0
            put(events,lo,hi,price/8)
    return ap,cp,count,v,mult,th,ei,ka,rho,events


def profile(ring,b,f,s,t):
    h,M,L,R,D,eps,E = ring.h,ring.M,ring.L,ring.R,ring.D,ring.e,ring.E
    ap,cp,count,v,mult,th,ei,ka,rho,base = main_grid(ring,b,f,t)
    events = list(base)
    S = I(s)/1000
    require(S > I('.25') and S < I('.785'))
    J = U/sin(2*S)+ei
    require(J < I('1.68'))
    net = J*L*h
    chord = net/(2*sin(th-h/2))
    E1 = asin(J*h/(4*sin(th-h/2)))
    p0 = (2+rho)/(1-rho)*net
    prefix = p0+chord
    z0 = S-th+E1+h+(end-2)*(ka+h)
    require(z0 > 0 and z0 < 1)
    dx = chord*sin(z0)
    require(vmax(hypot(L,cp),L+ap)+p0+dx+chord*(cp+p0+chord/2) < R-eps, 'micro outer')
    require(L-ap-p0-dx > M, 'micro inner')
    require(cp < 3*D)
    # Thirteen possible pivots for arbitrarily long words.
    for j in range(7):
        bottom = vmax(0,(2*j-1)*D/4)
        if bottom > cp:
            continue
        g = D*j/2
        loss = L-sqrt(L*L-g*g)
        pivot = hypot(ap*(1-bottom/cp)+loss,D/4) + L*h/2
        if j == 0:
            pivot = vmax(ap,hypot(ap*(1-D/4/cp),D/4))
        require(pivot+p0 < D-eps-tiny, 'pivot')
    price = mult*E/count
    for depth in range(end-1):
        dt = E1+h+depth*(ka+h)
        z = S+th+dt
        require(z < I('.98'))
        require(vmax(norm(L,z,ap,0),norm(L,z,0,cp))+prefix < 1-eps, 'micro source')
        for sig in (-1,1):
            left = S+sig*th-dt
            right = S+sig*th+dt
            require(left > 0)
            lo = (1 if isinstance(ring,Thin) else L)*sin(left)-vmax(ap*sin(left),cp*cos(left))-prefix
            hi = L*sin(right)+vmax(ap*sin(right),cp*cos(right))+prefix
            cost = (price if depth<=1 else 0)+v*rho**max(0,depth-2)/(1-rho)
            put(events,lo,hi,2*2**depth*cost)
    tail = 13*8*2**(end+1)*v*rho**(end-3)/(1-2*rho)
    return events,tail
