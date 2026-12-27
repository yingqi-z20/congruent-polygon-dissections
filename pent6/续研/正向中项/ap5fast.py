from ap5gen import *
def trial(s,L,U,d,cap,solver='cadical195'):
    t=monotonic()
    z=build(s,d,L,U)
    m,c=formula(s,z,L)
    h=Solver(name=solver,bootstrap_with=c)
    t0=monotonic()
    h.conf_budget(cap)
    val=h.solve_limited()
    print(s,L,U,d,m,val,h.accum_stats()['conflicts'],round(t0-t,2),round(monotonic()-t0,2),flush=True)
    h.delete()
    return val
if __name__=='__main__':
 for v in sys.argv[1:]:
    a=v.split(',')
    trial(1,float(a[0]),float(a[1]),int(a[2]),int(a[3]),*a[4:])
