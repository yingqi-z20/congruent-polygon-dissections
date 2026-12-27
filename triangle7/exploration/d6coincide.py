from d6inc import *
class Better(Engine):
 def __init__(self,p):
  super().__init__(p)
  self.fuse={}
 def effects(self,z):
  v,e=z
  return tuple(dot(t,self.current) for t in v),e
 def merge(self,y,z):
  key=tuple(sorted((y,z)))
  if key in self.fuse:return self.fuse[key]
  u,r=y;v,t=z
  assert r==t
  a,b=self.Y[y][0],self.Y[z][0]
  L=[]
  for i in range(2):
   w=sub(u[i],v[i])
   if any(w):L.extend((self.atom(w,True),self.atom(neg(w),True)))
  assert -1 not in L
  self.s.add_clause([-2*i for i in L]+[a,-b]);self.s.add_clause([-2*i for i in L]+[b,-a])
  M=set(abs(a) for a in L)
  self.fuse[key]=M
  return M
 def grow2(self,start,depth=3,cap=3000,do_merge=True):
  use=set()
  table={}
  handled=set()
  for i in range(depth):
   if not start or len(start)+len(handled)>cap:break
   H=set()
   for x in start:
    k,yy=self.target(x);use.update(k)
    for y in yy:
     if not all(self.value(a) for a in self.Y[y][1]):continue
     foot=self.effects(y)
     if foot in table:
      if do_merge and table[foot]!=y:use.update(self.merge(table[foot],y))
      continue
     table[foot]=y
     if i+1==depth:continue
     if y not in self.children:self.children[y]=[self.direct(y,j) for j in range(7)]
     H.update(self.children[y])
   handled.update(start)
   start=H-handled
   B=self.sat(use)
   if B is not None:return B
  return None
 def run(self,limit=400,cap=3000,verbose=False):
  for j in range(limit):
   if self.g.check()==z3.unsat:return 'done',j,self.phasecounts
   self.model()
   for stage in range(6):
    if stage==0:B=self.grow(self.start,3,cap)
    elif stage==1:B=self.grow(self.origins(True),2,cap)
    elif stage==2:B=self.grow2(self.start,6,cap)
    elif stage==3:B=self.grow2(self.corners2(),3,cap*2)
    elif stage==4:B=self.grow2(self.start,12,cap*5)
    else:B=self.grow(self.start,4,cap*5)
    if B is not None:break
   if verbose:print(j,stage,self.current,B,len(self.X),len(self.Y),len(self.used),flush=True)
   if B is None:return 'open',j,self.phasecounts,self.current
   self.phasecounts[stage]+=1
   self.g.add(z3.Or([self.ls(-a) for a in B]))
  return 'limit',limit,self.phasecounts,self.current
