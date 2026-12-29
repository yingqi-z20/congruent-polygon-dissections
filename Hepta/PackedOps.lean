module
public import Hepta.OffInput

@[expose] public section
namespace Hepta.Offset.Dual.Packed
open Q42 Petal Arc

/- The constants in the two inequalities. The tight variant uses 58 and 133.
   Changing them requires a new proof against the corresponding OffChord. -/
def yPenalty : ℕ := 58
def yCost : ℤ := 133

/-- Expose a constructor before applying the next function. -/
def nForce {α : Type} (n : ℕ) (f : ℕ → α) : α :=
  match n with
  | 0 => f 0
  | .succ k => f (.succ k)

def iForce {α : Type} (z : ℤ) (f : ℤ → α) : α :=
  match z with
  | .ofNat x => nForce x fun i => f (.ofNat i)
  | .negSucc x => nForce x fun i => f (.negSucc i)

def pr (x j : ℤ) (n : ℕ) : ℤ :=
  iForce j fun a => nForce (n%42) fun b => project x a b


/-- Pack the endpoints as consecutive powers with a spare digit for the product. -/
def B : ℤ := 5192296858534827628530496329220096
def D1 : ℤ := 573374653997517877902705223825521735199141247292070280934397209846730719022121202017504638277531421638656
def D2 : ℤ := 80263304161809898486953580976564463280492245526476651908848280381297792881730359224146523075524726123458602430056430323990164676669064390001339947061948865508349970567755807467524166227482951618519489314816
def D3 : ℤ := 11235582092889474423308157442431404585112356118389416079589380072358292237843810195794279832650471001320007117491962084853674360550901038905802964414967132773610493339054092829768888725077880882465817684505312860552384417646403930092119569408801702322709406917786643639996702871154982269052209770601514008576
def D4 : ℤ := 1572802244866018108182967249994981337399178505432223228293716677435703277129801955281491139254988030713172834803458459525011536776047399098682525970017006610187370020027540826048617586909475175880278263391147764612823746132583281588112028234096933800670620569966257212339315820309710495898777306979706509398705741430192541287726011814541176060679505247297118998085067003005943214893171428950699778511718055936
/-- The bias 2^111 in each of fifteen positions. -/
def shift : ℤ := 26875881640808955488517482360587376007610851354192043423268756810575319632839853975588829517740304981059985809915549187529522551207791267453892092128330721600743472082450625508699045150515920961964222049312783796548151408488592525025970576656219756882925294516697225199172769736028909775198360832289983901486124816952952888582421670465216954257646106374232089649726553373355761769776524761786139120892934926807743907039856379641012389862229637839062701215005562217725188603384598689866408256217338630635520
def base : ℕ := 5192296858534827628530496329220096

structure Coded where
  n : ℤ
  m : ℕ
  w : ℤ

def two (u : Segment) (j : ℤ) (n : ℕ) : ℤ := pr u.l j n + B*pr u.r j n

def addAtom (u : Segment) (j : ℤ) (n : ℕ) : Part → Coded
  | .c => ⟨D1*two u j n,98304,50*(j*j)⟩
  | .p => ⟨D2*two u j n+D3*(two u j (n+7)-two u j (n+35)),196608,yCost*(j*j)⟩
  | .e => ⟨D4*two u j n,262144,50*(j*j)⟩

/-- Evaluate both angular endpoints and accumulate a rounding and curvature budget. -/
def scan (u : Segment) : Cord → ℕ → ℤ → Coded
  | .seed i a,n,j =>
    ⟨A0 a*two u j (n+6*i)+A1 a*two u j (n+(6*i+6)),16384,50*(j*j)⟩
  | .roll s r,n,j => scan u r (s.phase n) (if s.rev then -j else j)
  | .tilt k r,n,j => scan u r n (j+k)
  | .move part neg r,n,j =>
    let q := scan u r n j
    let v := addAtom u j n part
    ⟨(if neg then q.n-v.n else q.n+v.n),q.m+v.m,q.w+v.w⟩

structure Cell where
  n : ℤ
  m : ℕ

/-- Signed polynomial value and an upper bound for the absolute values of its coefficients. -/
def pack (u : Segment) (z : Atom) : Cell :=
  let p := scan u z.r (6*z.k+3) 0
  let a := p.n - (1+B)*(4096*C 3)
  let f := -((-u.extra*256*p.w)/(50*Segment.factor))
  let m := p.m+16384
  ⟨(if z.minus then -a else a)-(1+B)*(m+f),m*10000000008+f.natAbs⟩

def boundA (u : Segment) (h : Sign) := pack u (if h.pos then h.z.flip else h.z)
def count (H : List Cell) : Ray → Cell
  | [] => ⟨0,0⟩
  | t::ts =>
    match H[t.i]? with
    | none => count H ts
    | some v =>
      let q := count H ts
      ⟨q.n+v.n*(t.a+(t.b <<< 112) : ℕ),q.m+v.m*(t.a+t.b)⟩

def half : ℕ := 2596148429267413814265248164610048

def gap (x y : ℕ) := (x - y) + (y - x)

def val (n : ℕ) : ℕ × ℕ :=
  let m := half
  let a := n % base
  let b := (n >>> 336) % base
  let c := (n >>> 672) % base
  let d := (n >>> 1008) % base
  let e := (n >>> 1344) % base
  (100*a,100*m+25*gap (2*b+m) (2*e+c)+29*gap (2*b+2*e+c) (5*m)+100*gap c m+yPenalty*gap d m)

def check (q : Cell) : Bool :=
  let n := (q.n + shift).toNat
  let l := val n
  let r := val (n >>> 224)
  let f := val (n >>> 112)
  let m := f.2-f.1
  2*q.m < base && l.2 < l.1 && r.2 < r.1 && m*m < 4*(l.1-l.2)*(r.1-r.2)

def quick (u : Arc.Segment) (g : List Sign) (z : Atom) : Shot → Bool
  | .keep i =>
    match g[i]? with
    | none => false
    | some h => h.pos && decide (h.z=z)
  | .ray w => check (count (pack u z :: g.map (boundA u)) w)

def hitsP (u : Arc.Segment) (g : List Sign) : List Atom → List Shot → Bool
  | [],_ => true
  | z::zs,w::ws => quick u g z w && hitsP u g zs ws
  | _::_,[] => false

def tree {s : ℕ} : Tree s → Arc.Segment → List Sign → Bool
  | .endRay w,u,g => check (count (g.map (boundA u)) w)
  | .endClause c ws,u,g => hitsP u g c.zs ws
  | .bisect l r,u,g => tree l u.left g && tree r u.right g
  | .fork z a b,u,g => tree a u (z.lo::g) && tree b u (z.hi::g)

end Hepta.Offset.Dual.Packed
