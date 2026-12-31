module

public import Existence.Nine.Ring

/-! # Packed certificate data for (9,24): accessors and record decoders

A chamber is stored as two numbers.

* `tabV c`: bits `[0,4)` the vertex count `m`; vertex `i` at bit `4 + 60 i`,
  six coordinates of 10 bits biased by 512 (points are stored times 18);
  the class of the edge ending at vertex `i` at bit `484 + 5 i`
  (`16 e + j`; `e = 1` means perpendicular to `U^j`, `e = 0` parallel).
* `tabW c`: weight of label `l` at bit `15 l` (15 bits); the certificate
  code of label `l` at bit `270 + 4 l` (0 positive weight, `1 + j` outside
  `2P` by the half-plane in direction `j`, 10 inside `-P`).

Record identifiers are `((c * 8 + k) * 32 + l) * 2 + t`: chamber `c`, edge `k`
(from vertex `k-1` to vertex `k`), label `l`, and `t = 0` for the start,
`t = 1` for the end of the edge. -/

@[expose] public section

namespace Existence.Nine.Table
open Existence Existence.Nine

@[inline] def fld (x off mask : Nat) : Nat := Nat.land (Nat.shiftRight x off) mask

@[inline] def bz (f : Nat) : SZ := ⟨f, 512⟩

/-- Vertex `i` of a vertex word. -/
def wV (x i : Nat) : Z6 :=
  let o := Nat.add 4 (Nat.mul 60 i)
  ⟨bz (fld x o 1023), bz (fld x (Nat.add o 10) 1023), bz (fld x (Nat.add o 20) 1023),
    bz (fld x (Nat.add o 30) 1023), bz (fld x (Nat.add o 40) 1023),
    bz (fld x (Nat.add o 50) 1023)⟩

@[inline] def wM (x : Nat) : Nat := fld x 0 15
@[inline] def wCls (x i : Nat) : Nat := fld x (Nat.add 484 (Nat.mul 5 i)) 31
@[inline] def wA (y l : Nat) : Nat := fld y (Nat.mul 15 l) 32767
@[inline] def wZ (y l : Nat) : Nat := fld y (Nat.add 270 (Nat.mul 4 l)) 15

/-- `18 v`, with `v = i cot(2π/9) = (1+U²)/(1-U²)`. -/
def Vz : Z6 := ⟨⟨0, 6⟩, ⟨12, 0⟩, ⟨12, 0⟩, ⟨0, 12⟩, ⟨24, 0⟩, ⟨0, 12⟩⟩
/-- `18 c`, with `c = cos(π/9)`. -/
def Cz : Z6 := ⟨.zero, .zero, .zero, .zero, ⟨0, 9⟩, ⟨0, 9⟩⟩

/-- Label vectors times 18: `U^l V` for `l < 9`, `-U^{l-9} V` otherwise. -/
def labelV (l : Nat) : Z6 :=
  bif Nat.blt l 9 then Z6.rot l Vz else Z6.neg (Z6.rot (Nat.sub l 9) Vz)

/-- Bias of a coordinate for sorting codes. -/
@[inline] def bias (s : SZ) : Nat := Nat.sub (Nat.add s.p 1024) s.n

/-- Sorting code of a key. -/
def keyCode (e : Bool) (x : Z6) : Nat :=
  Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul
    (Nat.add (Nat.mul (bias x.c0) 2048) (bias x.c1)) 2048) (bias x.c2)) 2048) (bias x.c3)) 2048)
    (bias x.c4)) 2048) (bias x.c5)) 2) (bif e then 1 else 0)

/-- Value equality of keys. -/
def keyEq (a b : Bool × Z6) : Bool := (a.1 == b.1) && Z6.beq a.2 b.2

/-- Normalization by `U^{-j}`. -/
@[inline] def unrot (j : Nat) (x : Z6) : Z6 := Z6.rot (Nat.mod (Nat.sub 9 j) 9) x

/-- File an endpoint under the canonical member of `{n, conj n}`. -/
def file (e : Bool) (n : Z6) (amt : SZ) : Option ((Bool × Z6) × Nat × SZ) :=
  let nb := Z6.bar n
  bif Z6.beq n nb then some ((e, n), keyCode e n, SZ.zero)
  else
    let c1 := keyCode e n
    let c2 := keyCode e nb
    bif Nat.ble c1 c2 then some ((e, n), c1, amt) else some ((e, nb), c2, SZ.neg amt)

/-- Start (`t = 0`) or end vertex index of edge `k` in a polygon with `m` vertices. -/
@[inline] def endIdx (m k t : Nat) : Nat :=
  bif Nat.beq t 0 then (bif Nat.beq k 0 then Nat.sub m 1 else Nat.sub k 1) else k

/-- Endpoint record of the target identity.  Chambers `c < nc` carry the
label translations and the weights; the polygon at `c = nc` is `Y₀`, untranslated
and with weight `-B`. -/
def tgtRec (nc bb : Nat) (tabV tabW : Nat → Nat) (r : Nat) : Option ((Bool × Z6) × Nat × SZ) :=
  let t := Nat.land r 1
  let l := fld r 1 31
  let k := fld r 6 7
  let c := Nat.shiftRight r 9
  let x := tabV c
  let m := wM x
  let y0 := Nat.beq c nc
  let a := bif y0 then bb else wA (tabW c) l
  bif Nat.ble c nc && Nat.blt k m && Nat.blt t 2 &&
      (bif y0 then Nat.beq l 0 else Nat.blt l 18 && Nat.blt 0 a) then
    let cl := wCls x k
    let p := Z6.add (wV x (endIdx m k t)) (bif y0 then Z6.zero else labelV l)
    let pos := Bool.xor (Nat.beq t 0) y0
    file (Nat.blt 15 cl) (unrot (Nat.land cl 15) p) (bif pos then ⟨a, 0⟩ else ⟨0, a⟩)
  else none

/-- Endpoint record of the source identity: untranslated chambers of weight 1,
and the fundamental triangle `W` (stored at `c = wc`) with weight `-1`. -/
def srcRec (nc wc : Nat) (tabV : Nat → Nat) (r : Nat) : Option ((Bool × Z6) × Nat × SZ) :=
  let t := Nat.land r 1
  let l := fld r 1 31
  let k := fld r 6 7
  let c := Nat.shiftRight r 9
  let x := tabV c
  let m := wM x
  bif (Nat.blt c nc || Nat.beq c wc) && Nat.blt k m && Nat.blt t 2 && Nat.beq l 0 then
    let cl := wCls x k
    let p := wV x (endIdx m k t)
    let pos := Bool.xor (Nat.beq t 0) (Nat.beq c wc)
    file (Nat.blt 15 cl) (unrot (Nat.land cl 15) p) (bif pos then ⟨1, 0⟩ else ⟨0, 1⟩)
  else none

end Existence.Nine.Table

namespace Existence.Nine.Table
open Existence Existence.Nine

/-- `0 < Im (conj a * b)`, i.e. `0 < det a b`, via `Re(-V w) = 18 cot(2π/9) Im w`. -/
@[inline] def detPos (a b : Z6) : Bool :=
  Z6.posTest (Z6.neg (Z6.mul Vz (Z6.mul (Z6.bar a) b)))

/-- All `k < n` satisfy `p k`. -/
def allBelow (p : Nat → Bool) : Nat → Bool
  | 0 => true
  | n + 1 => allBelow p n && p n

/-- Edge `k` is parallel to its class direction. -/
def edgeOK (x k : Nat) : Bool :=
  let m := wM x
  let cl := wCls x k
  let d := Z6.sub (wV x k) (wV x (endIdx m k 0))
  let dn := unrot (Nat.land cl 15) d
  bif Nat.blt 15 cl then Z6.beq (Z6.bar dn) (Z6.neg dn) else Z6.beq (Z6.bar dn) dn

/-- Fan triangle `(p 0, p k, p (k+1))` is positively oriented. -/
def fanOK (x k : Nat) : Bool :=
  let p0 := wV x 0
  detPos (Z6.sub (wV x k) p0) (Z6.sub (wV x (Nat.add k 1)) p0)

/-- Polygon shape: vertex count, classes, positive fan. -/
def shapeOK (x : Nat) : Bool :=
  let m := wM x
  Nat.ble 3 m && Nat.ble m 8 && allBelow (edgeOK x) m &&
    allBelow (fun k => bif Nat.beq k 0 then true else fanOK x k) (Nat.sub m 1)

/-- Sum of the weights of labels `l < n` with `l ≡ s (mod 3)`. -/
def classSum (y s : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => Nat.add (classSum y s n) (bif Nat.beq (Nat.mod n 3) s then wA y n else 0)

/-- Zero weight certificate for label `l`. -/
def zeroOK (x y l : Nat) : Bool :=
  let m := wM x
  let z := wZ y l
  let tr := labelV l
  bif Nat.beq z 10 then
    allBelow (fun i => allBelow (fun k =>
      Z6.nonposTest (Z6.sub (Z6.rot k (Z6.add (wV x i) tr)) Cz)) 9) m
  else
    Nat.ble 1 z && Nat.ble z 9 &&
      allBelow (fun i =>
        Z6.nonposTest (Z6.add (Z6.rot (Nat.sub z 1) (Z6.add (wV x i) tr)) (Z6.smul 2 Cz))) m

/-- Everything checked about one chamber. -/
def cellOK (bb : Nat) (x y : Nat) : Bool :=
  shapeOK x && Nat.beq (classSum y 0 18) bb && Nat.beq (classSum y 1 18) bb &&
    Nat.beq (classSum y 2 18) bb &&
    allBelow (fun l => bif Nat.beq (wA y l) 0 then zeroOK x y l else Nat.blt (wA y l) bb) 18

/-- Chambers `[lo, lo + n)` are all fine. -/
def cellsOK (bb : Nat) (tabV tabW : Nat → Nat) (lo : Nat) : Nat → Bool
  | 0 => true
  | n + 1 => cellsOK bb tabV tabW lo n && cellOK bb (tabV (Nat.add lo n)) (tabW (Nat.add lo n))

end Existence.Nine.Table
