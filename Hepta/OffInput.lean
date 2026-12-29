module
public import Hepta.OffSplit

@[expose] public section
noncomputable section
namespace Hepta.Offset
open Complex
open scoped ComplexConjugate

open Q42 Petal Arc
variable {ρ : ℂ} {L : Layout 7}

namespace Dual

/-- Compact notation for weights. The low four bits count the terms.
Each term has an eight-bit index and two 32-bit natural coefficients.
A zero count used as a shot refers to a strict sign already available. -/
def terms : ℕ → ℕ → Ray
  | 0,_ => []
  | n+1,v => ⟨v % 256,(v >>> 8) % 4294967296,(v >>> 40) % 4294967296⟩ ::
    terms n (v >>> 72)

def unpack (v : ℕ) := terms (v%16) (v >>> 4)
def shot (v : ℕ) : Shot := if v%16=0 then .keep (v >>> 4) else .ray (unpack v)

variable {s : ℕ}
def stop (w : ℕ) : Tree s := .endRay (unpack w)
def close (a : Clause s) (ws : List ℕ) : Tree s := .endClause a (ws.map shot)

def edge (k : ℕ) : Edge :=
  ⟨if k<6 then .q else if k<12 then .x else .j,k%3,k/3%2==1⟩

def mark (k t : ℕ) : Note :=
  if t<8 then .polygon k t
  else
    let v := t-10
    let h := v/7%6
    let b := h%2==1
    let j := (if b then (h+3)%6 else h)/2
    .center k j b ((j+3-v/42)%3) (v%7)

def readProof : ℕ → ℕ → Proof × ℕ
  | 0,v => (.stop,v)
  | n+1,v =>
    let t := v%512
    if t=0 then (.stop,v >>> 9)
    else if t≤15 then
      let c := readProof n (v >>> 9)
      let r := readProof n c.2
      (.visit (edge (t-1)) c.1 r.1,r.2)
    else
      let c := readProof n (v >>> 9)
      (.see (mark ((t-16)%3) ((t-16)/3)) c.1,c.2)

def readPath : ℕ → ℕ → Path
  | 0,_ => []
  | n+1,v =>
    if v%16=0 then [] else (edge (v%16-1)) :: readPath n (v >>> 4)

def script (i a p v : ℕ) : Script := ⟨i,a,readPath 32 p,(readProof 96 v).1⟩

end Dual
end Hepta.Offset

