module
public import Hepta.PanelRead

@[expose] public section
namespace Hepta.Pack
open Complex Q42 Jet
open scoped ComplexConjugate


def reciprocal (j : ℕ) := Term.num ⟨[1],j⟩
@[simp] theorem rec_ev (z : ℂ) (x : Fin 6 → ℂ) (j : ℕ) :
    (reciprocal j).ev z x = ((j:ℂ)+1)⁻¹ := by
  simp [reciprocal,NumK.val,zval,NumK.den]

namespace Rates
variable (r : Rates)

def initial (j) := r.inv j (pair 1 1)
def step (j) := -r.inv (j+1) (applyP r.row j 1 0 (r.initial j))
def linear (j) := left r.row (j+1) (applyP r.row j 1 0 (r.initial j))
def launch (j) := left r.row (j+2) (applyP r.row (j+1) 1 0 (r.step j) +
  mult (reciprocal 1) (applyP r.row j 2 0 (r.initial j)))

def hop (j : ℕ) (a b : V) : V :=
  -r.inv (j+1) (applyP r.row j 1 0 a + applyP r.row (j+2) 0 1 b)

def skip (j : ℕ) (a b c : V) : Term :=
  left r.row (j+2) (
    (applyP r.row (j+1) 1 0 (r.hop j a b) +
    applyP r.row (j+3) 0 1 (r.hop (j+2) b c)) +
    (mult (reciprocal 1) (applyP r.row j 2 0 a) + applyP r.row (j+2) 1 1 b +
     mult (reciprocal 1) (applyP r.row (j+4) 0 2 c)))

def aa (j) := r.skip j 0 (right r.row (j+2)) 0
def ab (j) := r.skip j 0 0 (right r.row (j+4))
def ba (j) := r.skip (j+2) (right r.row (j+2)) 0 0
def bb (j) := r.skip (j+2) 0 (right r.row (j+4)) 0

def square (i) :=
  let j := startAt r.row.side i
  [r.aa j,r.ab j,r.ba j,r.bb j]

def minor (i) :=
  let j := startAt r.row.side i
  r.aa j * r.bb j - r.ab j * r.ba j

def raw := r.skip 35 (pair 1 0) 0 0
def mixed := r.ba 33 * r.skip 33 0 (pair 1 0) 0 - r.aa 33 * r.raw
def common : List Term :=
  if r.row.side then [r.linear 0,r.launch 21] else [r.linear 7,r.linear 21,r.launch 0]

end Rates

namespace Readable
variable {r : Rates} {L : Layout 7} {z : ℂ} {h : Pose L z r.row} (a : Readable r h)
include a

theorem initial (j) : readV z (shifts L) (r.initial j) = h.diag.initial j := by
  rw [Rates.initial,a.inv,read_pair]; rfl

theorem linear (j) : (r.linear j).ev z (shifts L) = h.diag.linear j := by
  rw [Rates.linear,Read.left_eq h,Read.act h,a.initial]; rfl

theorem launch (j) : (r.launch j).ev z (shifts L) = h.diag.launch j := by
  simp only [Rates.launch,Rates.step,Read.left_eq h,read_add,Read.act h,
    read_neg,a.inv,a.initial,read_mult,rec_ev]
  rw [show ((1:ℕ):ℂ)+1=2 by norm_num]
  rfl

theorem hop (j) (u v) : readV z (shifts L) (r.hop j u v) =
    h.diag.hop j (readV z (shifts L) u) (readV z (shifts L) v) := by
  rw [Rates.hop,read_neg,a.inv,read_add,Read.act h,Read.act h]
  rfl

theorem skip (j) (u v w) : (r.skip j u v w).ev z (shifts L) =
    h.diag.skip j (readV z (shifts L) u) (readV z (shifts L) v) (readV z (shifts L) w) := by
  simp only [Rates.skip,Read.left_eq h,read_add,Read.act h,a.hop,read_mult,rec_ev]
  rw [show ((1:ℕ):ℂ)+1=2 by norm_num]
  rfl

theorem square (i) : Valid z (shifts L) (r.square i) ↔ (h.residual i).vanishes := by
  simp only [Rates.square,Rates.aa,Rates.ab,Rates.ba,Rates.bb,Valid,
    List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq,a.skip,read_zero,Read.R h]
  rfl

theorem minor (i) : (r.minor i).ev z (shifts L) = (h.residual i).det := by
  simp only [Rates.minor,Rates.aa,Rates.ab,Rates.ba,Rates.bb,Term.ev_mul,Term.ev_sub,
    a.skip,read_zero,Read.R h]
  rfl

theorem ba : (r.ba 33).ev z (shifts L) = (h.diag.relay 33).ba := by
  simp only [Rates.ba,a.skip,read_zero,Read.R h]; rfl

theorem raw (ho : r.row.side = true) (he : (r.ba 33).ev z (shifts L) = 0) :
    r.raw.ev z (shifts L)=0 := by
  rw [Rates.raw,a.skip,read_pair,read_zero,Term.ev_zero,Term.ev_one]
  exact h.raw_edge a.run a.extra ho (a.ba ▸ he)

theorem mixed (ho : r.row.side = true) : r.mixed.ev z (shifts L)=0 := by
  simp only [Rates.mixed,Rates.raw,Rates.aa,Term.ev_mul,Term.ev_sub,a.ba,a.skip,
    read_pair,Term.ev_zero,Term.ev_one,read_zero,Read.R h]
  exact h.mixed_det a.run a.extra ho

theorem common : Valid z (shifts L) r.common := by
  have h₂ := h.second_shot a.run a.extra
  simp only [Rates.common,Valid]
  cases he : r.row.side
  · simp only [Pose.launchAt,he,↓reduceIte,Bool.false_eq_true] at h₂
    have he' : r.row.active 7 = false ∧ r.row.active 21 = false := by
      have hh : r.row.hit 1 = false := he
      simp [Run.active,mainFreq,he,a.extra,Run.triple,hh]
    simp only [Bool.false_eq_true,↓reduceIte,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq,
      a.linear,a.launch,h₂,and_true]
    exact ⟨h.first_shot a.run (Or.inr ⟨by decide,by decide⟩) he'.1 (by rw [he]; decide),
      h.first_shot a.run (Or.inr ⟨by decide,by decide⟩) he'.2 (by rw [he]; decide)⟩
  · rw [Pose.launchAt,he] at h₂
    simp only [↓reduceIte,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq,
      a.linear,a.launch]
    exact ⟨h.first_shot a.run (Or.inl rfl) (by simp [Run.active,mainFreq]) (by rw [he]; decide),h₂⟩

end Readable
end Hepta.Pack

