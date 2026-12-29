module
public import Hepta.EncodeSecond

@[expose] public section
namespace Hepta.Pack
open Complex Q42 Jet
open scoped ComplexConjugate


namespace Rates
variable (r : Rates)

def d1 (j : ℕ) (v : ℕ → V) :=
  applyP r.row j 1 0 (v j) +
  applyP r.row (j+2) 0 1 (v (j+2))

def d2 (j : ℕ) (v : ℕ → V) :=
  mult (reciprocal 1) (applyP r.row j 2 0 (v j)) +
  applyP r.row (j+2) 1 1 (v (j+2)) +
  mult (reciprocal 1) (applyP r.row (j+4) 0 2 (v (j+4)))

def d3 (j : ℕ) (v : ℕ → V) :=
  mult (reciprocal 5) (applyP r.row j 3 0 (v j)) +
  mult (reciprocal 1) (applyP r.row (j+2) 2 1 (v (j+2))) +
  mult (reciprocal 1) (applyP r.row (j+4) 1 2 (v (j+4))) +
  mult (reciprocal 5) (applyP r.row (j+6) 0 3 (v (j+6)))

def d4 (j : ℕ) (v : ℕ → V) :=
  mult (reciprocal 23) (applyP r.row j 4 0 (v j)) +
  mult (reciprocal 5) (applyP r.row (j+2) 3 1 (v (j+2))) +
  mult (reciprocal 3) (applyP r.row (j+4) 2 2 (v (j+4))) +
  mult (reciprocal 5) (applyP r.row (j+6) 1 3 (v (j+6))) +
  mult (reciprocal 23) (applyP r.row (j+8) 0 4 (v (j+8)))

def iso (k : ℕ) : V :=
  let j := pivot r.row.side
  if k%42 = j%42 then right r.row j else 0

def v1 (k : ℕ) := -r.inv k (r.d1 (k-1) r.iso)
def v2 (k : ℕ) := -r.solve k (r.d1 (k-1) r.v1 + r.d2 (k-2) r.iso)
def v3 (k : ℕ) := -r.inv k (r.d1 (k-1) r.v2 + r.d2 (k-2) r.v1 + r.d3 (k-3) r.iso)
def fourth (k : ℕ) := left r.row k (r.d1 (k-1) r.v3 + r.d2 (k-2) r.v2 +
  r.d3 (k-3) r.v1 + r.d4 (k-4) r.iso)

def center : List Term :=
  let j := pivot r.row.side
  ((List.finRange 7).filter (· != 0)).map r.minor ++
    [r.fourth j,r.fourth (j+2)] ++ (if r.row.side then [r.mixed] else [])

def system (i : Fin 7) : List Term :=
  r.common ++ r.square i ++ (if i=0 then r.center else [])

def every : List Term := (List.finRange 7).flatMap r.square
def narrow : List Term := r.common ++ r.every ++ [r.raw]

end Rates

namespace Readable
variable {r : Rates} {L : Layout 7} {z : ℂ} {h : Pose L z r.row} (a : Readable r h)
theorem d1 {u : Diagram.Signal} {v : ℕ → V} (hv : ∀ j, readV z (shifts L) (v j) = u j) (j : ℕ) :
    readV z (shifts L) (r.d1 j v) = h.diag.d1 j u := by
  simp only [Rates.d1,read_add,Read.act h,hv]
  rfl

theorem d2 {u : Diagram.Signal} {v : ℕ → V} (hv : ∀ j, readV z (shifts L) (v j) = u j) (j : ℕ) :
    readV z (shifts L) (r.d2 j v) = h.diag.d2 j u := by
  simp only [Rates.d2,read_add,read_mult,rec_ev,Read.act h,hv]
  simp only [show (((1:ℕ):ℂ)+1)=2 by norm_num]
  rfl

theorem d3 {u : Diagram.Signal} {v : ℕ → V} (hv : ∀ j, readV z (shifts L) (v j) = u j) (j : ℕ) :
    readV z (shifts L) (r.d3 j v) = h.diag.d3 j u := by
  simp only [Rates.d3,read_add,read_mult,rec_ev,Read.act h,hv]
  simp only [show (((5:ℕ):ℂ)+1)=6 by norm_num,
    show (((1:ℕ):ℂ)+1)=2 by norm_num]
  rfl

theorem d4 {u : Diagram.Signal} {v : ℕ → V} (hv : ∀ j, readV z (shifts L) (v j) = u j) (j : ℕ) :
    readV z (shifts L) (r.d4 j v) = h.diag.d4 j u := by
  simp only [Rates.d4,read_add,read_mult,rec_ev,Read.act h,hv]
  simp only [show (((23:ℕ):ℂ)+1)=24 by norm_num,
    show (((5:ℕ):ℂ)+1)=6 by norm_num,
    show (((3:ℕ):ℂ)+1)=4 by norm_num]
  rfl

theorem iso (k) : readV z (shifts L) (r.iso k) = h.isolated k := by
  simp only [Rates.iso,Pose.isolated,spike]
  split
  · exact Read.R h _
  · rfl

include a
theorem v1 (k) : readV z (shifts L) (r.v1 k) = h.diag.approx1 h.isolated k := by
  rw [Rates.v1,read_neg,a.inv,d1 (h:=h) (iso (h:=h))]; rfl
theorem v2 (k) : readV z (shifts L) (r.v2 k) = h.diag.approx2 h.isolated k := by
  rw [Rates.v2,read_neg,a.solve,read_add,d1 (h:=h) a.v1,d2 (h:=h) (iso (h:=h))]; rfl
theorem v3 (k) : readV z (shifts L) (r.v3 k) = h.diag.approx3 h.isolated k := by
  rw [Rates.v3,read_neg,a.inv,read_add,read_add,d1 (h:=h) a.v2,d2 (h:=h) a.v1,d3 (h:=h) (iso (h:=h))]; rfl
theorem fourth (k) : (r.fourth k).ev z (shifts L) = h.diag.fourth h.isolated k := by
  rw [Rates.fourth,Read.left_eq h,read_add,read_add,read_add,d1 (h:=h) a.v3,d2 (h:=h) a.v2,d3 (h:=h) a.v1,d4 (h:=h) (iso (h:=h))]; rfl

theorem system : ∃ i, Valid z (shifts L) (r.system i) := by
  rcases h.quartic a.run a.extra with ⟨i,hi,hv⟩|⟨hv,hm,h₁,h₂⟩
  · refine ⟨i,?_⟩
    simpa only [Rates.system,hi,↓reduceIte,List.append_nil,valid_append] using
      And.intro a.common ((a.square i).mpr hv)
  refine ⟨0,?_⟩
  simp only [Rates.system,↓reduceIte,Rates.center,valid_append]
  refine ⟨⟨a.common,(a.square _).mpr hv⟩,⟨?_,?_⟩,?_⟩
  · intro t ht
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ht
    rw [a.minor]
    exact hm j (bne_iff_ne.mp (List.mem_filter.mp hj).2)
  · simpa only [Valid,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq,a.fourth] using
      And.intro h₁ h₂
  · split
    · rename_i hh
      simpa [Valid] using a.mixed hh
    · simp [Valid]

end Readable
end Hepta.Pack

