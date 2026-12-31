module

public import Poly.HexGridSide

@[expose] public section

/-! Lattice rigidity for unit equilateral triangles. At a bad vertex
farthest from zero, endpoint cancellation forces three successive
clockwise turns of sixty degrees. Opposite unit steps cannot both
stay in the disk through that vertex. -/

noncomputable section
namespace Poly.HexRigid
open Hepta Set Complex HexPlane

def Lattice (z : ℂ) : Prop := ∃ a b : ℤ, z = E (a,b)

theorem lattice_root {z : ℂ} (h : z^6 = 1) : Lattice z := by
  obtain ⟨i,hi,he⟩ := (root_primitive (by decide : 0 < 6)).eq_pow_of_pow_eq_one h
  let j : Fin 6 := ⟨i,hi⟩
  have hj : E (corners j) = z := (corners_eq j).trans he
  rw [← hj]
  suffices ∀ k, Lattice (E (corners k)) from this j
  intro k
  fin_cases k
  · exact ⟨1,0,by simp [corners]⟩
  · exact ⟨0,1,by simp [corners]⟩
  · exact ⟨-1,1,by simp [corners]⟩
  · exact ⟨-1,0,by simp [corners]⟩
  · exact ⟨0,-1,by simp [corners]⟩
  · exact ⟨1,-1,by simp [corners]⟩

theorem Lattice.sub {x y : ℂ} (hx : Lattice x) (hy : Lattice y) : Lattice (x-y) := by
  obtain ⟨a,b,rfl⟩ := hx
  obtain ⟨c,d,rfl⟩ := hy
  exact ⟨a-c,b-d,by rw [← map_sub]; simp⟩

theorem Lattice.nat_mul {x : ℂ} (hx : Lattice x) (s : ℕ) : Lattice ((s:ℂ)*x) := by
  obtain ⟨a,b,rfl⟩ := hx
  refine ⟨s*a,s*b,?_⟩
  rw [← ofReal_natCast, ← real_smul, ← map_smul]
  simp

/-- A lattice vertex with an outgoing unit lattice direction. -/
def Aligned (e : Edge) : Prop := Lattice e.1 ∧ e.2^6 = 1

theorem align_step {e : Edge} (h : Aligned (stepEdge e)) : Aligned e := by
  have h₁ : (ω^2)^6 = 1 := by rw [← pow_mul, Nat.mul_comm, pow_mul, omega_six, one_pow]
  have h₂ := h.2
  rw [stepEdge, mul_pow, h₁, one_mul] at h₂
  have ha : Lattice (e.1+e.2) := h.1
  exact ⟨by simpa using ha.sub (lattice_root h₂), h₂⟩

theorem align_neg {p d : ℂ} (h : Aligned (p,-d)) : Aligned (p,d) := by
  have hh : (-d)^6 = 1 := h.2
  rw [neg_pow] at hh
  norm_num at hh
  exact ⟨h.1, hh⟩

theorem align_next {e : Edge} (h : Aligned e) : Aligned (stepEdge e) := by
  apply align_step
  apply align_step
  rwa [step_three]

theorem align_of_tip {s : ℕ} (hs : 0 < s) {p d : ℂ} (hd : ‖d‖ = 1)
    (ht : tip (H s) p d ≠ 0) : Aligned (p,d) := by
  obtain ⟨hu,w,hw,rfl⟩ := hex_incident (by exact_mod_cast hs) hd ht
  exact ⟨by rw [ofReal_natCast]; exact (lattice_root hw).nat_mul s, hu⟩

variable {ι : Type*} [Fintype ι] {F : ι → Edge} {s : ℕ} {p d : ℂ}

def edges (F : ι → Edge) : Set Edge := ⋃ i, around (F i)

theorem edges_finite (F : ι → Edge) : (edges F).Finite := by
  exact finite_iUnion fun _ => ((finite_singleton _).insert _).insert _

omit [Fintype ι] in
theorem step_mem {e : Edge} (hm : e ∈ edges F) : stepEdge e ∈ edges F := by
  obtain ⟨i,h⟩ := mem_iUnion.mp hm
  exact mem_iUnion.mpr ⟨i, step_around h⟩

omit [Fintype ι] in
theorem edge_norm (hu : ∀ i, ‖(F i).2‖ = 1) {e : Edge} (hm : e ∈ edges F) : ‖e.2‖ = 1 := by
  obtain ⟨i,h⟩ := mem_iUnion.mp hm
  exact (norm_around h).trans (hu i)

/-- Every misaligned edge must have another edge ending at its start,
with the same direction up to sign. A partial edge overlap is allowed
in the hypotheses and cannot provide the required endpoint witness. -/
private theorem cancel_bad (hs : 0 < s) (hu : ∀ i, ‖(F i).2‖ = 1)
    (h : Tiling (H s) (fun i => tri (F i)))
    (hm : (p,d) ∈ edges F) (hb : ¬ Aligned (p,d)) :
    ∃ e ∈ edges F, (e.2 = d ∨ e.2 = -d) ∧ p = e.1 + e.2 := by
  have hd : ‖d‖ = 1 := edge_norm hu hm
  have hd' := norm_ne_zero_iff.mp (hd.trans_ne one_ne_zero)
  obtain ⟨i,hi⟩ := mem_iUnion.mp hm
  have hneg : tip (tri (F i)) p d < 0 := by
    rw [← tri_around hi, edge_tip (e := (p,d)) hd]
    dsimp only
    rw [bit_false (show p ≠ p + d by simpa using hd'), bit_true rfl]
    decide
  have hall := sum_tip (fun i => tri (F i)) (fun i => region_cell (tri_cell (hu i)))
    h.apart h.cover p hd'
  have zero : tip (H s) p d = 0 := by_contra fun ht => hb (align_of_tip hs hd ht)
  rw [zero] at hall
  have pos : ∃ j, 0 < tip (tri (F j)) p d := by
    by_contra! hn
    exact (Finset.sum_neg' (s := Finset.univ) (fun i _ => hn i)
      ⟨i, Finset.mem_univ _, hneg⟩).ne hall
  obtain ⟨j,hj⟩ := pos
  obtain ⟨f,hf,hv,he⟩ := tip_resolve (hu j) hd hj.ne'
  refine ⟨f, mem_iUnion.mpr ⟨j,hf⟩, hv, ?_⟩
  rw [he] at hj
  by_contra hn
  rw [bit_false hn] at hj
  by_cases e : p = f.1 <;> simp [bit,e] at hj

private def Outer (F : ι → Edge) (p : ℂ) : Prop :=
  ∀ e ∈ edges F, ¬ Aligned e → ‖e.1‖^2 ≤ ‖p‖^2

omit [Fintype ι] in
private theorem outer_forward (hmax : Outer F p)
    (hm : (p,d) ∈ edges F) (hb : ¬ Aligned (p,d)) : ‖p+d‖^2 ≤ ‖p‖^2 :=
  by
    have h := hmax (stepEdge (p,d)) (step_mem hm) (mt (align_step (e := (p,d))) hb)
    dsimp only [stepEdge] at h
    exact h

private theorem advance_bad (hs : 0 < s) (hu : ∀ i, ‖(F i).2‖ = 1)
    (h : Tiling (H s) (fun i => tri (F i))) (hmax : Outer F p)
    (hm : (p,d) ∈ edges F) (hb : ¬ Aligned (p,d)) :
    (p,ω^2 * (-d)) ∈ edges F ∧ ¬ Aligned (p,ω^2 * (-d)) := by
  obtain ⟨⟨q,v⟩,he,hv,hp⟩ := cancel_bad hs hu h hm hb
  dsimp only at hv hp
  have hs' := step_mem he
  have hbad : ¬ Aligned (stepEdge (q,v)) := by
    intro hgood
    have hlat : Lattice p := by rw [hp]; exact hgood.1
    have hroot : v^6 = 1 := (align_step hgood).2
    rcases hv with e|e <;> subst v
    · exact hb ⟨hlat,hroot⟩
    · exact hb (align_neg ⟨hlat,hroot⟩)
  rcases hv with e|e <;> subst v
  · have hqb : ¬ Aligned (q,d) := mt align_next hbad
    have hq : ‖p-d‖^2 ≤ ‖p‖^2 := by
      rw [show p-d = q by rw [hp, add_sub_cancel_right]]
      exact hmax _ he hqb
    have hd : ‖d‖ = 1 := edge_norm hu hm
    have eq := parallelogram_law_with_norm ℝ p d
    rw [hd] at eq
    linarith [outer_forward hmax hm hb]
  · rw [hp]
    exact ⟨hs',hbad⟩

theorem triangles_align (hs : 0 < s) (F : ι → Edge) (hu : ∀ i, ‖(F i).2‖ = 1)
    (h : Tiling (H s) (fun i => tri (F i))) : ∀ i, Aligned (F i) := by
  intro i
  by_contra hi
  let B := {e ∈ edges F | ¬ Aligned e}
  have hB : B.Nonempty := ⟨F i, mem_iUnion.mpr ⟨i,mem_insert ..⟩,hi⟩
  have hf : B.Finite := (edges_finite F).subset fun _ he => he.1
  obtain ⟨⟨p,d⟩,⟨hm,hb⟩,hmax⟩ := exists_max_image B (fun e => ‖e.1‖^2) hf hB
  have top : Outer F p := fun e he hb => hmax e ⟨he,hb⟩
  obtain ⟨hm₁,hb₁⟩ := advance_bad hs hu h top hm hb
  obtain ⟨hm₂,hb₂⟩ := advance_bad hs hu h top hm₁ hb₁
  obtain ⟨hm₃,hb₃⟩ := advance_bad hs hu h top hm₂ hb₂
  have turn : ω^2 * (-(ω^2 * (-(ω^2 * (-d))))) = -d := by
    calc
      _ = -(ω^6*d) := by ring
      _ = _ := by rw [omega_six, one_mul]
  rw [turn] at hm₃ hb₃
  have ht := outer_forward top hm₃ hb₃
  rw [← sub_eq_add_neg] at ht
  have hd : ‖d‖ = 1 := edge_norm hu hm
  have eq := parallelogram_law_with_norm ℝ p d
  rw [hd] at eq
  linarith [outer_forward top hm hb]

end Poly.HexRigid
