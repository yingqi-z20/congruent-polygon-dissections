module

public import Poly.FiveCornersProjection

@[expose] public section

/-! Reducing an arbitrary five-set cover to the three closed groups. -/

noncomputable section
namespace Poly.FiveCorners
open Set Hepta Complex Filter
open scoped ComplexConjugate Topology
variable {n : ℕ} {d p c : ℤ} {t : ℝ} {u : ℂ} {B : Set ℂ} {e : Bool}

/-- The five copies in (1). No closure or disjointness condition is
built into this definition. -/
def combined (t : ℝ) (d : ℤ) (e : Bool) (u : ℂ) (B : Set ℂ) : Set ℂ :=
  let A := if e then Hepta.flip B else B
  let D := (u * ·) '' B
  B ∪ spin t d '' A ∪ spin t (-d) '' A ∪ D ∪ Hepta.flip D

def allowed (n : ℕ) (t : ℝ) (d : ℤ) (u : ℂ) : Prop :=
  ∀ z ∈ frame n 1, z ∈ central n t d ∨ conj u*z ∈ core n t d ∨ u*z ∈ core n t d

theorem unit_prod (hu : ‖u‖ = 1) : u*conj u = 1 := by
  rw [mul_conj, ← Complex.sq_norm, hu]
  simp

theorem permitted (hu : ‖u‖ = 1) (h : combined t d e u B = frame n 1) :
    allowed n t d u := by
  let A := if e then Hepta.flip B else B
  have hB : B ⊆ frame n 1 := fun _ hz => h.subset (.inl (.inl (.inl (.inl hz))))
  have hA : A ⊆ frame n 1 := by
    unfold A
    split
    · rintro _ ⟨z,hz,rfl⟩
      exact frame_conj (hB hz)
    · exact hB
  have hp {z : ℂ} (hz : z ∈ A) : z ∈ core n t d := by
    refine ⟨h.subset (.inl (.inl (.inl (.inr (mem_image_of_mem _ hz))))),
      h.subset (.inl (.inl (.inr (mem_image_of_mem _ hz))))⟩
  have hb {z : ℂ} (hz : z ∈ B) : z ∈ core n t d := by
    by_cases he : e
    · have hc : conj z ∈ A := by
        rw [show A = Hepta.flip B by simp [A,he]]
        exact mem_image_of_mem _ hz
      simpa only [conj_conj] using core_conj (hp hc)
    · exact hp (by simpa [A,he])
  intro z hz
  rw [← h] at hz
  rcases hz with (((hz|⟨y,hy,rfl⟩)|⟨y,hy,rfl⟩)|⟨y,hy,rfl⟩)|⟨_,⟨y,hy,rfl⟩,rfl⟩
  · exact .inl (.inl (.inl (hb hz)))
  · left
    left
    right
    change spin t (-d) (spin t d y) ∈ frame n 1 ∧ spin t (2 * -d) (spin t d y) ∈ frame n 1
    rw [spin_add,spin_add,neg_add_cancel,spin_zero,show 2 * -d + d = -d by omega]
    exact ⟨hA hy, (hp hy).2⟩
  · left
    right
    change spin t d (spin t (-d) y) ∈ frame n 1 ∧ spin t (2*d) (spin t (-d) y) ∈ frame n 1
    rw [spin_add,spin_add,add_neg_cancel,spin_zero,show 2*d + -d = d by omega]
    exact ⟨hA hy, (hp hy).1⟩
  · refine .inr (.inl ?_)
    rw [← mul_assoc,mul_comm (conj u),unit_prod hu,one_mul]
    exact hb hy
  · refine .inr (.inr ?_)
    rw [map_mul,← mul_assoc,unit_prod hu,one_mul]
    exact core_conj (hb hy)

theorem allowed.conj {v : ℂ} (h : allowed n t d (starRingEnd ℂ v)) : allowed n t d v := by
  intro z hz
  have hh := h z hz
  rw [conj_conj] at hh
  exact hh.imp_right Or.symm

private theorem frame_rot (hn : 0 < n) (hu : u ∈ crown n 1) {z : ℂ} (hz : z ∈ frame n 1) :
    u*z ∈ frame n 1 := by
  let a : Circle := ⟨u, by
    change u ∈ Metric.sphere (0:ℂ) 1
    rw [Metric.mem_sphere,dist_zero_right,crown_unit hn norm_one hu]⟩
  let g := (rotation a).toIsometryEquiv
  have h₀ : g 0 = 0 := mul_zero _
  have h₁ : g 1 ∈ crown n 1 := by
    change u*1 ∈ crown n 1
    rwa [mul_one]
  exact image_subset_iff.mp (crown_motion hn g h₀ (show 1 ∈ crown n 1 from rfl) h₁).subset hz

private theorem wing_closed (hn : 0 < n) (t : ℝ) (d : ℤ) (u : ℂ) :
    IsClosed {z | u*z ∈ core n t d} :=
  (core_closed hn t d).preimage (show Continuous (u * ·) by fun_prop)

/-- If a side endpoint has no other possible owner, its whole local
wedge has to be admissible in the same side. Pulling back contradicts
the projection obstruction. -/
theorem side_repeat (hn : 3 ≤ n) (ho : Odd n) (ht : t ≠ 0)
    (hd : d = 1 ∨ d = 2) (hc : c%2 = 0) (h : allowed n t d (rot n c))
    (x : ℤ) (hp : x%2 = p) (he : closeEnd (x-c) (d*n) ∨ closeEnd (x-c) (-(d*n))) :
    node n p x ∈ central n t d ∨ node n p (x+c) ∈ core n t d := by
  by_contra! hno
  rw [node_add] at hno
  have hl : ∀ᶠ z in 𝓝 (node n p x), z ∈ frame n 1 → conj (rot n c)*z ∈ core n t d := by
    filter_upwards [(central_closed ho.pos t d).isOpen_compl.eventually_mem hno.1,
      (wing_closed ho.pos t d (rot n c)).isOpen_compl.eventually_mem hno.2] with z hy hb
    intro hz
    exact ((h z hz).resolve_left hy).resolve_right hb
  have hl' : Tendsto (rot n c * ·) (𝓝 (node n p (x-c))) (𝓝 (node n p x)) := by
    have e : rot n c * node n p (x-c) = node n p x := by rw [← node_add,sub_add_cancel]
    simpa only [e] using (show Continuous (rot n c * ·) by fun_prop).tendsto (node n p (x-c))
  apply no_core_end hn ho ht hd (show (x-c)%2 = p by omega) he
  filter_upwards [hl'.eventually hl] with z hz
  intro hP
  have hm := hz (frame_rot ho.pos (rot_even hn hc) hP)
  rwa [← mul_assoc,mul_comm (conj _),unit_prod (show ‖rot n c‖ = 1 from cis_norm _),one_mul] at hm

theorem center_repeat (hn : 7 ≤ n) (ho : Odd n) (ht : 0 < t*sigma p)
    (h : allowed n t 1 (rot n c)) (x : ℤ) (hp : x%2 = p)
    (hx₀ : 0 ≤ x) (hx₁ : x ≤ n) (he : closeEnd x (4*n)) :
    node n p (x-c) ∈ core n t 1 ∨ node n p (x+c) ∈ core n t 1 := by
  by_contra! hno
  rw [node_add,node_sub] at hno
  have h₁ : node n p x ∈ {z | conj (rot n c)*z ∈ core n t 1}ᶜ := hno.1
  have h₂ : node n p x ∈ {z | rot n c*z ∈ core n t 1}ᶜ := hno.2
  exact no_central_end hn ho ht hp hx₀ hx₁ he (by
    filter_upwards [(wing_closed ho.pos t 1 (conj (rot n c))).isOpen_compl.eventually_mem h₁,
      (wing_closed ho.pos t 1 (rot n c)).isOpen_compl.eventually_mem h₂] with z hb hc
    intro hz
    rcases h z hz with hm | hm | hm
    · exact hm
    · exact (hb hm).elim
    · exact (hc hm).elim)

end Poly.FiveCorners
