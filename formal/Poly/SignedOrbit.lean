module

public import Poly.SignedMotions

@[expose] public section

/-! Sum the rotation orbit of an integer function. Rotation differences
then vanish exactly. A translation difference becomes its entire orbit
of translations, and exceptional sets remain finite unions of lines. -/

noncomputable section
namespace Poly.Signed
open Set Hepta Complex Winding

variable {Γ : AddSubgroup ℂ} {n : ℕ} {d : ℂ} {f g : Fn}

def push (d : ℂ) : Fn →+ Fn where
  toFun f z := f (d⁻¹*z)
  map_zero' := rfl
  map_add' _ _ := rfl

theorem push_push (d e : ℂ) (f : Fn) : push d (push e f) = push (d*e) f := by
  funext z
  change f (e⁻¹*(d⁻¹*z)) = f ((d*e)⁻¹*z)
  rw [mul_inv_rev,mul_assoc]

theorem push_tri (hd : d ≠ 0) (a b c : ℂ) :
    push d (chi (tri a b c)) = chi (tri (d*a) (d*b) (d*c)) := by
  have he : (fun z : ℂ => d*z) '' tri a b c = tri (d*a) (d*b) (d*c) := by
    change LinearMap.mulLeft ℝ d '' tri a b c = _
    rw [tri,LinearMap.image_convexHull,image_insert_eq,image_insert_eq,image_singleton]
    rfl
  funext z
  have hz : d⁻¹*z ∈ tri a b c ↔ z ∈ tri (d*a) (d*b) (d*c) := by
    rw [← he]
    constructor
    · exact fun h => ⟨d⁻¹*z,h,mul_inv_cancel_left₀ hd z⟩
    · rintro ⟨u,hu,rfl⟩
      rwa [inv_mul_cancel_left₀ hd]
  change chi _ (d⁻¹*z) = _
  by_cases h : d⁻¹*z ∈ tri a b c
  · simp [chi,h,hz.mp h]
  · simp [chi,h,mt hz.mpr h]

theorem push_null (hd : d ≠ 0) (hf : f ∈ null) : push d f ∈ null := by
  obtain ⟨L,hL,hf⟩ := hf
  let rot (l : Line) : Line := ⟨d*l.p,d*l.d,mul_ne_zero hd l.ne⟩
  refine ⟨rot '' L,hL.image rot,fun z hz => hf (d⁻¹*z) ?_⟩
  intro l hl he
  apply hz (rot l) (mem_image_of_mem rot hl)
  change det (d*l.d) (z-d*l.p) = 0
  have h := det_mul d l.d (d⁻¹*z-l.p)
  rwa [mul_sub,mul_inv_cancel_left₀ hd,he,mul_zero] at h

def orbit (n : ℕ) : Fn →+ Fn where
  toFun f := ∑ i : Fin n, push (root n^i.val) f
  map_zero' := by simp
  map_add' _ _ := by simp [Finset.sum_add_distrib]

theorem orbit_apply (n : ℕ) (f : Fn) : orbit n f = ∑ i : Fin n, push (root n^i.val) f := rfl

theorem orbit_null (n : ℕ) (hf : f ∈ null) : orbit n f ∈ null := by
  rw [orbit_apply]
  exact null.sum_mem (fun i _ => push_null (pow_ne_zero i.val (sec_root_ne n)) hf)

theorem orbit_fixed (hn : 0 < n) (j : ℕ) (f : Fn) :
    orbit n (push (root n^j) f) = orbit n f := by
  let _ : NeZero n := ⟨hn.ne'⟩
  let t : Fin n := ⟨j%n,Nat.mod_lt _ hn⟩
  apply Fintype.sum_equiv (Equiv.addRight t)
  intro i
  change push (root n^i.val) (push (root n^j) f) = push (root n^(i+t).val) f
  rw [push_push,Fin.val_add,Boards.Mesh.power_mod hn,pow_add]
  exact congrArg (fun x => push (root n^i.val*x) f) (Boards.Mesh.power_mod hn j).symm

/-- The subgroup generated only by full rotation sums of translation differences. -/
def swept (Γ : AddSubgroup ℂ) (n : ℕ) : AddSubgroup Fn :=
  AddSubgroup.closure (range (fun j : Jump Γ => orbit n j.diff))

theorem orbit_moves (hn : 0 < n) : moves Γ n ≤ (swept Γ n).comap (orbit n) := by
  apply sup_le
  · apply (AddSubgroup.closure_le _).mpr
    rintro _ ⟨j,rfl⟩
    exact AddSubgroup.subset_closure
      (show orbit n j.diff ∈ range (fun j : Jump Γ => orbit n j.diff) from ⟨j,rfl⟩)
  · apply (AddSubgroup.closure_le _).mpr
    rintro _ ⟨a,b,c,j,rfl⟩
    rw [SetLike.mem_coe,AddSubgroup.mem_comap,map_sub,
      ← push_tri (pow_ne_zero j (sec_root_ne n)),orbit_fixed hn,sub_self]
    exact (swept Γ n).zero_mem

theorem orbit_project (hn : 0 < n) (he : project (moves Γ n) f = project (moves Γ n) g) :
    project (swept Γ n) (orbit n f) = project (swept Γ n) (orbit n g) := by
  obtain ⟨a,ha,b,hb,h⟩ := AddSubgroup.mem_sup.mp (project_eq.mp he)
  rw [project_eq,← map_sub,← h,map_add]
  exact AddSubgroup.mem_sup.mpr ⟨_,orbit_null n ha,_,orbit_moves hn hb,rfl⟩

theorem orbit_jump (n : ℕ) (j : Jump Γ) :
    orbit n j.diff = ∑ i : Fin n,
      (chi (tri (root n^i.val*j.a) (root n^i.val*j.b) (root n^i.val*j.c)) -
       chi (tri (root n^i.val*(j.a+j.t)) (root n^i.val*(j.b+j.t)) (root n^i.val*(j.c+j.t)))) := by
  rw [orbit_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [Jump.diff,map_sub,push_tri (pow_ne_zero i.val (sec_root_ne n)),
    push_tri (pow_ne_zero i.val (sec_root_ne n))]

/-- Unpack the generated subgroup as a finite integer sum. -/
theorem swept_repr (hf : f ∈ swept Γ n) :
    ∃ (ι : Type) (_ : Fintype ι) (j : ι → Jump Γ) (c : ι → ℤ),
      f = ∑ i, c i • orbit n (j i).diff := by
  induction hf using AddSubgroup.closure_induction with
  | mem _ hx =>
    obtain ⟨u,rfl⟩ := hx
    exact ⟨Unit,inferInstance,fun _ => u,fun _ => 1,by simp⟩
  | zero => exact ⟨Empty,inferInstance,Empty.elim,Empty.elim,by simp⟩
  | add _ _ _ _ hx hy =>
    obtain ⟨I,_,j,c,rfl⟩ := hx
    obtain ⟨J,_,k,d,rfl⟩ := hy
    exact ⟨I ⊕ J,inferInstance,Sum.elim j k,Sum.elim c d,by rw [Fintype.sum_sum_type]; rfl⟩
  | neg _ _ hx =>
    obtain ⟨I,_,j,c,rfl⟩ := hx
    exact ⟨I,inferInstance,j,fun i => -c i,by simp [Finset.sum_neg_distrib]⟩

end Poly.Signed
