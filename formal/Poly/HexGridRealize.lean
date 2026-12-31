module

public import Poly.HexGridAlign

@[expose] public section

/-! Realization of the six-cell prototype by equilateral triangles.
A rigid copy of the reference triangle determines the entire motion:
an aligned copy forces both the integral shift and the dihedral part. -/

noncomputable section
namespace Poly.HexRigid
open Hepta Set Complex HexPlane HexGrid HexStrip
open scoped ComplexConjugate

theorem E_apply (x y : ℝ) : E (x,y) = (x:ℂ)+(y:ℂ)*ω := by
  have hw : ω = E (0,1) := by simpa [ω,corners] using (corners_eq 1).symm
  rw [hw]
  apply Complex.ext <;> simp [E_re, E_im] <;> ring

theorem triangle_zero : triangle (prot 0) = sec 6 0 := by
  ext z
  obtain ⟨⟨x,y⟩,rfl⟩ := E.surjective z
  have he : secEquiv (by decide : 3 ≤ 6) 0 (x,y) = E (x,y) := by simp [E_apply,ω]
  have hh := secEquiv_mem_sec (by decide : 3 ≤ 6) 0 (x,y)
  rw [he] at hh
  rw [hh]
  norm_num [triangle,prot,slab]
  constructor <;> intro h <;> repeat' first | apply And.intro | linarith

/-- Rigid motions sending the reference triangle to the six triangles of P. -/
def localPose : Fin 6 → Pose :=
  ![⟨0,0,0⟩,⟨0,0,1⟩,⟨1,1,0⟩,⟨1,1,1⟩,⟨1,1,2⟩,⟨0,1,-1⟩]

theorem local_zero (z : ℂ) : motion (localPose 0) z = z := by
  obtain ⟨⟨x,y⟩,rfl⟩ := E.surjective z
  simp [motion,signedPerm_E,perm,localPose]

theorem local_image (j : Fin 6) :
    motion (localPose j) '' sec 6 0 = triangle (prot j) := by
  have hj : ∀ i, act (localPose i) (prot 0) = prot i := by decide +kernel
  rw [← triangle_zero,motion_triangle _ (prot_valid 0),hj]

theorem proto_tiling : Tiling (P E) (fun j => triangle (prot j)) := by
  refine ⟨prototype_eq.symm,?_⟩
  have hi : ∀ i j, prot i = prot j → i=j := by decide +kernel
  intro i j hne
  exact disjoint_left.mpr fun _ hx hy =>
    hne (hi i j (triangle_unique (prot_valid i) (prot_valid j) hx hy))

private def index (b : Bool) : Fin 6 → Fin 12 :=
  if b then ![11,4,3,10,5,2] else ![0,7,8,1,6,9]

set_option maxHeartbeats 750000 in
private theorem code_eq (b : Bool) (i : Fin 6) (z : ℂ) :
    signedPerm (index b i) z = ω^i.val * (if b then conj z else z) := by
  have h₄ : ω^4 = -ω := by rw [show (4:ℕ) = 3+1 by decide,pow_succ,omega_cube,neg_one_mul]
  have h₅ : ω^5 = 1-ω := by
    rw [show (5:ℕ) = 3+2 by decide,pow_add,omega_cube,omega_sq]
    ring
  obtain ⟨⟨x,y⟩,rfl⟩ := E.surjective z
  rw [signedPerm_E]
  cases b <;> fin_cases i <;>
    simp [index,perm,E_apply,h₄,h₅,omega_cube,omega_sq,conj_omega] <;>
    ring_nf <;> rw [omega_sq] <;> ring

private theorem rigid {g : Iso} {u : ℂ} {b : Bool}
    (hg : ∀ z : ℂ, g z = g 0 + u*(if b then conj z else z))
    (hp : Lattice (g 0)) (hu : u^6 = 1) : ∃ m, motion m = g := by
  obtain ⟨i,hi,he⟩ := (root_primitive (by decide : 0 < 6)).eq_pow_of_pow_eq_one hu
  obtain ⟨x,y,hxy⟩ := hp
  let j : Fin 6 := ⟨i,hi⟩
  refine ⟨⟨index b j,x,y⟩, IsometryEquiv.ext fun z => ?_⟩
  change signedPerm (index b j) z + E (x,y) = g z
  rw [code_eq,show ω^j.val = u from he,hg z,hxy,add_comm]

/-- Record a motion of the reference triangle by its positively oriented
edge, allowing the original motion to reverse orientation. -/
theorem as_triangle (g : Iso) :
    ∃ e : Edge, ‖e.2‖ = 1 ∧ g '' sec 6 0 = tri e ∧
      (Aligned e → ∃ m, motion m = g) := by
  obtain ⟨u,b,hg⟩ := iso_form g
  have h : g '' sec 6 0 = convexHull ℝ {g 0,g 1,g ω} := by
    simp [sec,iso_hull,image_insert_eq,ω]
  cases b
  · refine ⟨(g 0,u),Circle.norm_coe u,?_,fun ha => rigid hg ha.1 ha.2⟩
    rw [h,tri_eq,hg 1,hg ω]
    simp [mul_comm ω]
  · refine ⟨(g 0,(u:ℂ)*conj ω),?_,?_,?_⟩
    · simp [omega_norm]
    · have hw : ω*conj ω = 1 := by rw [conj_omega]; linear_combination -omega_sq
      have hw' : ω*((u:ℂ)*conj ω) = (u:ℂ) := by rw [mul_left_comm,hw,mul_one]
      rw [h,tri_eq,hg 1,hg ω]
      simp [hw']
      rw [pair_comm]
    · intro ha
      apply rigid hg ha.1
      have h₁ := ha.2
      rw [mul_pow,← map_pow,omega_six,map_one,mul_one] at h₁
      exact h₁

end Poly.HexRigid
