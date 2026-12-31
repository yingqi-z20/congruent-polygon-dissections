module

public import Poly.SignedFlowTests

@[expose] public section

/-! The actual layered bipartite graph. Labels are residues, and the
action simultaneously moves the point, layer and direction. -/

noncomputable section
namespace Poly.Signed.Flow
open Set Hepta Complex Winding

abbrev Layer (p q : ℕ) := Fin p ⊕ Fin q
abbrev Node (p q : ℕ) := ℂ × Layer p q
abbrev Current (n : ℕ) := Fin n → Fn
abbrev Charge (p q : ℕ) := Layer p q → Fn

structure Graph (n p q : ℕ) where
  s : ℂ
  hn : 3 ≤ n
  hp : p ∣ n
  hq : q ∣ n

variable {n p q : ℕ}

def rot (r : Fin n) := root n ^ r.val

theorem rot_ne (r : Fin n) : rot r ≠ 0 := pow_ne_zero _ (sec_root_ne n)

theorem rot_norm (r : Fin n) : ‖rot r‖ = 1 := by simp [rot,root,cis_norm]

theorem rot_add (r i : Fin n) : rot (r+i) = rot r * rot i := by
  rw [rot,Fin.val_add,Boards.Mesh.power_mod (lt_of_le_of_lt (Nat.zero_le _) r.isLt),pow_add]
  rfl

theorem rot_inj {r i : Fin n} (h : rot r = rot i) : r = i :=
  Fin.ext ((root_primitive (lt_of_le_of_lt (Nat.zero_le _) r.isLt)).pow_inj r.isLt i.isLt h)

theorem frame_le {z a : ℂ} (hn : 3 ≤ n) (ha : a ≠ 0) (hz : z ∈ frame n a) : ‖z‖ ≤ ‖a‖ := by
  rw [← (frame_fan hn ha).cover] at hz
  obtain ⟨i,hi⟩ := mem_iUnion.mp hz
  have hs : ({0,a*root n^i.val,a*root n^(i.val+1)} : Set ℂ) ⊆ Metric.closedBall 0 ‖a‖ := by
    rintro _ (rfl|rfl|rfl) <;> simp [root,cis_norm]
  simpa using (convexHull_min hs (convex_closedBall _ _)) hi

theorem rotate_frame (r : Fin n) {a x : ℂ} (h : x ∈ frame n a) : rot r*x ∈ frame n a := by
  let H := LinearMap.mulLeft ℝ (rot r)
  have hh : H '' crown n a ⊆ crown n a := by
    rintro _ ⟨z,hz,rfl⟩
    change (rot r*z)^n = a^n
    change z^n = a^n at hz
    rw [rot,mul_pow,← pow_mul,mul_comm r.val n,pow_mul,
      (root_primitive (lt_of_le_of_lt (Nat.zero_le _) r.isLt)).pow_eq_one,one_pow,one_mul,hz]
  have he : H '' frame n a ⊆ frame n a := by
    rw [frame,LinearMap.image_convexHull]
    exact convexHull_mono hh
  exact he (mem_image_of_mem _ h)

section
variable [NeZero n]

@[simp] theorem rot_zero : rot (0 : Fin n) = 1 := by simp [rot]

theorem rot_neg (r : Fin n) : rot (-r) = (rot r)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← rot_add,neg_add_cancel,rot_zero])

end

theorem rot_iff (r : Fin n) (a z : ℂ) : rot r*z ∈ frame n a ↔ z ∈ frame n a := by
  let _ : NeZero n := ⟨(lt_of_le_of_lt (Nat.zero_le _) r.isLt).ne'⟩
  refine ⟨fun h => ?_,rotate_frame r⟩
  simpa only [rot_neg,inv_mul_cancel_left₀ (rot_ne r)] using rotate_frame (-r) h

theorem rot_annulus (r : Fin n) (p q : ℕ) (z : ℂ) :
    rot r*z ∈ annulus n p q ↔ z ∈ annulus n p q := by
  simp only [annulus,mem_sdiff,rot_iff]

def residue [NeZero p] (i : Fin n) : Fin p := ⟨i.val%p,Nat.mod_lt _ (NeZero.pos _)⟩

theorem residue_add [NeZero p] (hd : p ∣ n) (r i : Fin n) :
    residue (p := p) (r+i) = residue r + residue i := by
  ext
  simp only [residue,Fin.val_add,Nat.mod_mod_of_dvd _ hd]
  exact Nat.add_mod ..

namespace Graph

variable (G : Graph n p q)

def step (i : Fin n) := G.s * rot i

def legal (i : Fin n) (x : ℂ) := x ∈ frame n 1 ∧ x+G.step i ∈ annulus n p q

theorem step_add (r i : Fin n) : G.step (r+i) = rot r * G.step i := by
  rw [step,step,rot_add]
  ring

theorem legal_rotate (r i : Fin n) (x : ℂ) : G.legal (r+i) (rot r*x) ↔ G.legal i x := by
  rw [legal,legal,step_add,← mul_add,rot_iff,rot_annulus]

variable [NeZero p] [NeZero q]

def src (_ : Graph n p q) (i : Fin n) : Layer p q := .inl (residue i)
def dst (_ : Graph n p q) (i : Fin n) : Layer p q := .inr (residue i)

def turn (_ : Graph n p q) (r : Fin n) : Equiv.Perm (Layer p q) :=
  Equiv.sumCongr (Equiv.addLeft (residue r)) (Equiv.addLeft (residue r))

theorem turn_src (r i : Fin n) : G.turn r (G.src i) = G.src (r+i) := by
  change Sum.inl _ = Sum.inl _
  simp only [residue_add G.hp]
  rfl

theorem turn_dst (r i : Fin n) : G.turn r (G.dst i) = G.dst (r+i) := by
  change Sum.inr _ = Sum.inr _
  simp only [residue_add G.hq]
  rfl

def area (_ : Graph n p q) : Layer p q → Set ℂ
  | .inl _ => frame n 1
  | .inr _ => annulus n p q

def sign (_ : Graph n p q) : Layer p q → ℤ
  | .inl _ => 1
  | .inr _ => -1

def demand : Charge p q := fun c z => G.sign c * chi (G.area c) z

theorem demand_rot (r : Fin n) (c : Layer p q) (z : ℂ) :
    G.demand (G.turn r c) (rot r*z) = G.demand c z := by
  cases c <;> simp [demand,turn,sign,area,chi] <;> split_ifs <;> grind [rot_iff,rot_annulus]

omit [NeZero p] [NeZero q] in
theorem area_bound (c : Layer p q) {z : ℂ} (hz : z ∈ G.area c) : ‖z‖ ≤ radiusRatio p q := by
  have hr : (0:ℝ) < radiusRatio p q := zero_lt_one.trans_le (radius_ge _ _)
  cases c with
  | inl _ =>
    exact (frame_le G.hn one_ne_zero hz).trans (by rw [norm_one]; exact radius_ge _ _)
  | inr _ =>
    have hu : z ∈ annulus n p q := hz
    simpa only [norm_real,Real.norm_eq_abs,abs_of_pos hr] using
      frame_le G.hn (ofReal_ne_zero.mpr hr.ne') hu.1

omit [NeZero p] [NeZero q] in
theorem area_tests (c : Layer p q) : Tests (n*3+n*3) (G.area c) := by
  have h := cost_frame G.hn one_ne_zero
  cases c with
  | inl _ => exact h.mono (Nat.le_add_right _ _)
  | inr _ =>
    have hr : (0:ℝ) < radiusRatio p q := zero_lt_one.trans_le (radius_ge _ _)
    apply (h.pair (cost_frame G.hn (ofReal_ne_zero.mpr hr.ne'))).derive
    intro x y e
    simp only [Prod.mk.injEq] at e
    simp only [area,annulus,mem_sdiff,e.1,e.2]

/-- Divergence as an additive map on currents extended by zero. -/
def div : Current n →+ Charge p q where
  toFun f c z := ∑ i, ((if c = G.src i then f i z else 0) -
    (if c = G.dst i then f i (z-G.step i) else 0))
  map_zero' := by ext; simp
  map_add' := by
    intro f g
    funext c z
    simp only [Pi.add_apply,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    split_ifs <;> abel

theorem div_apply (f : Current n) (c : Layer p q) (z : ℂ) :
    G.div f c z = ∑ i, ((if c = G.src i then f i z else 0) -
      (if c = G.dst i then f i (z-G.step i) else 0)) := rfl

end Graph

end Poly.Signed.Flow
