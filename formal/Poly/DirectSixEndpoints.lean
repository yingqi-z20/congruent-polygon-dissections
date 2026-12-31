/- The rotation and telescoping arguments adapt
   ../../heptagon5/formal/Hepta/{Orbit,RankDiagram}.lean.
   See ../../heptagon5/formal/NOTICE and ../../heptagon5/formal/LICENSE. -/
module

public import Poly.DirectSixMarks

@[expose] public section

/-! Simultaneous equations for the actual placements and the resulting
height bound for the direct matrix over the field of fractions. -/

noncomputable section
namespace Poly.DirectSix
open Hepta Complex Matrix Finset

variable {n m : ℕ} [NeZero m]

namespace Endpoint

def rotate (x : Circle) : Mass →+* Mass :=
  AddMonoidAlgebra.mapDomainRingHom ℤ (AddMonoidHom.mulLeft (x:ℂ))

@[simp] private theorem rotate_X (x : Circle) (z : ℂ) :
    rotate x (X z) = X (x*z) := by
  simp [rotate,X,AddMonoidAlgebra.mapDomainRingHom_apply,AddMonoidAlgebra.mapDomain_single]

def rhs (n m : ℕ) (u : Circle) (w : ℂ) :=
  (X (u * w) - X u) • posMark n m u + (X (-(u * w)) - X (-u)) • negMark n m u

def rotated (D : Dissection n 6) (u : Circle) (j : ℕ) (v : Fin m) :=
  rotate u (tips (turn (yaw m v.val / u) D.P) (rayDir n j))

theorem step (D : Dissection n 6) (hn : 5 ≤ n) (b : Fin 6 → ℕ) (t : Fin 6 → ℂ)
    (hf : ∀ i z, D.f i z = root m ^ b i * z + t i) (u : Circle) (j : ℕ) :
    directMatrix m (root m) b t *ᵥ rotated D u j =
      rhs n m u (root n^(j+1)) - rhs n m u (root n^j) := by
  ext v : 1
  rw [apply_matrix]
  have he := congrArg (rotate u) (direct_equation D hn (fun i => yaw m (b i)) t hf j
    (yaw m v.val / u))
  have hz (x : ℂ) : rotate u (hit n x 0) = hit n x 0 := by
    unfold hit
    split <;> simp
  simp only [map_sum,map_add,map_mul,edge,opp,map_sub,rotate_X,hz,mul_neg] at he
  refine Eq.trans (sum_congr rfl ?_) (he.trans ?_)
  · intro i _
    rw [rotated,yaw_plus,← div_mul_eq_mul_div,Circle.coe_div,← mul_assoc,mul_div_cancel₀ _
      (Circle.coe_ne_zero u),yaw_val]
  · simp only [rhs,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,posMark,negMark,
      Circle.coe_div]
    ring

theorem endpoints (D : Dissection n 6) (hn : 5 ≤ n) (b : Fin 6 → ℕ) (t : Fin 6 → ℂ)
    (hf : ∀ i z, D.f i z = root m ^ b i * z + t i) (u : Circle) (j : ℕ) :
    ∃ v, directMatrix m (root m) b t *ᵥ v = rhs n m u (root n ^ j) := by
  induction j with
  | zero => exact ⟨0,by simp [rhs]⟩
  | succ j ih =>
    obtain ⟨v,hv⟩ := ih
    exact ⟨rotated D u j + v,by rw [mulVec_add,step D hn b t hf,hv,sub_add_cancel]⟩

end Endpoint

open Endpoint

omit [NeZero m] in
theorem height_bound (D : Dissection n 6) (hn : 5 ≤ n) (h3 : ¬3∣n) (hm : 0<m)
    (b : Fin 6 → ℕ) (t : Fin 6 → ℂ) (hf : ∀ i z, D.f i z = root m ^ b i * z + t i) :
    directRank m (root m) b t + (n.totient-1) * blocks n m ≤ m + blocks n m := by
  let : NeZero m := ⟨hm.ne'⟩
  let : NeZero n.totient := ⟨(Nat.totient_pos.mpr (by omega)).ne'⟩
  let y := fun a : Fin (blocks n m) => yaw m a.val
  have hb := endpoint_bound (directMatrix m (root m) b t)
    (fun a => posMark n m (y a)) (fun a => negMark n m (y a))
    (fun a i => (root m)^a.val * root n ^ (i.val+1))
    (fun a => root m^a.val) (columns b t) (fun a => marks (by omega) hm h3 a.val)
    (block_basis (by omega) hm) (fun a i => endpoints D hn b t hf (y a) (i.val+1))
  rw [Fintype.card_fin,Fintype.card_fin] at hb
  exact hb

end Poly.DirectSix
