module

public import Existence.Nine.DescentRoute
public import Existence.Nine.Model

/-! For routes beginning in the central disk, certify that a whole disk of
radius 3/20 fits behind every required half-plane. Point coordinates use
the common scale 144 from the descent tests. -/

@[expose] public section
namespace Existence.Nine
open Descent Complex

namespace Center

def margin (z : Z6) : Bool :=
  ((z.smul 5).sub (Z6.one.smul 108)).posTest

def walls (d : Z6) (w : ℕ) : Bool :=
  Table.allBelow (fun k => margin ((Z6.rot k d).add (Table.Cz.smul w))) 9

def outer (d : Z6) (k : ℕ) : Bool :=
  walls d 16 && Nat.blt k 9 && margin ((Z6.rot k d).sub (Table.Cz.smul 8))

def check (f : Z6) (t : ℕ) : Z6 → ℕ → List Leg → Bool
  | d, s, [] => d.beq f && Nat.beq s t
  | d, s, (i,j,k) :: r =>
    let u := d.add (vec i)
    let v := u.sub (vec j)
    Nat.blt i 18 && Nat.blt j 18 && Nat.beq (i % 3) s &&
      outer u k && walls v 8 && check f t v (j % 3) r

def lamZ : Z6 :=
  let u := (Z6.rot 2 Z6.one).add (Z6.rot 7 Z6.one)
  (Z6.rot 7 (Table.Vz.smul 8)).mul ((u.mul u).mul u)

theorem lamZ_pt : pt lamZ = lam := by
  simp only [pt,lamZ,lam,vv,Z6.eval_mul,Z6.eval_rot,Z6.eval_smul,Z6.eval_add,Z6.eval_one]
  push_cast
  ring

theorem margin_at {z : Z6} (h : margin z = true) : 3/20 < z.eval.re / 144 := by
  have h' := Z6.re_pos h
  rw [Z6.eval_sub, Z6.eval_smul, Z6.eval_smul,Z6.eval_one] at h'
  norm_num [mul_re] at h'
  linarith

theorem bound {x : ℂ} (hx : ‖x‖ ≤ 3/20) (k : ℕ) :
    -(3/20) ≤ (U^k * x).re := by
  have h := Complex.abs_re_le_norm (U ^ k * x)
  rw [norm_mul,norm_pow,norm_U,one_pow,one_mul] at h
  exact (abs_le.mp (h.trans hx)).1

theorem walls_at {d : Z6} {w : ℕ} {x : ℂ} (h : walls d w = true)
    (hx : ‖x‖ ≤ 3/20) (k : ℕ) (hk : k < 9) :
    -((w : ℝ)*cr / 8) ≤ (U^k * (x + pt d)).re := by
  have hm := margin_at (allBelow_at h k hk)
  rw [Z6.eval_add,Z6.eval_rot,Z6.eval_smul,Cz_eval,add_re] at hm
  have eq : (((w:ℂ) * (18 * cr))).re = (w:ℝ) * (18 * cr) := by
    norm_num [mul_re,mul_im]
  rw [eq] at hm
  rw [mul_add,add_re,pt,← mul_div_assoc,div_ofNat_re]
  linarith [bound hx k]

theorem outer_at {d : Z6} {k : ℕ} {x : ℂ} (h : outer d k = true)
    (hx : ‖x‖ ≤ 3/20) : x + pt d ∈ Y := by
  simp only [outer,Bool.and_eq_true,Nat.blt_eq] at h
  refine ⟨fun j hj => ?_,k,h.1.2,?_⟩
  · have hm := walls_at h.1.1 hx j hj
    norm_num only [Nat.cast_ofNat] at hm
    linarith
  have hm := margin_at h.2
  rw [Z6.eval_sub,Z6.eval_rot,Z6.eval_smul,Cz_eval,sub_re] at hm
  have eq : ((((8:ℕ):ℂ) * (18 * cr))).re = 8 * (18 * cr) := by
    norm_num [mul_re,mul_im]
  rw [eq] at hm
  rw [mul_add,add_re,pt,← mul_div_assoc,div_ofNat_re]
  linarith [bound hx k]

theorem checked {d f : Z6} {x : ℂ} {s t : ℕ} {r : List Leg}
    (h : check f t d s r = true) (hx : ‖x‖ ≤ 3/20) (hp : x + pt d ∈ P) :
    Route (s : ZMod 3) (x + pt d) (t : ZMod 3) (x + pt f) r.length := by
  induction r generalizing d s with
  | nil =>
    simp only [check, Bool.and_eq_true, Nat.beq_eq] at h
    have he : pt d = pt f := by rw [pt, pt, Z6.eval_of_beq h.1]
    rw [he,h.2]
    exact .refl _ _
  | cons l r ih =>
    obtain ⟨i,j,k⟩ := l
    simp only [check, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at h
    obtain ⟨⟨⟨⟨⟨hi,hj⟩,rfl⟩,ht⟩,hv⟩,hr⟩ := h
    have hp' : x + pt ((d.add (vec i)).sub (vec j)) ∈ P := by
      refine (mem_P _).mpr fun m hm => ?_
      have hh := walls_at hv hx m hm
      norm_num only [Nat.cast_ofNat] at hh
      linarith
    obtain ⟨gi,ei,si⟩ := vec_at hi
    obtain ⟨gj,ej,sj⟩ := vec_at hj
    have hy := ih hr hp'
    rw [← si, List.length_cons]
    rw [← sj] at hy
    refine Route.step gi gj hp ?_ ?_ hp' hy
    · rw [← ei,add_assoc,← pt_add]
      exact outer_at ht hx
    · rw [pt_sub,pt_add,ei,ej]
      ring

end Center

open Center

theorem ball_P {x : ℂ} (hx : ‖x‖ ≤ 3/20) : x ∈ P := by
  refine (mem_P _).mpr fun k _ => ?_
  linarith [Geo.cr_half, bound hx k]

set_option maxRecDepth 4096 in
theorem lam_norm : 0 < ‖lam‖ ∧ ‖lam‖ ≤ 1/20 := by
  have hp := Z6.re_pos (x := sq lamZ) (by decide +kernel)
  have hm := Z6.re_nonneg
    (x := (Z6.one.smul 20736).sub ((sq lamZ).smul 400)) (by decide +kernel)
  rw [sq_pt,lamZ_pt] at hp
  rw [Z6.eval_sub,Z6.eval_smul,Z6.eval_smul,Z6.eval_one,sub_re] at hm
  norm_num [mul_re] at hm
  rw [sq_pt,lamZ_pt] at hm
  constructor <;> nlinarith [norm_nonneg lam]

end Existence.Nine
