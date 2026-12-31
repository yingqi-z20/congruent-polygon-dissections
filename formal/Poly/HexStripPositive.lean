module

public import Poly.HexStripRotate
public import Poly.SectorLiftMotion

@[expose] public section

/-! Strip constructions from `hexagon/polygon-strips.zh.md`.
For an odd number n of axes, n rotated strips suffice. For every n,
2n rotated strips suffice. These constructions use the actual unit frame. -/

noncomputable section
namespace Poly.HexStrip
open Hepta Complex Set

namespace Rotating
variable {n m : ℕ}

theorem double_root (hn : 0 < n) : root n = root (2*n)^2 := by
  rw [root_pow,show root n = cis (step n) from rfl]
  congr 1
  unfold step
  push_cast
  have h : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp

private theorem pairs (f : ℕ → ℤ) (n : ℕ) :
    ∑ i ∈ Finset.range n, (f (2*i) + f (2*i+1)) = ∑ i ∈ Finset.range (2*n), f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ,Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_succ,ih,
      add_assoc]

private theorem odd_steps (hn : 3 ≤ n) (hm : n = 2*m+1) :
    let s := root (2*n)
    let w := s*(1-s)
    ∀ i, point n w i m = s^(2*i) ∧ point n w i (m+1) = s^(2*i+1) := by
  let s := root (2*n)
  let w := s*(1-s)
  have hr := double_root (show 0 < n by omega)
  have he : root n^m * s = -1 := by
    change root n^m * root (2*n) = _
    rw [hr,← pow_mul,← pow_succ,← hm,Poly.Lift.root_half (by omega)]
  have hs : 1+s ≠ 0 := by
    intro hs
    have h1 := (root_primitive (show 0 < n by omega)).ne_one (by omega)
    apply h1
    rw [hr,show root (2*n) = -1 from eq_neg_of_add_eq_zero_right hs]
    norm_num
  have e : (∑ k ∈ Finset.range m, root n^k) * w = 1 := by
    apply mul_left_cancel₀ hs
    calc
      _ = ((∑ k ∈ Finset.range m, root n^k) * (1-root n)) * s := by
        have h : root n = s^2 := hr
        let a := ∑ k ∈ Finset.range m, root n^k
        change (1+s)*(a*(s*(1-s))) = (a*(1-root n))*s
        rw [h]; ring
      _ = _ := by rw [geom_sum_mul_neg,sub_mul,one_mul,he]; ring
  have eh (i) : point n w i m = s^(2*i) := by
    rw [point,e,mul_one,pow_mul,show s^2 = root n from hr.symm]
  dsimp only
  intro i
  refine ⟨eh i,?_⟩
  rw [← point_shift,eh (i+1),Nat.mul_succ,pow_add,pow_succ,hr,← pow_mul]
  change s^(2*i)*s^2 + s^(2*i)*(s*(1-s)) = s^(2*i)*s
  ring

theorem odd (hn : 3 ≤ n) (ho : Odd n) : StripDissection (2*n) n := by
  obtain ⟨m,hm⟩ := ho
  let s := root (2*n)
  have hw : s*(1-s) ≠ 0 :=
    mul_ne_zero (sec_root_ne _) (sub_ne_zero.mpr
      ((root_primitive (show 0 < 2*n by omega)).ne_one (by omega)).symm)
  refine construct (by omega) hn (m := m) (by omega) (by omega) hw ?_
  intro z
  have e := odd_steps hn hm
  simp only [s,fun i => (e i).1,fun i => (e i).2,Nat.mul_succ]
  exact pairs (fun i => Winding.edge z (root (2*n)^i) (root (2*n)^(i+1))) n

private theorem midpoint (z a b : ℂ) :
    Winding.edge z a ((a+b)/2) + Winding.edge z ((a+b)/2) b = Winding.edge z a b := by
  by_cases h : b = a
  · subst b
    rw [show (a+a)/2 = a by ring]
    simp [Winding.edge]
  have h' := sub_ne_zero.mpr h
  have hp (p : ℂ) : Winding.weight z ((b-a)/2) p = Winding.weight z (b-a) p := by
    apply Winding.weight_parallel (div_ne_zero h' two_ne_zero) h'
    simp [Winding.det]
    ring
  rw [Winding.edge,Winding.edge,Winding.edge,
    show (a+b)/2-a = (b-a)/2 by ring,show b-(a+b)/2 = (b-a)/2 by ring,
    hp,hp,hp]
  ring

def width (n : ℕ) := (1-root (2*n))/2

theorem width_ne (hn : 2 ≤ n) : width n ≠ 0 :=
  div_ne_zero (sub_ne_zero.mpr
    ((root_primitive (show 0 < 2*n by omega)).ne_one (by omega)).symm) two_ne_zero

private theorem even_steps (hn : 2 ≤ n) (i : ℕ) :
    point (2*n) (width n) i n = root (2*n)^i ∧
    point (2*n) (width n) (i+1) (n-1) = (root (2*n)^i + root (2*n)^(i+1))/2 := by
  have e : point (2*n) (width n) i n = root (2*n)^i := by
    rw [point,width,← mul_div_assoc,geom_sum_mul_neg,Poly.Lift.root_half hn]
    ring
  refine ⟨e,?_⟩
  have h := point_shift (2*n) (width n) i (n-1)
  rw [Nat.sub_add_cancel (by omega),e] at h
  rw [eq_sub_of_add_eq h,pow_succ,width]
  ring

theorem even_balance (hn : 2 ≤ n) (z : ℂ) :
    (∑ i ∈ Finset.range (2*n), (Winding.edge z (point (2*n) (width n) i (n-1))
      (point (2*n) (width n) i (n-1+1)) + Winding.edge z (point (2*n) (width n) i (n-1+1))
        (point (2*n) (width n) (i+1) (n-1)))) =
    ∑ i ∈ Finset.range (2*n), Winding.edge z (root (2*n)^i) (root (2*n)^(i+1)) := by
  let f (i : ℕ) := Winding.edge z (point (2*n) (width n) i (n-1)) (point (2*n) (width n) i n)
  have hf : f (2*n) = f 0 := by simp only [f,point_period (by omega : 0 < 2*n)]
  rw [Nat.sub_add_cancel (by omega : 1 ≤ n),Finset.sum_add_distrib,← shift_sum f hf,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  unfold f
  rw [(even_steps hn i).2,(even_steps hn (i+1)).1,(even_steps hn i).1,add_comm,midpoint]

theorem full (hn : 2 ≤ n) : StripDissection (2*n) (2*n) :=
  construct (by omega) (by omega) (m := n-1) (by omega) (by omega) (width_ne hn) (even_balance hn)

theorem square_one : StripDissection 4 1 := by
  let u := root 4 - 1
  let v := root 4 * u
  have hu : u ≠ 0 :=
    sub_ne_zero.mpr ((root_primitive (show 0 < 4 by decide)).ne_one (by decide))
  have hv : 0 < height u v := by
    change 0 < (root 4 * u / u).im
    rw [mul_div_cancel_right₀ _ hu]
    exact sec_root_im_pos (by decide)
  have h₂ : root 4 ^ 2 = -1 := Poly.Lift.root_half (d := 2) le_rfl
  have h₃ : root 4 ^ 3 = -(root 4) := by rw [pow_succ,h₂,neg_one_mul]
  have h₄ : root 4 ^ 4 = 1 := (root_primitive (by decide : 0 < 4)).pow_eq_one
  have ht : Tiling (frame 4 1) (fun _ : Fin 1 => para 1 u v) := by
    apply tiling (by decide) (fun _ => 1) (fun _ => u) (fun _ => v) (fun _ => hu) (fun _ => hv)
    intro z
    have he : 1 + u = root 4 := add_sub_cancel ..
    have he' : 1 + u + v = -1 := by
      rw [he,← h₂]
      unfold v u
      ring
    have he'' : 1 + v = -(root 4) := by rw [show 1+v = 1+u+v-u by abel,he']; unfold u; ring
    rw [Fin.sum_univ_one,boundary,he',he'',he]
    norm_num [Fin.sum_univ_succ,h₂,h₃,h₄]
    ring
  let p (i : ℕ) : ℂ := 1 + (i:ℝ) • v
  have hp (j : Fin 1) : p j.val = 1 ∧ p (j.val+1) - p j.val = v := by
    fin_cases j
    simp [p]
  refine of_tiles (α := Unit) (m := 1) ⟨()⟩ (by simp) (fun _ => IsometryEquiv.refl ℂ)
    p u (by decide) hu (fun j => by rw [(hp j).2]; exact hv.ne') ?_
  let e : (Unit × Fin 1) ≃ Fin 1 :=
    ⟨Prod.snd,fun i => ((),i),fun _ => rfl,fun _ => rfl⟩
  have eq (t : Unit × Fin 1) :
      IsometryEquiv.refl ℂ '' para (p t.2.val) u (p (t.2.val+1) - p t.2.val) = para 1 u v := by
    rw [(hp t.2).2,(hp t.2).1]
    exact image_id _
  simp_rw [eq]
  exact ht.reindex e

end Rotating

namespace StripDissection
variable {n k l : ℕ}

theorem of_dvd (h : StripDissection n l) (hk : 0 < k) (hd : l ∣ k) : StripDissection n k := by
  obtain ⟨t,rfl⟩ := hd
  exact h.mul (Nat.pos_of_mul_pos_left hk)

theorem square (hk : 0 < k) : StripDissection 4 k :=
  Rotating.square_one.of_dvd hk (one_dvd k)

theorem odd_axes (hn : 3 ≤ n) (ho : Odd n) (hk : 0 < k) (hd : n ∣ k) :
    StripDissection (2*n) k := (Rotating.odd hn ho).of_dvd hk hd

theorem full_axes (hn : 2 ≤ n) (hk : 0 < k) (hd : 2*n ∣ k) :
    StripDissection (2*n) k := (Rotating.full hn).of_dvd hk hd

end StripDissection
end Poly.HexStrip
