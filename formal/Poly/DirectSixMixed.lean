module

public import Poly.DirectSixWave

@[expose] public section

/-!
# The second coefficient with two opposite angular frequencies

A gap of at least three on both sides of a vanishing mode makes the
second coefficient in that mode accessible. The two adjacent corrections
cancel order one. Two more cancel the frequencies shifted by ±2 at order
two. The remaining coefficient is bilinear in the two translations.
-/

noncomputable section
namespace Poly.DirectSix.Series
open Matrix PowerSeries
variable {F : Type} [Field F] {m k p : ℕ}

def amp (r : F) (b : Fin k → ℕ) (x : Fin k → F) (s : ℕ) :=
  ∑ i, (r^s)^(b i) * x i

def mix (r : F) (b : Fin k → ℕ) (x y : Fin k → F) (s : ℕ) :=
  amp r b (fun i => x i * y i) s -
  amp r b x s / phase r b (s+1) * amp r b y (s+1) -
  amp r b y s / phase r b (s-1) * amp r b x (s-1)

def pert (r : F) (x y : Fin k → F) (j : Fin m) (i : Fin k) : F :=
  r^j.val * x i + r⁻¹^j.val * y i

def adjust (r : F) (s : ℕ) (a c d e : F) : ℕ → Fin m → F
  | 0, j => wave r s j
  | 1, j => a * wave r (s+1) j + c * wave r (s-1) j
  | _, j => d * wave r (s+2) j + e * wave r (s-2) j

theorem wave_pos (r : F) (s d : ℕ) (j : Fin m) :
    wave r (s+d) j = wave r s j * (r^j.val)^d := by
  rw [wave_add]
  unfold wave
  rw [← pow_mul r d,Nat.mul_comm d,pow_mul]

theorem wave_neg {r : F} (hr : r ≠ 0) {s d : ℕ} (hd : d ≤ s) (j : Fin m) :
    wave r (s-d) j = wave r s j * (r⁻¹^j.val)^d := by
  have hx := wave_pos r (s-d) d j
  rw [Nat.sub_add_cancel hd] at hx
  rw [inv_pow, inv_pow,hx,mul_inv_cancel_right₀ (pow_ne_zero _ (pow_ne_zero _ hr))]

variable {r : F} {b : Fin k → ℕ}

theorem resp_one (hr : r^m = 1) (hr' : r ≠ 0) (x y : Fin k → F)
    (b : Fin k → ℕ) {s : ℕ} (hs : 1 ≤ s) (a c d e : F) (j : Fin m) :
    ∑ l ∈ Finset.range (1+1), response b (pert r x y) (adjust r s a c d e) j 1 l =
      wave r s j * (r^j.val * (amp r b x s + a * phase r b (s+1)) +
        r⁻¹^j.val * (amp r b y s + c * phase r b (s-1))) := by
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,response,adjust,pert,
    amp,phase,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [wave_shift hr, wave_pos r s 1, wave_neg hr' hs]
  norm_num [Nat.factorial]
  ring

private theorem combine_rows (u v P Q A B C D x y a c d e : F) (hu : u*v = 1)
    (h2 : (2:F) ≠ 0) :
    P * Q * ((u*x+v*y)^2/2) + (a * (P*u*A) + c * (P*v*B)) * (u*x+v*y) +
      (d * (P*u^2*C) + e * (P*v^2*D)) =
    P*(u^2 * (Q*(x^2/2) + a*(A*x) + d*C) +
      v^2 * (Q*(y^2/2) + c*(B*y) + e*D) +
      (Q * (x*y) + a*(A*y) + c*(B*x))) := by
  have hh : (2:F)⁻¹*2 = 1 := inv_mul_cancel₀ h2
  simp only [div_eq_mul_inv]
  linear_combination
    (P*Q*x*y + a*P*A*y + c*P*B*x)*hu + P*Q*x*y*u*v*hh

theorem resp_two (hr : r^m = 1) (hr' : r ≠ 0) (x y : Fin k → F)
    (b : Fin k → ℕ) {s : ℕ} (hs : 2 ≤ s) (h2 : (2:F) ≠ 0)
    (a c d e : F) (j : Fin m) :
    ∑ l ∈ Finset.range (2+1), response b (pert r x y) (adjust r s a c d e) j 2 l =
      wave r s j * ((r^j.val)^2 *
        (moment r b x s 2 + a * amp r b x (s+1) + d * phase r b (s+2)) +
        (r⁻¹^j.val)^2 *
        (moment r b y s 2 + c * amp r b y (s-1) + e * phase r b (s-2)) +
        (amp r b (fun i => x i*y i) s + a * amp r b y (s+1) + c * amp r b x (s-1))) := by
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,response,adjust,pert,
    amp,phase,moment,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [wave_shift hr, wave_pos r s 1, wave_neg hr' (show 1 ≤ s by omega),
    wave_pos r s 2, wave_neg hr' hs]
  norm_num [Nat.factorial]
  rw [← inv_pow (r^j.val) 2]
  exact combine_rows (r^j.val) (r^j.val)⁻¹ _ _ _ _ _ _ _ _ _ _ _ _
    (mul_inv_cancel₀ (pow_ne_zero _ hr')) h2

variable [Fact p.Prime]
local notation "K" => ZMod p
local notation "S" => PowerSeries K

theorem mix_reaches {r : K} (hr : r^m = 1) (hr' : r ≠ 0) (h2 : (2:K) ≠ 0)
    {x y : Fin k → K} {v : Fin m → Fin k → S}
    (hv : ∀ j i, ExpTo (pert r x y j i) (v j i))
    (b : Fin k → ℕ) (s : Fin m) (hs : 2 ≤ s.val) (hp : 2 < p)
    (h0 : phase r b s = 0) (hp1 : phase r b (s.val+1) ≠ 0)
    (hm1 : phase r b (s.val-1) ≠ 0) (hp2 : phase r b (s.val+2) ≠ 0)
    (hm2 : phase r b (s.val-2) ≠ 0) :
    Reaches (indexed m b v) r s (mix r b x y s) := by
  let a := -(amp r b x s / phase r b (s.val+1))
  let c := -(amp r b y s / phase r b (s.val-1))
  let d := -((moment r b x s 2 + a * amp r b x (s.val+1)) / phase r b (s.val+2))
  let e := -((moment r b y s 2 + c * amp r b y (s.val-1)) / phase r b (s.val-2))
  refine ⟨2,input (adjust r s a c d e),fun j n hn => ?_⟩
  rw [output (n:=n) hv _ _ _ (by omega)]
  interval_cases n
  · unfold phase at h0
    simp [response,adjust,wave_shift hr,← Finset.mul_sum,h0]
  · rw [resp_one hr hr' x y b (show 1 ≤ s.val by omega)]
    simp [a,c,div_mul_cancel₀ _ hp1,div_mul_cancel₀ _ hm1]
  · rw [resp_two hr hr' x y b hs h2]
    simp only [d,e,neg_mul,div_mul_cancel₀ _ hp2,div_mul_cancel₀ _ hm2,
      add_neg_cancel,mul_zero,zero_add,ite_true]
    simp only [mix,a,c,neg_mul,sub_eq_add_neg]

/-- A new mode in a matrix already of maximal rank at zero is impossible. -/
theorem no_extra_mode [DecidableEq F] {A : Matrix (Fin m) (Fin m) (PowerSeries F)}
    {r : F} (hr : IsPrimitiveRoot r m) (u : Fin m → F)
    (hu : ∀ s, Reaches A r s (u s)) (s : Fin m) {a : F}
    (ha : Reaches A r s a) (hs : u s = 0)
    (h : (A.map (embed F)).rank ≤ (Finset.univ.filter (fun i => u i ≠ 0)).card) :
    a = 0 := by
  by_contra he
  let v := Function.update u s a
  have hv (j : Fin m) : Reaches A r j (v j) := by
    by_cases hj : j = s
    · subst j
      simpa [v] using ha
    · simpa [v,hj] using hu j
  have hi := (leading_rank hr v hv).trans h
  rw [Fintype.card_subtype] at hi
  apply hi.not_gt
  apply Finset.card_lt_card
  refine ⟨?_, fun hl => ?_⟩
  · intro i hI
    obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hI
    have his : i ≠ s := by rintro rfl; contradiction
    exact Finset.mem_filter.mpr ⟨h1, by simpa [v,his] using h2⟩
  · have hu' : s ∈ Finset.univ.filter (fun i => v i ≠ 0) := by simp [v,he]
    exact (Finset.mem_filter.mp (hl hu')).2 hs

end Poly.DirectSix.Series
