module

public import Poly.HexStripSigns

@[expose] public section

/-! Signed products along one trace and its sweep, modulo central
involutions. Inverting the path reverses the order of its legs. -/

noncomputable section
namespace Poly.HexStrip.Rows
variable {G : Type} [Group G]

private theorem swap_symm {x y z : G} (hz : z*z = 1) (h : x*y = z*(y*x)) :
    y*x = z*(x*y) := by rw [h,← mul_assoc,hz,one_mul]

private theorem swap_inv_right {x y z : G} (hc : ∀ a, Commute z a) (hz : z*z = 1)
    (h : x*y = z*(y*x)) : x*y⁻¹ = z*(y⁻¹*x) := by
  rw [mul_inv_eq_iff_eq_mul,mul_assoc,mul_assoc,h,← mul_assoc y⁻¹ z,(hc _).eq.symm,
    mul_assoc z y⁻¹,inv_mul_cancel_left,← mul_assoc,hz,one_mul]

private theorem swap_odd {x y z : G} (hc : ∀ a, Commute z a) (hz : z*z = 1)
    (h : x*y = z*(y*x)) {n : ℕ} (hn : Odd n) : x^n*y = z*(y*x^n) := by
  have he : Commute (x^2) y := by
    change x^2*y = y*x^2
    rw [pow_two,mul_assoc,h,← mul_assoc x z,(hc _).eq.symm,mul_assoc,← mul_assoc x y,h]
    simp [← mul_assoc,hz]
  obtain ⟨t,rfl⟩ := hn
  rw [pow_succ,pow_mul,mul_assoc,h,← mul_assoc _ z,
    (hc _).eq.symm,mul_assoc,← mul_assoc _ y,(he.pow_left t).eq,mul_assoc]

namespace OddData
variable {k m : ℕ} {R : Rows 4 k m} {D : R.PerpData} (O : OddData D)

def leg (g : Dir → G) (s : Fin k) (l : Fin m) : G :=
  (g (R.A.V (s,l))) ^ (R.sense s * turnSign (R.axis s) (R.A.V (s,l)) * (O.a l : ℤ))

private theorem word_step (g : Dir → G) (s : Fin k) (l : Fin m) :
    stepWord g (R.axis s) (R.flip s) (R.offset l) =
      g (R.A.V (s,l)) ^ turnSign (R.axis s) (R.A.V (s,l)) := by
  have h (i j : Dir) (hij : i ≠ j) : i.val+(j-i).val < 4 ↔ i < j :=
    (show ∀ i j : Dir, i ≠ j → (i.val+(j-i).val < 4 ↔ i < j) by decide) i j hij
  simp only [stepWord,← R.hv s l,add_sub_cancel,h _ _ (R.leg_ne s l),turnSign]
  split <;> simp

private theorem word_prod (g : Dir → G) (s : Fin k) (f : G → G) :
    (O.word.map (fun c => f (stepWord g (R.axis s) (R.flip s) c))).prod =
      ((List.finRange m).map fun l =>
        f (g (R.A.V (s,l)) ^ turnSign (R.axis s) (R.A.V (s,l))) ^ O.a l).prod := by
  rw [word,List.map_flatMap]
  generalize List.finRange m = t
  induction t with
  | nil => rfl
  | cons l t ih =>
    rw [List.flatMap_cons,List.prod_append,ih,List.map_cons,List.prod_cons,List.map_replicate,
      List.prod_replicate,word_step]

theorem commute (g z : Dir → G) (h : Relations g z O.word) (s : Fin k) :
    let W := (g (R.axis s)) ^ (R.orient s * (D.H:ℤ))
    let P := ((List.finRange m).map (O.leg g s)).prod
    W * P = z (R.axis s) * (P * W) := by
  let i := R.axis s
  let P := ((List.finRange m).map (O.leg g s)).prod
  have hs (b) : g i * pathWord g O.word i (R.flip s) b =
      z i * (pathWord g O.word i (R.flip s) b * g i) := by
    rw [h.swap,mul_assoc]
  have eleg : O.leg g s = fun l => (g (R.A.V (s,l))) ^
      (R.sense s * turnSign (R.axis s) (R.A.V (s,l)) * (O.a l : ℤ)) := rfl
  have hp : g i * P = z i * (P * g i) := by
    rcases R.sense_cases s with e|e
    · have eq : pathWord g O.word i (R.flip s) false = P := by
        simpa only [pathWord,i,Bool.false_eq_true,↓reduceIte,P,eleg,e,one_mul,zpow_mul,
          zpow_natCast,id_eq] using O.word_prod g s id
      exact eq ▸ hs false
    · have eq : (pathWord g O.word i (R.flip s) true)⁻¹ = P := by
        simp only [pathWord,↓reduceIte,List.map_reverse,List.prod_reverse_noncomm,
          List.map_map,inv_inv]
        simpa only [i,P,eleg,e,neg_one_mul,zpow_mul,zpow_neg,zpow_natCast,Function.comp_def] using
          O.word_prod g s (fun x => x⁻¹)
      exact eq ▸ swap_inv_right (h.central i) (h.invol i) (hs true)
  have hn := swap_odd (h.central i) (h.invol i) hp O.hwOdd
  dsimp only
  rcases R.orient_cases s with e|e
  · rw [e,one_mul,zpow_natCast]
    exact hn
  · rw [e,neg_one_mul,zpow_neg,zpow_natCast]
    exact swap_symm (h.invol i)
      (swap_inv_right (h.central i) (h.invol i) (swap_symm (h.invol i) hn))

end OddData
end Poly.HexStrip.Rows
