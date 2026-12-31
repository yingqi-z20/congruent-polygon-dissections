module

public import Existence.Nine.Model
public import Existence.Nine.Geo
public import Existence.Nine.PairLift

/-! Lift the first-exit bijection of fundamental triangles to the two
sets of orbit representatives in the rounding criterion. -/

@[expose] public section
noncomputable section
namespace Existence.Nine
namespace Pair
open Rounding
open scoped Classical

def Covers (A B : Set ℂ) : Prop := ∀ x ∈ D, (∑ h : H, ind A (gf h⁻¹ x)) = ind B x

theorem Covers.inside {A B : Set ℂ} (h : Covers A B) {x : ℂ}
    (hx : x ∈ D) (ha : x ∈ A) : x ∈ B := by
  have hn : 1 ≤ ∑ i : H, ind A (gf i⁻¹ x) :=
    hit (p := fun i : H => gf i⁻¹ x ∈ A) (i := 1) (by rwa [inv_one,gf_one])
  rw [h x hx,ind] at hn
  split at hn <;> first | assumption | omega

theorem Covers.get {A B : Set ℂ} (h : Covers A B) {x : ℂ}
    (hx : x ∈ D) (hb : x ∈ B) : ∃! i : H, gf i⁻¹ x ∈ A := by
  have e := h x hx
  simp only [ind,ite_eq_left hb] at e
  exact exactly_one e

/-- The index remembers the layer and the first-exit time.
Every group translate retains its own edge identity. -/
def reps (hP : Covers Wt P) (hY : Covers Y0 Y)
    (hs : ∀ x ∈ D, ind Wminus x + ind Y0 x = ind W2 x) :
    sym.Representatives (ZMod 3 × Fin 9) where
  s j := j.1
  t _ := ()
  motion := turn
  b := offset
  U := cell
  tests := cell_pw
  ends j x hx hc := by
    rw [sym_move]
    change x ∈ P ∧ gf (turn j) x + start j 0 ∈ Y
    rw [← start_eq]
    exact ⟨hP.inside hx hc.1,hY.inside ((iterate_D _ _).mpr ((seed_D _ _).mpr hx))
      (lands hs j hx hc)⟩
  out s x hx hp := by
    simp only [sym_move]
    obtain ⟨g,hw,hg⟩ := hP.get hx hp
    have hd := (gf_D g⁻¹ x).mpr hx
    obtain ⟨n,hn,hu⟩ := choose_cell (g⁻¹ • s) hd hw
    refine ⟨((g⁻¹ • s,n),g),⟨(smul_inv_smul g s).symm,hn⟩,?_⟩
    rintro ⟨⟨t,m⟩,k⟩ ⟨he,hc⟩
    have ek : k = g := hg k hc.1
    subst k
    have et : t = g⁻¹ • s := by rw [he,inv_smul_smul]
    subst t
    rw [hu m hc]
  inp t y hy ht := by
    simp only [sym_move]
    obtain ⟨g,hw,hg⟩ := hY.get hy ht
    obtain ⟨j,hj,hu⟩ := choose_origin hs ((gf_D g⁻¹ y).mpr hy) hw
    refine ⟨(j,g),⟨trivial,hj⟩,?_⟩
    rintro ⟨i,k⟩ ⟨_,hc⟩
    change back i (gf k⁻¹ y) ∈ cell i at hc
    have hb := lands hs i (back_D i ((gf_D k⁻¹ y).mpr hy)) hc
    rw [start_back] at hb
    have ek := hg k hb
    subst k
    rw [hu i hc]

theorem of_covers (hP : Covers Wt P) (hY : Covers Y0 Y)
    (hs : ∀ x ∈ D, ind Wminus x + ind Y0 x = ind W2 x) : sym.Witness :=
  .inr ⟨ZMod 3 × Fin 9,inferInstance,⟨reps hP hY hs⟩⟩

end Pair

/-- The integral-flow input of the nonagon exact balance criterion,
certified by representatives. No input from the numerical weight table. -/
theorem witness : sym.Witness :=
  Pair.of_covers (fun _ => sum_Wt) (fun _ => sum_Y0) (fun _ => split_W2)

end Existence.Nine
