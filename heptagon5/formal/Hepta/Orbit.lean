module
public import Hepta.Transpose
public import Hepta.VertexSpan

@[expose] public section
noncomputable section
namespace Hepta
open Function Finset

def translateView (x : Circle) (v : View) : View := (v.1,v.2/x)

def turnMass (x : Circle) : Mass →+* Mass :=
  AddMonoidAlgebra.mapDomainRingHom ℤ (AddMonoidHom.mulLeft (x:ℂ))

theorem turnMass_injective (x : Circle) : Injective (turnMass x) :=
  AddMonoidAlgebra.mapDomain_injective (mul_right_injective₀ (Circle.coe_ne_zero x))

@[simp] theorem turnMass_X (x : Circle) (z : ℂ) :
    turnMass x (X z) = X (x*z) := by
  simp [turnMass,X,AddMonoidAlgebra.mapDomainRingHom_apply,AddMonoidAlgebra.mapDomain_single]

theorem Placement.translate_perm (a : Placement) (x : Circle) (v : View) :
    a.perm (translateView x v) = translateView x (a.perm v) := by
  rcases v with ⟨_|_,y⟩ <;> rcases a with ⟨_|_,u,t⟩ <;>
    simp [perm,translateView,follow,Equiv.prodShear,div_mul_eq_mul_div]

theorem Placement.translate_vec (a : Placement) (x : Circle) (v : View) :
    (x:ℂ) * a.vec (translateView x v) = a.vec v := by
  simp only [vec, translateView,vect,Circle.coe_div,← mul_assoc]
  rw [mul_div_cancel₀ _ (Circle.coe_ne_zero _)]
  rfl

namespace Orbit

def level (m : ℕ) (x : Circle) (v : View) := v.2 ^ m = x ^ m

theorem level_iff (m : ℕ) (x : Circle) (v : View) :
    level m x v ↔ ModFive.band m (translateView x v) := by
  rw [ModFive.band,translateView,← Circle.coe_pow,div_pow]
  rw [← Circle.coe_one, Circle.coe_inj, div_eq_one]
  rfl

theorem stable {m : ℕ} {a : Placement} (h : a.u ^ m = 1) (x : Circle) (v : View) :
    level m x (a.perm v) ↔ level m x v := by
  rw [level_iff,← Placement.translate_perm,ModFive.perm_band h,← level_iff]

theorem finite_level {m : ℕ} (hm : 0 < m) (x : Circle) : {v | level m x v}.Finite := by
  have h := (hit_count hm (root_primitive hm) (fun _ => 0)).1
  have hf : HasFiniteSupport (fun y : Circle => weight (hit m ((y/x:Circle):ℂ) 0)) :=
    HasFiniteSupport.comp_of_injective (f := fun y : Circle => weight (hit m y 0))
      (g := Equiv.divRight x) (Equiv.divRight x).injective h
  apply (Set.finite_univ.prod hf).subset
  intro v hv
  have he : ((v.2/x:Circle):ℂ)^m = 1 := (level_iff ..).mp hv
  refine ⟨Set.mem_univ _,?_⟩
  change weight (hit m ((v.2/x:Circle):ℂ) 0) ≠ 0
  rw [Circle.coe_div] at he
  simp [hit,he]

abbrev dual (g : Fin 5 → Placement) (w : View → Mass) :=
  Left (fun i => (g i).perm) (fun i => (g i).vec) w

variable {L : Layout 7} {g : Fin 5 → Placement} {m : ℕ} {w : View → Mass}

theorem left_on_level (hg : L.realizes g) (hm : 0 < m) (hu : ∀ i, (g i).u ^ m = 1) :
    ∃ x w, dual g w ∧ ∀ v, w v ≠ 0 → level m x v := by
  obtain ⟨F,hF⟩ := L.shifted_kernel hg
  obtain ⟨v,hv⟩ := Function.ne_iff.mp hF.live
  exact ⟨v.2,hF.on_finite_fiber (level m v.2) (finite_level hm v.2)
    (fun i => stable (hu i) _) (y₀ := v) rfl hv⟩

theorem minor_column (hg : L.realizes g) :
    ∃ F, ∀ v, act (fun i => (g i).perm) (fun i => (g i).vec) F v =
        minor (root 7) 0 * ModFive.plus v := by
  refine ⟨fun v => opp (root 7) 1 * L.boundary 0 v - opp (root 7) 0 * L.boundary 1 v,
    fun v => ?_⟩
  rw [act_sub,L.equation hg,L.equation hg]
  simp only [minor,ModFive.plus, zero_add]
  ring

theorem symmetric_sum (hg : L.realizes g) (hw : dual g w) (x : Circle) :
    (∑ᶠ v, w v * turnMass x (ModFive.plus (translateView x v))) = 0 := by
  obtain ⟨F, he⟩ := minor_column hg
  let G := fun v => turnMass x (F (translateView x v))
  have h (v) : act (fun i => (g i).perm) (fun i => (g i).vec) G v =
      turnMass x (minor (root 7) 0) * turnMass x (ModFive.plus (translateView x v)) := by
    rw [← map_mul, ← he]
    simp only [act, G,map_sum,map_mul,turnMass_X,Placement.translate_perm,Placement.translate_vec]
  have hm := (minor_primitive (by decide : 5 ≤ 7) (by decide) (root_primitive (by decide))).1
  have hn : turnMass x (minor (root 7) 0) ≠ 0 :=
    fun e => hm (turnMass_injective x (e.trans (map_zero _).symm))
  apply (mul_eq_zero.mp _).resolve_left hn
  have hd := left_dot hw G
  simp_rw [h,mul_left_comm (w _) (turnMass x (minor (root 7) 0))] at hd
  rw [← mul_finsum] at hd
  exact hd

theorem antisym (hg : L.realizes g) (hw : dual g w) (h7 : ¬7 ∣ m) {x : Circle}
    (hs : ∀ v, w v ≠ 0 → level m x v) (y : Circle) :
    w (false,y) + w (true,y) = 0 := by
  classical
  have hc := (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 7)).mpr h7
  by_cases hy : y ^ m = x ^ m
  · let T := fun v => w v * turnMass y (ModFive.plus (translateView y v))
    let S : Finset View := {(false,y),(true,y)}
    have ht : support T ⊆ (↑S : Set View) := by
      intro v hv
      have hp : (v.2:ℂ) ^ m = (y:ℂ) ^ m := by
        rw [← Circle.coe_pow,← Circle.coe_pow,hy,show v.2 ^ m = _ from hs v (fun e => hv (by simp [T,e]))]
      have he : ((v.2/y:Circle):ℂ)^7 = 1 := by
        by_contra hn
        rw [Circle.coe_div] at hn
        exact hv (by simp [T,ModFive.plus,translateView,hit,hn])
      have hd : ((v.2/y:Circle):ℂ) ^ Nat.gcd 7 m = 1 :=
        pow_gcd_eq_one.mpr ⟨he,by rw [Circle.coe_div,div_pow,hp,div_self
          (pow_ne_zero _ (Circle.coe_ne_zero y))]⟩
      rw [hc.gcd_eq_one,pow_one,← Circle.coe_one,Circle.coe_inj,div_eq_one] at hd
      rcases v with ⟨_|_,z⟩ <;> change z = y at hd <;> simp [S,hd]
    have ha : (∑ᶠ v, T v) = 0 := symmetric_sum hg hw y
    rw [finsum_eq_sum_of_support_subset T ht] at ha
    simpa [S,T,ModFive.plus,translateView,hit] using ha
  · have hz (b : Bool) : w (b,y) = 0 := by_contra (fun e => hy (hs (b,y) e))
    simp [hz]

end Orbit
end Hepta
