module

public import Poly.RotationObstruction

@[expose] public section

/-! An intercept recurrence in an abelian group. Quotienting the angular
records by the allowable isolated contacts makes their contribution zero.
Keep the horizontal boundary jump as a separate integer. -/

noncomputable section
namespace Poly.Rotation
open TriAxis

section
variable {M : Type*} [AddCommGroup M] {u v : M} {d t : ℝ}

def target (u v : M) (x : ℝ) := if x = 0 then u else if x = 1 then -v else 0

def boundary (F G : ℝ → M) (d x : ℝ) := F x + G x + (F (x-d) + G (x-d))

structure Separated (u v : M) : Prop where
  apart : v ∉ AddSubgroup.zmultiples u
  odd : ∀ x, x+x ≠ u

def Short (F : ℝ → M) : Prop := ∀ x, x < 0 ∨ 1 ≤ x → F x = 0

/-- With all other shifts positive, a left-to-right recurrence expresses
every entry before the right endpoint as a multiple of the left endpoint. -/
private theorem recurrence (h : Separated u v) {F : ℝ → M} (hf : Short F)
    (hd : 0 < d) (he : ∀ x, (∀ y, y ≤ x-d → F y ∈ AddSubgroup.zmultiples u) →
      target u v x - F x ∈ AddSubgroup.zmultiples u) : False := by
  let L := AddSubgroup.zmultiples u
  have hstep (n : ℕ) : ∀ x, x < n*d → x < 1 → F x ∈ L := by
    induction n with
    | zero =>
      intro x hx _
      rw [hf x (.inl (by simpa using hx))]
      exact L.zero_mem
    | succ n ih =>
      intro x hx hx'
      have hx₁ : target u v x ∈ L := by
        by_cases hz : x = 0
        · rw [target,ite_eq_left hz]
          exact AddSubgroup.mem_zmultiples _
        rw [target,ite_eq_right hz,ite_eq_right hx'.ne]
        exact L.zero_mem
      have hx₂ := he x (fun y hy => ih y (by
        rw [Nat.cast_succ,add_mul,one_mul] at hx
        linarith) (by linarith))
      simpa using L.sub_mem hx₁ hx₂
  obtain ⟨n,hn⟩ := exists_nat_gt (1/d)
  have hb := (div_lt_iff₀ hd).mp hn
  have H := he 1 (fun y hy => hstep n y (by linarith) (by linarith))
  rw [hf 1 (.inr le_rfl),sub_zero,target,ite_eq_right one_ne_zero,ite_eq_left rfl] at H
  exact h.apart (by simpa using L.neg_mem H)

theorem Separated.four (h : Separated u v) {F G : ℝ → M} (hf : Short F) (hg : Short G)
    (hd : 0 < d) (he : ∀ x, boundary F G d x = target u v x) : False := by
  apply recurrence (F := F+G) h (fun x hx => by simp [hf x hx,hg x hx]) hd
  intro x ih
  rw [← he,boundary,Pi.add_apply,add_sub_cancel_left]
  exact ih _ le_rfl

private theorem five_aux (h : Separated u v) {F G : ℝ → M} (hf : Short F) (hg : Short G)
    (ht : 0 < t) (ht' : t < d) (hh : d ≤ t+t)
    (he : ∀ x, boundary F G d x + F (x-t) = target u v x)
    (he' : ∀ x, boundary F G d x + G (x-(d-t)) = target u v x) : False := by
  have hs (x) : G x = F (x-(t+t-d)) := by
    have heq := add_left_cancel ((he' (x+(d-t))).trans (he (x+(d-t))).symm)
    rwa [add_sub_cancel_right,show x+(d-t)-t = x-(t+t-d) by ring] at heq
  rcases hh.eq_or_lt with ht₀ | ht₀
  · apply h.odd (F 0)
    have h0 := he 0
    have hh' : G 0 = F 0 := by rw [hs,← ht₀,sub_self,sub_zero]
    rwa [boundary,hh',hf _ (.inl (by linarith : 0-d < 0)),hg _ (.inl (by linarith : 0-d < 0)),
      hf _ (.inl (by linarith : 0-t < 0)),add_zero,add_zero,add_zero,target,ite_eq_left rfl] at h0
  apply recurrence h hf (sub_pos.mpr ht₀)
  intro x ih
  rw [← he,boundary,hs,hs,add_assoc (F x),add_assoc (F x),add_sub_cancel_left]
  apply AddSubgroup.add_mem
  · apply AddSubgroup.add_mem
    · exact ih _ le_rfl
    apply AddSubgroup.add_mem
    · exact ih _ (by linarith)
    exact ih _ (by linarith)
  exact ih _ (by linarith)

theorem Separated.five (h : Separated u v) {F G : ℝ → M} (hf : Short F) (hg : Short G)
    (ht : 0 < t) (ht' : t < d)
    (he : ∀ x, boundary F G d x + F (x-t) = target u v x)
    (he' : ∀ x, boundary F G d x + G (x-(d-t)) = target u v x) : False := by
  rcases le_total d (t+t) with hh | hh
  · exact five_aux h hf hg ht ht' hh he he'
  have hb (x) : boundary G F d x = boundary F G d x := by unfold boundary; abel
  apply five_aux h hg hf (sub_pos.mpr ht') (by linarith : d-t < d) (by linarith)
  · intro x; rw [hb,he']
  intro x; rw [hb,sub_sub_cancel,he]

end

namespace Angular
variable {a b : ℝ} {A B : Series}

abbrev Packet (a : ℝ) (A B : Series) := (Series ⧸ contacts a A B) × ℤ

def pack (a : ℝ) (A B : Series) : Series × ℤ →+ Packet a A B :=
  (QuotientAddGroup.mk' (contacts a A B)).prodMap (AddMonoidHom.id _)

def label (a : ℝ) (A B : Series) (t : ℝ) := pack a A B (Y t,1)

theorem separated (ha : 0 < a) (hb : a < b) (hd : A+B = Y b-1)
    (hR : B = -Y b*rev A) (hA : mass A = 0) :
    Separated (label a A B b) (label a A B a) := by
  constructor
  · rw [AddSubgroup.mem_zmultiples_iff]
    rintro ⟨m,hm⟩
    have he : m • (1:ℤ) = 1 := congrArg Prod.snd hm
    have he' : m = 1 := by simpa using he
    rw [he',one_zsmul] at hm
    have hm' : (QuotientAddGroup.mk' (contacts a A B)) (Y b-Y a) = 0 :=
      (map_sub _ _ _).trans (sub_eq_zero.mpr (congrArg Prod.fst hm))
    exact obstruction ha hb hd hR hA ((QuotientAddGroup.eq_zero_iff _).mp hm')
  intro x hx
  have he : x.2 + x.2 = 1 := congrArg Prod.snd hx
  omega

def reverse (s : ℝ) : Series →+ Series where
  toFun f := -Y s*rev f
  map_zero' := by simp
  map_add' := by intros; rw [map_add,mul_add]

theorem reverse_sum (hR : B = -Y b*rev A) (U V : Series) :
    reverse (a+b) (U*A+V*B) = Y a*rev V*A + Y a*rev U*B := by
  have hR' : A = -Y b * rev B := by
    rw [hR,map_mul,map_neg,rev_Y,rev_rev]
    simp [← mul_assoc,Y_mul]
  change -Y (a+b) * rev _ = _
  rw [← Y_mul,map_add,map_mul,map_mul]
  conv_rhs =>
    lhs; rhs; rw [hR']
  conv_rhs =>
    rhs; rhs; rw [hR]
  ring

def reflect (a : ℝ) (hR : B = -Y b*rev A) : Packet a A B →+ Packet a A B :=
  let G := contacts a A B
  let f := (QuotientAddGroup.mk' G).comp (reverse (a+b))
  let φ := QuotientAddGroup.lift G f (by
    rintro _ ⟨U,V,hU,hV,rfl⟩
    change (QuotientAddGroup.mk' G) (reverse (a+b) (U*A+V*B)) = 0
    rw [reverse_sum hR]
    exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨_,_,hV.reflect,hU.reflect,rfl⟩)
  φ.prodMap (-(AddMonoidHom.id _))

theorem reflect_pack (a : ℝ) (hR : B = -Y b*rev A) (P : Series) (m : ℤ) :
    reflect a hR (pack a A B (P,m)) = pack a A B (reverse (a+b) P,-m) := rfl

theorem reflect_label (a : ℝ) (hR : B = -Y b*rev A) (t : ℝ) :
    reflect a hR (label a A B t) = -label a A B (a+b-t) := by
  rw [label,label,reflect_pack,← map_neg]
  apply congrArg
  apply Prod.ext
  · change -Y _ * rev (Y t) = -Y _
    rw [rev_Y,neg_mul,Y_mul,sub_eq_add_neg]
  rfl

theorem reflect_target (a : ℝ) (hR : B = -Y b*rev A) (x : ℝ) :
    reflect a hR (target (label a A B b) (label a A B a) (1-x)) =
      target (label a A B b) (label a A B a) x := by
  by_cases h0 : x = 0
  · simp [h0,target,reflect_label]
  by_cases h1 : x = 1
  · simp [h1,target,reflect_label]
  simp [target,h0,h1,sub_ne_zero.mpr (Ne.symm h1)]

end Angular
end Poly.Rotation
