module
public import Hepta.TipTests

@[expose] public section
noncomputable section
namespace Hepta.Tip
open Complex
open scoped ComplexConjugate

open Real (pi)
open Q42 Gap Mix.Play Sun


namespace World
variable {A : Chart} (W : World A) {a b : Entry} {H : List Row} {i j : ℕ} {k n : ℤ}


theorem limit {q : Site} {d : Bool} (ha : W.active a) (hi : i<3) (hq : q∈A.marks)
    (hc : Satisfies W.v (Tip.reach a i q k n d)) : False := by
  apply W.reach a.g ha.1 _ ((W.D a.g).follows _ ha.2 i hi) q hq k n
  have h₁ := (hc _ (List.getElem_mem (n:=0) (by simp [Tip.reach]))).1
  have h₂ := (hc _ (List.getElem_mem (n:=1) (by simp [Tip.reach]))).1
  have h₃ := (hc _ (List.getElem_mem (n:=2) (by simp [Tip.reach]))).1
  have h₄ := (hc _ (List.getElem_mem (n:=3) (by simp [Tip.reach]))).1
  simp only [within,angle,coord]
  cases d <;> simp [Tip.reach,line,Row.eval] at h₁ h₂ h₃ h₄
  · right;repeat' first | constructor | linarith
  left;repeat' first | constructor | linarith

variable {C : List Entry}
theorem cannot (h : W.ready C) (hb : Satisfies W.v H) {w : List SumCode}
    (t : Check) (ht : t.pass A C H w) : False := by
  cases t <;> simp only [Check.pass,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,
    decide_eq_true_eq] at ht
  case clash r s i j k =>
    rcases ht with ⟨⟨⟨⟨⟨he,ha⟩,hi⟩,hj⟩,hn⟩,hs⟩
    exact W.collide (W.useAt h r) (W.useAt h s) he ha hi hj hn (several hb hs)
  case mirror r s k n =>
    exact W.face (W.useAt h r) (W.useAt h s) ht.1.1 ht.1.2 (several hb ht.2)
  case reach r i q k n p =>
    exact W.limit (W.useAt h r) ht.1.1 ht.1.2 (several hb ht.2)
  case span r s k n =>
    exact W.long (W.useAt h r) (W.useAt h s) ht.1.1.1 (by simpa using ht.1.1.2) (by simpa using ht.1.2) (several hb ht.2)
  case edge r n =>
    exact W.short (W.useAt h r) ht.1.1 (by simpa using ht.1.2) (several hb ht.2)

theorem cut (v : Params) (r : Row) : r.ok v ∨ (contrary r).ok v := by
  by_cases h : r.ok v
  · exact .inl h
  right
  rcases r with ⟨a,b,c,d,e⟩
  cases e <;> simp [Row.ok,contrary,Row.eval] at h ⊢
  · constructor <;> linarith
  by_contra! hh
  linarith [h (by linarith)]

theorem check (t : Tip.Plan) (h : W.ready C) (hb : Satisfies W.v H) (ht : t.check A C H) :
    False := by
  induction t generalizing C H with
  | done t w => exact W.cannot h hb t ht
  | split r l f il ir =>
    rw [Plan.check,Bool.and_eq_true] at ht
    rcases cut W.v r with he|he
    · exact il h (hb.cons he) ht.1
    exact ir h (hb.cons he) ht.2
  | pick r i b l m f il im ir =>
    simp only [Plan.check,Bool.and_eq_true,decide_eq_true_eq] at ht
    rcases ht with ⟨⟨⟨hi,h₁⟩,h₂⟩,h₃⟩
    rcases W.pick (W.useAt h r) hi b with he|he|he
    · exact il (W.plus h he) hb h₁
    · exact im (W.plus h he) hb h₂
    exact ir (W.plus h he) hb h₃

include W in
theorem sound (h : Closed A) : False := by
  obtain ⟨t,ht⟩ := h
  exact W.check t W.begin_ready W.bounds ht

end World
end Hepta.Tip

