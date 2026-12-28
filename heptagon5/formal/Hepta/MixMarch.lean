module
public import Hepta.MixReach

@[expose] public section
noncomputable section
namespace Hepta.Mix
open Complex
open scoped ComplexConjugate

open Real (pi)
open Q42 Gap

namespace Line
variable {a b l r : ℝ} (D : Line a b)

theorem push (ha : 0<a) (hb : 0<b) (h : D.Lone) (hv : D.Void l r)
    (hr : a+b<r) {s : ℝ} (hs : s≤0) (hl : -l<s-2*a) (hp : 0<s+2*b) (hn : D.N s=1) :
    r≤s+2*b ∧ D.N (s-a)=1 := by
  have h₁ := hv (s-2*a) hl (by linarith) (by linarith)
  have h₂ := hv (s+b-a) (by linarith) (by linarith) (by
    intro he
    have ht : s=a-b := by linarith
    rw [ht,h.2] at hn
    contradiction)
  have h₃ := ((D.partner hn).resolve_left h₁).resolve_left h₂
  have h₄ := (D.threeN hn).2.1
  rw [D.left,show s-a-a=s-2*a by ring,show s-a+b=s+b-a by ring] at h₄
  exact ⟨le_of_not_gt fun hx => hv _ (by linarith) hx hp.ne' h₃,by omega⟩

theorem march (ha : 0<a) (hb : 0<b) (hab : a≤b) (h : D.Lone) (hv : D.Void l r)
    (hl : a+b<l) (hr : a+b<r) (hg : 3*(a+b)<l+r) : False := by
  have h₀ : D.N 0=1 := by
    have hw := (D.threeP h.1).1
    rw [D.left,zero_sub,zero_add] at hw
    have hu := hv (-a) (by linarith) (by linarith) (by linarith)
    have ht := hv b (by linarith) (by linarith) hb.ne'
    omega
  have all (n : ℕ) :
      r≤ -(n:ℝ)*a+2*b ∧ D.N (-(n:ℝ)*a-a)=1 := by
    induction n with
    | zero =>
      rw [Nat.cast_zero,neg_zero,zero_mul]
      exact D.push ha hb h hv hr le_rfl (by linarith) (by linarith) h₀
    | succ n ih =>
      rw [Nat.cast_succ,show -((n:ℝ)+1)*a= -(n:ℝ)*a-a by ring]
      apply D.push ha hb h hv hr _ _ _ ih.2
      · have : (0:ℝ)≤(n:ℝ)*a := by positivity
        linarith
      · linarith [ih.1]
      linarith [ih.1]
  obtain ⟨n,hn⟩ := exists_nat_gt ((2*b-r)/a)
  have he := (div_lt_iff₀ ha).mp hn
  linarith [(all n).1]

theorem local_gap (ha : 0<a) (hb : 0<b) (h : D.Lone) (hv : D.Void l r)
    (hl : 0<l) (hr : 0<r) : l+r≤3*(a+b) := by
  by_contra! hg
  have h₁ := D.reach ha hb h hl hg hv
  have h₂ := D.rev.reach hb ha h.flip hr (by linarith) hv.flip
  rcases le_total a b with h₀|h₀
  · exact D.march ha hb h₀ h hv (by linarith) (by linarith) hg
  exact D.rev.march hb ha h₀ h.flip hv.flip (by linarith) (by linarith) (by linarith)

end Line
end Hepta.Mix

