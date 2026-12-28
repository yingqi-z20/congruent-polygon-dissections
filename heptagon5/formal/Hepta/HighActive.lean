module
public import Hepta.HighSpectrum

@[expose] public section
noncomputable section
namespace Hepta.Mirror.Hub
open Complex Jet
open scoped ComplexConjugate

open Gr Finset
variable (M : Hub) {j k : ℕ}

variable {u w y : ℕ → Duo} {T : Submodule ℂ (Profile M.F.m)}

theorem live (hv : M.D.Strand u w y) (hn : u j ≠ 0) : M.F.D.Sing j :=
  M.sing.mp <|
  (M.D.sing_base _).mpr (by_contra fun h => hn (hv.absent M.axis h))

theorem vanish (hv : M.D.Strand u w y) (he : u j false = 0) : u j = 0 := by
  by_contra hn
  have hb : (M.D.base j).b ≠ 0 := by rw [M.D.plain_panel];exact M.pivot (M.live hv hn)
  have hw := hv.resolved M.axis hb
  rw [Diagram.amplitude,he,zero_div,zero_smul] at hw
  exact hn hw

theorem focus (hv : M.D.Strand u w y) (h : ∀ i ∈ M.F.exceptions, u i.val false=0) :
    M.F.focused u := by
  intro j hn
  let i : Fin M.F.m := ⟨j%M.F.m,Nat.mod_lt j M.F.mpos⟩
  have e : u j = u i.val := (Function.Periodic.map_mod_nat hv.periodic j).symm
  rw [e]
  by_contra ht
  apply ht
  apply M.vanish hv
  apply h i
  apply M.F.exceptional.mpr
  refine ⟨M.live hv ht,fun ha => hn ?_⟩
  have hh := M.F.agree_at ha (M.F.hm.trans (dvd_mul_right M.F.m (j/M.F.m)))
  change M.F.D.agrees (j%M.F.m+M.F.m*(j/M.F.m)) at hh
  rwa [Nat.mod_add_div] at hh

structure Signal (T : Submodule ℂ (Profile M.F.m)) (j : ℕ) : Prop where
  triangle : M.F.D.agrees j
  solution : ∃ f v r, M.D.Strand (fun i => pick i f) (fun i => pick i v) (fun i => pick i r) ∧
    M.F.focused (fun i => pick i f) ∧ pick j f false ≠ 0 ∧ f ∈ T ∧ v ∈ T ∧ r ∈ T

open scoped Classical in
def signals (T : Submodule ℂ (Profile M.F.m)) :=
  (univ : Finset (Fin M.F.m)).filter fun i => M.Signal T i.val

theorem mem_signals {i : Fin M.F.m} : i ∈ M.signals T ↔ M.Signal T i.val := by
  classical
  simp [signals]

theorem floor : 24 ≤ 4*groups M.F.m := by
  have he : 36 ≤ M.F.m.totient := by
    by_contra! hn
    have hh := M.F.large_not84 M.high
    rcases IndexBound.up_to_36 M.F.mpos hn.le M.F.dvd21 M.F.large with h|h|h
    · rw [h] at hn; exact (by decide : ¬ Nat.totient 63 < 36) hn
    · exact hh h
    rw [h] at hn; exact (by decide : ¬ Nat.totient 126 < 36) hn
  rw [groups_eq (show 7 ∣ M.F.m from M.F.L.seven_dvd_order)] at he
  omega

theorem signal_count (ht : M.D.contains M.L T) : 12 ≤ (M.signals T).card := by
  classical
  let I := M.F.exceptions ∪ M.signals T
  obtain ⟨S,hs,he⟩ := M.D.inherit_space M.realizes M.F.L.seven_dvd_order ht
  let b (i : ↥I) := (LinearMap.proj false : Duo →ₗ[ℂ] ℂ).comp
    ((pick (m:=M.F.m) i.val.val).comp S.subtype)
  let B := LinearMap.pi b
  have hi : Function.Injective B := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    obtain ⟨v,r,hv,hf,hv',hr⟩ := he _ x.property
    have hc := M.focus hv (fun i hh => congrFun hx ⟨i,mem_union.mpr (.inl hh)⟩)
    refine Subtype.ext (pick_separate x.val (fun i => M.vanish hv ?_))
    by_contra hn
    have ha : M.F.D.agrees i.val := by_contra fun h => hn (by
      have he' : pick i.val x.val=0 := hc _ h
      rw [he',Pi.zero_apply])
    have hh : M.Signal T i.val := ⟨ha,x.val,v,r,hv,hc,hn,hf,hv',hr⟩
    exact hn (congrFun hx ⟨i,mem_union.mpr (.inr (M.mem_signals.mpr hh))⟩)
  have hh := LinearMap.finrank_le_finrank_of_injective hi
  rw [Module.finrank_pi,Fintype.card_coe] at hh
  have hb := (M.floor.trans hs).trans (hh.trans (card_union_le _ _))
  have := M.F.exceptions_size
  omega

end Hepta.Mirror.Hub

