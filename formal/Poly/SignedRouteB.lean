module

public import Poly.SignedRouteBRoots

@[expose] public section

/-! Local two-edge paths on the layered graph. A short change of
source layer before and after a chord gives a six-edge path at layer 0. -/

noncomputable section
namespace Poly.Signed.Flow.Graph
open Set Hepta Complex

namespace SmallSteps

variable {n p q h : ℕ} {t ρ : ℝ} {G : Graph n p q}

theorem residue_idx {m : ℕ} [NeZero m] (G : Graph n p q) (hd : m ∣ n) {i j : ℕ}
    (he : i ≡ j [MOD m]) :
    residue (p := m) (idx G i) = residue (idx G j) := by
  apply Fin.ext
  simp only [residue, idx, Nat.mod_mod_of_dvd _ hd]
  exact he

variable [NeZero p] [NeZero q]

theorem pair (hSafe : G.Safe ρ) {i j : ℕ} (hd : i ≡ j [MOD q]) {x y : ℂ}
    (hx : ‖x‖ ≤ 10*ρ) (hy : ‖y‖ ≤ 10*ρ) (he : x + v G i = y + v G j) :
    G.Walk {0} 2 (x,G.src (idx G i)) (y,G.src (idx G j)) := by
  have h := (Walk.nil _).snoc (Edge.forward (G := G) (K := {0}) (idx G i) x
    (by rintro _ rfl; simpa using hSafe x hx (idx G i)))
  unfold v at he
  rw [he, dst, residue_idx G G.hq hd] at h
  exact h.snoc (.backward (idx G j) y
    (by rintro _ rfl; simpa using hSafe y hy (idx G j)))

/-- The displacement for changing the source layer is independent of the starting point. -/
def Toggle (G : Graph n p q) (ρ : ℝ) : Prop :=
  ∀ c : Fin p, ∃ d : ℂ, ‖d‖ ≤ ρ/100 ∧
    ∀ x : ℂ, ‖x‖ ≤ 8*ρ → G.Walk {0} 2 (x,.inl 0) (x+d,.inl c)

theorem toggle (hSafe : G.Safe ρ) (hc : Nat.Coprime p q) (hs : G.s = (t:ℂ))
    (ht : 0 < t) (hr : 0 < ρ) (hd : h ∣ n) (hpq : p*q ∣ n/h)
    (hh : t * Hepta.step h ≤ ρ/100) : Toggle G ρ := by
  intro c
  let r := Nat.chineseRemainder hc c.val 0
  have hn : 0 < n := by have := G.hn; omega
  have hr' : r.val < p*q :=
    Nat.chineseRemainder_lt_mul hc c.val 0 (NeZero.ne _) (NeZero.ne _)
  have hb : r.val ≤ n/h :=
    hr'.le.trans (Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd hn hd) (Nat.pos_of_dvd_of_pos hd hn)) hpq)
  have hd' := close G hs ht hd hh hb
  refine ⟨v G 0 - v G r.val, hd', fun x hx => ?_⟩
  have hy : ‖x + (v G 0 - v G r.val)‖ ≤ 10*ρ :=
    (norm_add_le _ _).trans (by linarith)
  have hw := pair hSafe r.property.2.symm (x := x) (by linarith) hy (by abel)
  have h0 : residue (p := p) (idx G 0) = 0 := by
    apply Fin.ext
    simp [residue,idx]
  have hr0 : residue (p := p) (idx G r.val) = c := by
    apply Fin.ext
    simp only [residue,idx,Nat.mod_mod_of_dvd _ G.hp]
    exact Eq.trans r.property.1 (Nat.mod_eq_of_lt c.isLt)
  rwa [src, src, h0, hr0] at hw

theorem switch (hT : Toggle G ρ) (hr : 0 < ρ) (x : ℂ) (hx : ‖x‖ ≤ ρ) (c : Fin p) :
    ∃ (y : ℂ) (l : ℕ), ‖y‖ ≤ 2*ρ ∧ l ≤ 2 ∧ G.Walk {0} l (x,.inl c) (y,.inl 0) := by
  obtain ⟨d,hd,H⟩ := hT c
  have hy : ‖x-d‖ ≤ 2*ρ := (norm_sub_le _ _).trans (by linarith)
  refine ⟨x-d,2,hy,le_rfl,?_⟩
  simpa only [sub_add_cancel] using (H (x-d) (by linarith)).symm

theorem local_chord (hSafe : G.Safe ρ) (hT : Toggle G ρ) (hr : 0 < ρ)
    {s : ℕ} (hpq : p*q ∣ s) (i : ℕ) (hδ : ‖chord G s i‖ ≤ ρ/100) :
    G.localMove ρ (chord G s i) := by
  refine ⟨hδ, fun x hx => ⟨6,le_rfl,?_⟩⟩
  obtain ⟨d,hd,H⟩ := hT (residue (idx G i))
  have hh (m : ℕ) (hm : m ∣ p*q) : i ≡ i+s [MOD m] := by
    change i % m = (i+s) % m
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd (hm.trans hpq), Nat.add_zero, Nat.mod_mod]
  have hy : ‖x + chord G s i‖ ≤ 8*ρ := (norm_add_le _ _).trans (by linarith)
  have hx' : ‖x+d‖ ≤ 10*ρ := (norm_add_le _ _).trans (by linarith)
  have hy' : ‖x + chord G s i + d‖ ≤ 10*ρ := (norm_add_le _ _).trans (by linarith)
  have hm := pair hSafe (hh q (Nat.dvd_mul_left _ _)) hx' hy' (by unfold chord; abel)
  rw [src, src, ← residue_idx G G.hp (hh p (Nat.dvd_mul_right _ _))] at hm
  exact ((H x (by linarith)).append hm).append (H _ hy).symm

theorem word (G : Graph n p q) (hd : h ∣ n) (hh : 6 ∣ h)
    (ha : ∀ i, G.localMove ρ (chord G (n/h) i)) (i : Fin n) :
    ∃ w : List ℂ, w.length ≤ h ∧ (∀ d ∈ w, G.localMove ρ d) ∧ w.sum = G.step i := by
  have hb (k j : ℕ) : (arc G (n/h) j k).length = k ∧
      ∀ d ∈ arc G (n/h) j k, G.localMove ρ d := by
    induction k generalizing j with
    | zero => simp [arc]
    | succ k ih =>
      obtain ⟨hl,hm⟩ := ih (j+n/h)
      rw [arc,List.length_cons,hl]
      refine ⟨rfl,?_⟩
      intro d hd
      rcases List.mem_cons.mp hd with rfl|hd
      · exact ha _
      · exact hm d hd
  obtain ⟨hl,hm⟩ := hb (h/6) (i.val + h/6*(n/h))
  exact ⟨_,hl.le.trans (Nat.div_le_self _ _),hm,arc_word G hd hh i⟩

end SmallSteps

open SmallSteps in
theorem small_routes (p q : ℕ) [NeZero p] [NeZero q] (hc : Nat.Coprime p q)
    {t ρ : ℝ} (ht : 0 < t) (hr : 0 < ρ) :
    ∃ H : ℕ, ∀ h : ℕ, H ≤ h → 12 ∣ h → ∀ {n : ℕ} [NeZero n] (G : Graph n p q),
      G.s = (t:ℂ) → p*q*h ∣ n → G.Safe ρ → G.Small ρ t h := by
  obtain ⟨H,hH⟩ := threshold ht hr
  refine ⟨H,?_⟩
  intro h hh h12 n _ G hs hdiv hSafe
  have hd : h ∣ n := (Nat.dvd_mul_left _ _).trans hdiv
  have hpq : p*q ∣ n/h := (Nat.dvd_div_iff_mul_dvd hd).mpr (by rwa [mul_comm])
  have hT := toggle hSafe hc hs ht hr hd hpq (hH h hh)
  have hδ (i : ℕ) := local_chord hSafe hT hr hpq i (chord_norm G hs ht hd (hH h hh) i)
  refine ⟨?_, ?_, word G hd ((show 6 ∣ 12 by decide).trans h12) hδ, switch hT hr⟩
  · simpa only [chord_eq G hs hd, pow_zero, one_mul] using hδ 0
  · have h4 : 4 ∣ n := (show 4 ∣ 12 by decide).trans (h12.trans hd)
    simpa only [chord_eq G hs hd, root_divides (NeZero.pos n) h4, root_four] using hδ (n/4)

end Poly.Signed.Flow.Graph
