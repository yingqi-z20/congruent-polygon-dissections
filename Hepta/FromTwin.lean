module
public import Hepta.Scaled84
public import Hepta.TwinPass

@[expose] public section
noncomputable section
namespace Hepta.RotBound
open Gr Num Finset

variable {m q d : ℕ} {g : Fin 5 → Placement} {b f : Bool} {L : Layout 7}
    {n : Names g b f} {D : Diagram g m} {z : ℂ} {w : Code}

theorem scale_exists (n : Names g b f) (D₀ : Diagram g m) (hm : m=q*d) (hd : d ∣ 84) :
    ∃ D : Diagram g m, ∃ w, Scale n D (root 84) q w := by
  obtain ⟨D,h₀,h₃⟩ := n.anchor D₀
  have hr := root_primitive (by decide : 0 < 84)
  have ht (i) : (D.values i^q)^84 = 1 := by
    obtain ⟨l,hl⟩ := hd
    rw [hl,← pow_mul,← mul_assoc,← hm,pow_mul,D.val_pow,one_pow]
  obtain ⟨a,ha,ea⟩ := hr.eq_pow_of_pow_eq_one (ht (n.e 1))
  obtain ⟨c,hc,ec⟩ := hr.eq_pow_of_pow_eq_one (ht (n.e 4))
  obtain ⟨b,hb,eb⟩ := hr.eq_pow_of_pow_eq_one (ht (n.e 2))
  refine ⟨D,⟨a,b,c⟩,hr,⟨ha,hb,hc⟩,fun i => ?_⟩
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 by omega) with rfl|rfl|rfl|rfl|rfl
  · rw [h₀,one_pow,show (Code.mk a b c).atSlot 0 = 0 by rfl,pow_zero]
  · exact ea.symm
  · exact eb.symm
  · rw [h₃,one_pow,show (Code.mk a b c).atSlot 3 = 0 by rfl,pow_zero]
  · exact ec.symm

theorem Scale.passes (s : Scale n D z q w) (hr : n.paired) : w.pass f = true := by
  apply run s.small
  have h (i j : Fin 5) (hi : w.atSlot i = 0) (he : (g (n.e i)).rev = (g (n.e j)).rev)
      (hu : (g (n.e i)).u^7 = (g (n.e j)).u^7) : 12 ∣ w.atSlot j := by
    have hv := D.twin_eq he hu
    have hx : (z^(w.atSlot j))^7=1 := by
      rw [← s.val,pow_right_comm _ q,hv.symm,pow_right_comm _ 7,s.val,hi,pow_zero,one_pow]
    rw [← pow_mul,s.prim.pow_eq_one_iff_dvd] at hx
    exact (Nat.mul_dvd_mul_iff_right (by decide : 0<7)).mp hx
  rcases hr with h₀|⟨rfl,h₁⟩
  · exact .inl (h 0 1 rfl (n.first.trans n.second.symm) h₀)
  exact .inr ⟨rfl,h 3 4 rfl (n.fourth.trans n.fifth.symm) h₁⟩

theorem Scale.ann_iff (s : Scale n D z q w) (l : ℕ) :
    w.ann l = true ↔ ∀ i, (D.values i ^ q) ^ l = 1 := by
  simp only [Code.ann,Bool.and_eq_true,beq_iff_eq,← Nat.dvd_iff_mod_eq_zero]
  rw [n.e.surjective.forall]
  simp only [s.val,← pow_mul,s.prim.pow_eq_one_iff_dvd]
  constructor
  · rintro ⟨⟨a,b⟩,c⟩ i
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 by omega) with rfl|rfl|rfl|rfl|rfl
    · change 84 ∣ 0*l; simp
    · exact a
    · exact b
    · change 84 ∣ 0*l; simp
    exact c
  · exact fun he => ⟨⟨he 1,he 2⟩,he 4⟩

theorem Scale.approved (s : Scale n D z q w) (hr : n.paired)
    (he : ∀ i z, (g i).atPt z = L.f i z) (ho : L.turnOrder = m)
    (hm : m=q*d) (hd : d=42 ∨ d=84) : w.test f d = true := by
  have h : w.ann d = true := (s.ann_iff d).mpr fun i =>
    by rw [← pow_mul,← hm,D.val_pow]
  have hn : w.ann (d/2) = false := by
    rw [← Bool.not_eq_true,s.ann_iff]
    intro hn
    have ht : L.Period (q*(d/2)) := by
      apply (Layout.period_iff he).mpr
      apply D.has_period
      intro c i _ j _
      rw [pow_mul,pow_mul,hn,hn]
    have hp := L.order_pos
    rw [ho,hm] at hp
    have hdv := Layout.turn_dvd ht
    rw [ho,hm] at hdv
    have hu : 0 < q := Nat.pos_of_mul_pos_right hp
    have hh := (Nat.mul_dvd_mul_iff_left hu).mp hdv
    rcases hd with rfl|rfl
    · exact (by decide : ¬42 ∣ 42/2) hh
    exact (by decide : ¬84 ∣ 84/2) hh
  have hp := s.passes hr
  rcases hd with rfl|rfl
  · change w.ann 21 = false at hn
    simpa [Code.pass,h,hn] using hp
  change w.ann 42 = false at hn
  simpa [Code.pass,hn] using hp

end Hepta.RotBound
