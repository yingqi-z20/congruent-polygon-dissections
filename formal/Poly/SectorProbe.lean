module

public import Poly.SectorTable

@[expose] public section

/-!
Take indicators on an infinitesimal perturbation of each sampled
point. A single ultrafilter makes the choice compatible with every
translation, including arbitrary real translations. This avoids any
boundary conventions on the finite union inside a sector.
-/
noncomputable section
namespace Poly.Lift.Restrict
open Set Filter
open scoped Classical

/-- One perturbation points towards the interior at (1,0), the other
towards the interior at the origin. -/
def wedge (c : Bool) (ε : ℝ) : Set Point :=
  {p | 0 < p.2 ∧ p.2 < ε ∧ -ε < p.1 ∧ p.1 < ε ∧ (if c then p.1+p.2 < 0 else 0 < p.1)}

theorem wedge_open (c : Bool) (ε : ℝ) : IsOpen (wedge c ε) := by
  change IsOpen ({p : Point | 0 < p.2} ∩ ({p : Point | p.2 < ε} ∩
    ({p : Point | -ε < p.1} ∩ ({p : Point | p.1 < ε} ∩
      {p : Point | if c then p.1+p.2 < 0 else 0 < p.1}))))
  apply IsOpen.inter (isOpen_lt continuous_const continuous_snd)
  apply IsOpen.inter (isOpen_lt continuous_snd continuous_const)
  apply IsOpen.inter (isOpen_lt continuous_const continuous_fst)
  apply IsOpen.inter (isOpen_lt continuous_fst continuous_const)
  cases c
  · exact isOpen_lt continuous_const continuous_fst
  · exact isOpen_lt (continuous_fst.add continuous_snd) continuous_const

theorem wedge_nonempty (c : Bool) {ε : ℝ} (h : 0 < ε) : (wedge c ε).Nonempty := by
  cases c
  · exact ⟨(ε/2,ε/2),by simp [wedge]; repeat' first | constructor | linarith⟩
  · refine ⟨(-ε/2,ε/4),?_⟩
    simp only [wedge,mem_ofPred_eq,ite_true]
    exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩

theorem wedge_mono (c : Bool) {ε ε' : ℝ} (h : ε ≤ ε') : wedge c ε ⊆ wedge c ε' := by
  rintro p ⟨a,b,d,e,f⟩
  exact ⟨a,b.trans_le h,(neg_le_neg h).trans_lt d,e.trans_le h,f⟩

def perturb (c : Bool) : Filter Point where
  sets := {s | ∃ D : Set Point, IsOpen D ∧ Dense D ∧ ∃ ε > 0, D ∩ wedge c ε ⊆ s}
  univ_sets := ⟨univ,isOpen_univ,dense_univ,1,zero_lt_one,subset_univ _⟩
  sets_of_superset := by
    rintro s t ⟨D,hD,dD,ε,hε,h⟩ hs
    exact ⟨D,hD,dD,ε,hε,h.trans hs⟩
  inter_sets := by
    rintro s t ⟨D,hD,dD,ε,hε,h⟩ ⟨E,hE,dE,η,hη,g⟩
    refine ⟨D ∩ E,hD.inter hE,dD.inter_of_isOpen_left dE hD,min ε η,lt_min hε hη,?_⟩
    rintro p ⟨⟨hp,hp'⟩,hw⟩
    exact ⟨h ⟨hp,wedge_mono c (min_le_left _ _) hw⟩,g ⟨hp',wedge_mono c (min_le_right _ _) hw⟩⟩

instance perturb_neBot (c : Bool) : (perturb c).NeBot := by
  apply Filter.neBot_iff.mpr
  intro he
  have h : ∅ ∈ perturb c := he.symm ▸ (show (∅ : Set Point) ∈ (⊥ : Filter Point) from by simp)
  obtain ⟨D,_,dD,ε,hε,h⟩ := h
  obtain ⟨p,hp,hw⟩ := dD.exists_mem_open (wedge_open c ε) (wedge_nonempty c hε)
  exact h ⟨hp,hw⟩

def probe (c : Bool) : Ultrafilter Point := Ultrafilter.of (perturb c)

def along (c : Bool) : Filter Point := (probe c : Filter Point)

instance along_neBot (c : Bool) : (along c).NeBot :=
  inferInstanceAs (probe c : Filter Point).NeBot

theorem tiny (c : Bool) {ε : ℝ} (h : 0 < ε) : ∀ᶠ p in along c, p ∈ wedge c ε :=
  Ultrafilter.of_le (perturb c) (show wedge c ε ∈ perturb c from
    ⟨univ,isOpen_univ,dense_univ,ε,h,inter_subset_right⟩)

theorem generic (c : Bool) {D : Set Point} (h : IsOpen D) (hd : Dense D) :
    ∀ᶠ p in along c, p ∈ D :=
  Ultrafilter.of_le (perturb c) (show D ∈ perturb c from ⟨D,h,hd,1,zero_lt_one,inter_subset_left⟩)

def bit (P : Prop) : ℕ := if P then 1 else 0

def readBit (c : Bool) (P : Point → Prop) : ℕ := bit (∀ᶠ p in along c, P p)

theorem readBit_eventually (c : Bool) (P : Point → Prop) :
    ∀ᶠ p in along c, readBit c P = bit (P p) := by
  by_cases h : ∀ᶠ p in along c, P p
  · filter_upwards [h] with p hp
    simp only [readBit,bit,ite_eq_left h,ite_eq_left hp]
  · have hn : ∀ᶠ p in along c, ¬ P p := Ultrafilter.compl_mem_iff_notMem.mpr
      (show {p | P p} ∉ probe c from h)
    filter_upwards [hn] with p hp
    simp only [readBit,bit,ite_eq_right h,ite_eq_right hp]

theorem bit_le (P : Prop) : bit P ≤ 1 := by unfold bit; split <;> omega

theorem sample_swap (p : Point) (f : Bool) : sample p (!f) = (sample p f).swap := by
  cases f <;> rfl

theorem clean_sample {k : ℕ} (T : Template) (A : Fin k → Move) (c f : Bool) (p : Point) :
    ∀ᶠ δ in along c, Clean T A (p + sample δ f) := by
  let g := (if f then Homeomorph.prodComm ℝ ℝ else Homeomorph.refl Point).trans
    (Homeomorph.addLeft p)
  have h : ∀ δ, g δ = p + sample δ f := by cases f <;> intro δ <;> rfl
  simp_rw [← h]
  exact generic c ((clean_open T A).preimage g.continuous) ((clean_dense T A).preimage g.isOpenMap)

def target (c f : Bool) (p : Point) : Prop :=
  if c then 0 < (sample p f).1 ∧ 0 ≤ (sample p f).2 ∧ p.1+p.2 ≤ 1
  else 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1+p.2 < 1

theorem target_eventually (c f : Bool) {p : Point} (hp : target c f p) :
    ∀ᶠ δ in along c, p + sample δ f ∈ interior triangle := by
  cases c
  · change 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1+p.2 < 1 at hp
    filter_upwards [tiny false (show 0 < (1-p.1-p.2)/3 by linarith [hp.2.2])] with δ hδ
    rcases hδ with ⟨a,b,_,d,e⟩
    change 0 < δ.1 at e
    rw [triangle,sec_ref_interior]
    cases f <;> simp [sample] <;> exact ⟨by linarith [hp.1],by linarith [hp.2.1],by linarith [hp.2.2]⟩
  · change 0 < (sample p f).1 ∧ 0 ≤ (sample p f).2 ∧ p.1+p.2 ≤ 1 at hp
    filter_upwards [tiny true hp.1] with δ hδ
    rcases hδ with ⟨a,_,b,_,e⟩
    change δ.1 + δ.2 < 0 at e
    rw [triangle,sec_ref_interior]
    cases f <;> simp [sample] at hp b ⊢ <;>
      exact ⟨by linarith [hp.1,hp.2.1],by linarith [hp.1,hp.2.1],by linarith [hp.2.2]⟩

end Poly.Lift.Restrict
