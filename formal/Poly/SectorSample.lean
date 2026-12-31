module

public import Poly.SectorProbe

@[expose] public section

/-! Pointwise form of the sector equations, with the shifts normalized
to the interval [0,w]. For a measurement at the common endpoint of two
sectors the second sum vanishes. -/
noncomputable section
namespace Poly.Lift.Restrict
open Set Filter
open scoped Classical

variable {d k : ℕ} {T : Template} {A : Fin k → Move} {u v : Fin k}
abbrev Reading := Bool → Bool → Bool → Point → ℕ

def shift (w : ℝ) (a : RealActor) : ℝ := if a.1 then w-a.2.1 else a.2.1

def pull (p : Point) (q : Bool) (h : ℝ) : Point :=
  ((sample p q).1 - h, (sample p q).2)

def term (G : Reading) (w : ℝ) (f : Bool) (p : Point) (q : Bool) (a : RealActor) : ℕ :=
  G (f ^^ q) a.1 (a.2.2 ^^ q) (pull p q (shift w a))

def edge (S : Table) (d j : ℕ) (G : Reading) (f : Bool) (p : Point) : ℕ :=
  (∑ a ∈ S.state d j, term G S.w f p false a) +
    ∑ a ∈ S.state d (j+1), term G S.w f p true a

structure Readings (S : Table) (d : ℕ) (c : Bool) (G : Reading) : Prop where
  small : ∀ f b t p, G f b t p ≤ 1
  valid : ∀ f b t p, G f b t p ≠ 0 → 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1+p.2 ≤ 1-S.w
  exact : ∀ j f p, target c f p → edge S d j G f p = 1

def restore (lo hi : ℝ) (b : Bool) (p : Point) : Point :=
  (if b then p.1 + hi else p.1 - lo,p.2)

def read (T : Template) (lo hi : ℝ) (s o c : Bool) : Reading :=
  fun f b t p => readBit c fun δ =>
    restore lo hi (b ^^ s) (p + sample δ f) ∈ T.E (b ^^ s,t ^^ o)

def atPoint (T : Template) (lo hi : ℝ) (s o : Bool) (δ : Point) : Reading :=
  fun f b t p => bit (restore lo hi (b ^^ s) (p + sample δ f) ∈ T.E (b ^^ s,t ^^ o))

theorem read_small (T : Template) (lo hi : ℝ) (s o c f b t : Bool) (p : Point) :
    read T lo hi s o c f b t p ≤ 1 := bit_le _

private theorem norm_valid (hl : Legal T A)
    {b t : Bool} {p : Point}
    (hp : restore (A u).shift (A v).shift b p ∈ T.E (b,t)) :
    0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1+p.2 ≤ 1-((A v).shift-(A u).shift) := by
  have h₀ := (legal_iff T A).mp hl u _ _ hp
  have h₁ := (legal_iff T A).mp hl v _ _ hp
  have h₂ : 0 ≤ p.2 := (T.inside _ hp).2.1
  cases b <;> simp [offset,restore] at h₀ h₁ <;>
    exact ⟨by linarith,h₂,by linarith⟩

private theorem read_valid (hl : Legal T A)
    (s o c f b t : Bool) (p : Point)
    (hp : read T (A u).shift (A v).shift s o c f b t p ≠ 0) :
    0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1+p.2 ≤ 1-((A v).shift-(A u).shift) := by
  have h : ∀ᶠ δ in along c,
      restore (A u).shift (A v).shift (b ^^ s) (p + sample δ f) ∈ T.E (b ^^ s,t ^^ o) := by
    by_contra he
    apply hp
    exact ite_eq_right he
  have he (ε : ℝ) (he : 0 < ε) :
      -ε < p.1 ∧ -ε < p.2 ∧ p.1+p.2 < 1-((A v).shift-(A u).shift) + 2*ε := by
    obtain ⟨δ,hδ,a,b',c',d',_⟩ := (h.and (tiny c he)).exists
    obtain ⟨h₀,h₁,h₂⟩ := norm_valid hl hδ
    cases f <;> simp [sample] at h₀ h₁ h₂ <;> exact ⟨by linarith,by linarith,by linarith⟩
  refine ⟨?_,?_,?_⟩ <;> by_contra! h'
  · linarith [(he (-p.1) (by linarith)).1]
  · linarith [(he (-p.2) (by linarith)).2.1]
  · linarith [(he ((p.1+p.2-(1-((A v).shift-(A u).shift)))/2) (by linarith)).2.2]

private def tag (m : Move) (s : Bool) : Label ≃ Label where
  toFun l := (l.1 ^^ s,m.flip ^^ l.2)
  invFun l := (l.1 ^^ s,m.flip ^^ l.2)
  left_inv := by rintro ⟨b,t⟩; cases b <;> cases t <;> cases s <;> cases m.flip <;> rfl
  right_inv := by rintro ⟨b,t⟩; cases b <;> cases t <;> cases s <;> cases m.flip <;> rfl

private theorem slot_norm (m : Move) (s b q : Bool) (j : ℕ) :
    slot d m (tag m s (b,q)) ≡ j+1 [MOD 2*d] ↔
      normTurn d s m ≡ (j + (if q then 1 else 0)) + (if b then d else 0) [MOD 2*d] := by
  have h (x y : ℕ) : x + d ≡ y [MOD 2*d] ↔ x ≡ y+d [MOD 2*d] := by
    constructor
    · intro h
      have hh := h.add_right d
      rw [show x + d + d = x + 2*d by omega] at hh
      exact (Nat.modEq_add_modulus_iff.mp hh.symm).symm
    · intro h
      have hh := h.add_right d
      rwa [show y + d + d = y + 2*d by omega,Nat.modEq_add_modulus_iff] at hh
  have h₁ (x y : ℕ) : x+1 ≡ y+1 [MOD 2*d] ↔ x ≡ y [MOD 2*d] :=
    ⟨Nat.ModEq.add_right_cancel' _,Nat.ModEq.add_right _⟩
  have h₂ (x y : ℕ) : x+d ≡ y+d [MOD 2*d] ↔ x ≡ y [MOD 2*d] :=
    ⟨Nat.ModEq.add_right_cancel' _,Nat.ModEq.add_right _⟩
  cases s <;> cases b <;> cases q <;> cases he : m.flip <;>
    simp [slot,tag,he,normTurn,← add_assoc,h₁,h₂,h]

private theorem restored (m : Move) (lo hi : ℝ) (s b f q : Bool) (p δ : Point) :
    restore lo hi (b ^^ s)
      (pull p q (shift (hi-lo) (b,normRay lo hi s false m)) + sample δ (f ^^ q)) =
    pull (p + sample δ f) q (offset m (tag m s (b,q))) := by
  cases s <;> cases b <;> cases q <;> cases f <;>
    simp [restore,pull,shift,normRay,sample,offset,tag] <;> ring

private theorem term_bit (m : Move) (lo hi : ℝ) (s o b f q : Bool) (p δ : Point) :
    term (atPoint T lo hi s o δ) (hi-lo) f p q (b,normRay lo hi s o m) =
    bit (p + sample δ f ∈ patch T m (tag m s (b,q))) := by
  have eq₁ : ((m.flip ^^ o) ^^ q ^^ o) = (m.flip ^^ q) := by
    cases o <;> cases q <;> cases m.flip <;> rfl
  have eq₂ : swapped m (tag m s (b,q)) = q := by
    cases q <;> cases he : m.flip <;> simp [tag,swapped,he]
  change bit (restore lo hi (b ^^ s)
    (pull p q (shift (hi-lo) (b,normRay lo hi s false m)) + sample δ (f ^^ q))
    ∈ T.E (b ^^ s,((m.flip ^^ o) ^^ q ^^ o))) = _
  rw [restored,eq₁]
  conv_rhs => rw [← (show sample (p + sample δ f) false = p + sample δ f by rfl),
    sample_mem_iff,eq₂]
  cases q <;> rfl

private theorem hit_count (hb : Balanced d T A) (j : ℕ) {x : Point}
    (hx : x ∈ interior triangle) (hc : Clean T A x) :
    ∑ i, ∑ l, bit (Hit d T A (j+1) x (i,l)) = 1 := by
  let H := Hit d T A (j+1) x
  have h : (Finset.univ.filter H).card = 1 := by
    rw [Finset.card_eq_one_iff_existsUnique]
    simpa only [Finset.mem_filter,Finset.mem_univ,true_and] using hb (j+1) x hx hc
  rw [Finset.card_filter, Fintype.sum_prod_type] at h
  exact h

private theorem hit_piece (i : Fin k) (lo hi : ℝ) (s o b f q : Bool) (p δ : Point) (j : ℕ) :
    bit (Hit d T A (j+1) (p + sample δ f) (i,tag (A i) s (b,q))) =
      if normTurn d s (A i) ≡ (j + (if q then 1 else 0)) + (if b then d else 0) [MOD 2*d] then
        term (atPoint T lo hi s o δ) (hi-lo) f p q (b,normRay lo hi s o (A i)) else 0 := by
  rw [Hit,slot_norm,term_bit]
  by_cases h : normTurn d s (A i) ≡ (j + (if q then 1 else 0)) + (if b then d else 0) [MOD 2*d]
  · rw [ite_eq_left h,and_iff_right h]
  · simp [h,bit]

private theorem edge_point (hd : 2 ≤ d) (ht : Tiles d T A) (hb : Balanced d T A)
    (lo hi : ℝ) (s o f : Bool) (p δ : Point) (j : ℕ)
    (hp : p + sample δ f ∈ interior triangle) (hc : Clean T A (p + sample δ f)) :
    edge (table d A lo hi s o) d j (atPoint T lo hi s o δ) f p = 1 := by
  have h (i : Fin k) :
      (∑ l, bit (Hit d T A (j+1) (p + sample δ f) (i,l))) =
      ∑ b : Bool, ∑ q : Bool, bit (Hit d T A (j+1) (p + sample δ f) (i,tag (A i) s (b,q))) := by
    rw [← (tag (A i) s).sum_comp (fun l => bit (Hit d T A (j+1) (p + sample δ f) (i,l))),
      Fintype.sum_prod_type]
  rw [← hit_count hb j hp hc]
  simp only [h,Fintype.sum_bool,hit_piece (lo := lo) (hi := hi) (o := o),edge,state_sum,
    ray_sum hd ht, ← Finset.sum_add_distrib,ite_true,Bool.false_eq_true,ite_false,Nat.add_zero]
  apply Finset.sum_congr rfl
  intro i _
  ac_rfl

theorem edge_eventually (T : Template) (S : Table) (lo hi : ℝ) (s o c f : Bool)
    (d j : ℕ) (p : Point) :
    ∀ᶠ δ in along c, edge S d j (read T lo hi s o c) f p =
      edge S d j (atPoint T lo hi s o δ) f p := by
  have h (j : ℕ) (q : Bool) : ∀ᶠ δ in along c,
      ∑ a ∈ S.state d j, term (read T lo hi s o c) S.w f p q a =
      ∑ a ∈ S.state d j, term (atPoint T lo hi s o δ) S.w f p q a := by
    have he : ∀ᶠ δ in along c, ∀ a ∈ S.state d j,
        term (read T lo hi s o c) S.w f p q a = term (atPoint T lo hi s o δ) S.w f p q a :=
      (eventually_all_finset _).mpr fun _ _ => readBit_eventually _ _
    filter_upwards [he] with δ hδ
    exact Finset.sum_congr rfl hδ
  filter_upwards [h j false,h (j+1) true] with δ h₁ h₂
  exact congrArg₂ (· + ·) h₁ h₂

theorem readings (hd : 2 ≤ d) (hl : Legal T A) (ht : Tiles d T A)
    (u v : Fin k) (s o c : Bool) :
    ∃ G, Readings (table d A (A u).shift (A v).shift s o) d c G := by
  let lo := (A u).shift
  let hi := (A v).shift
  let S := table d A lo hi s o
  refine ⟨read T lo hi s o c,read_small T lo hi s o c,read_valid hl s o c,?_⟩
  intro j f p hp
  obtain ⟨δ,⟨h₁,h₂⟩,h₃⟩ :=
    (((target_eventually c f hp).and (clean_sample T A c f p)).and
      (edge_eventually T S lo hi s o c f d j p)).exists
  exact h₃.trans (edge_point hd ht (balanced_of_tiles hd hl ht) lo hi s o f p δ j h₁ h₂)

end Poly.Lift.Restrict
