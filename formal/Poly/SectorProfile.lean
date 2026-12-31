module

public import Poly.SectorSample

@[expose] public section

/-! For each opposed pair of radii there is one scalar profile
equation at each end. Summing the two adjacent sectors removes the
conjugation bit. The values at zero are genuine one-sided readings. -/
noncomputable section
namespace Poly.Lift.Restrict
open scoped Classical
variable {d k : ℕ} {T : Template} {A : Fin k → Move} {u v : Fin k}

def delay (w : ℝ) (b : Bool) (a : RealActor) : ℝ :=
  if a.1 ^^ b then a.2.1 else w-a.2.1

def cost (w : ℝ) (F : Bool → ℝ → ℕ) (b : Bool) (z : ℝ) (a : RealActor) : ℕ :=
  F (a.1 ^^ b) (z - delay w b a)

def switch (a : RealActor) : RealActor := (!a.1,a.2)

structure Profile (S : Table) (d : ℕ) (F : Bool → ℝ → ℕ) : Prop where
  pos : 0 < S.w
  half : 2*S.w ≤ 1
  bound : ∀ j a, a ∈ S.state d j → 0 ≤ a.2.1 ∧ a.2.1 ≤ S.w
  period : ∀ j, S.ray (j+2*d) = S.ray j
  low : ∃ j, (S.state d j).card ≤ 3
  high : (∀ j, 3 ≤ (S.state d j).card) → ∃ j, 4 ≤ (S.state d j).card
  extra : ∃ j, 3 ≤ (S.state d j).card
  small : ∀ b z, F b z ≤ 2
  neg : ∀ b z, z < 0 → F b z = 0
  balance : ∀ j b z, 0 ≤ z → z < S.w → ∑ a ∈ S.state d j, cost S.w F b z a = 2

variable {S : Table} {G : Reading}

theorem sum_switch {M : Type*} [AddCommMonoid M] (h : ∀ i, S.ray (i+2*d) = S.ray i)
    (j : ℕ) (f : RealActor → M) :
    ∑ a ∈ S.state d (j+d), f a = ∑ a ∈ S.state d j, f (switch a) := by
  rw [state_sum,state_sum,show j+d+d = j+2*d by omega,h,add_comm]
  rfl

theorem state_period (h : ∀ i, S.ray (i+2*d) = S.ray i) (j : ℕ) :
    S.state d (j+2*d) = S.state d j := by
  simp only [Table.state,show j+2*d+d = j+d+2*d by omega,h]

theorem table_period (d : ℕ) (A : Fin k → Move) (lo hi : ℝ) (s o : Bool) (j : ℕ) :
    (table d A lo hi s o).ray (j+2*d) = (table d A lo hi s o).ray j := by
  simp only [table,Nat.modEq_add_modulus_iff]

theorem table_bound (hu : Extremes A u v) (d : ℕ) (s o : Bool) (j : ℕ) (a : RealActor)
    (ha : a ∈ (table d A (A u).shift (A v).shift s o).state d j) :
    0 ≤ a.2.1 ∧ a.2.1 ≤ (A v).shift - (A u).shift := by
  rcases Finset.mem_union.mp ha with h|h <;>
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp h <;>
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hb <;>
    cases s <;> dsimp <;> constructor <;> linarith [hu.lo i,hu.hi i]

theorem count_table (hd : 2 ≤ d) (ht : Tiles d T A) (lo hi : ℝ) (s o : Bool) :
    ∑ j ∈ Finset.range d, ((table d A lo hi s o).state d j).card = k := by
  let S := table d A lo hi s o
  have h (j) : (S.state d j).card =
      ∑ i, if (A i).turn ≡ j [MOD d] then 1 else 0 := by
    have he : (S.state d j).card = S.num d j false + S.num d j true := by
      simp only [Table.num,Finset.card_filter,← Finset.sum_add_distrib]
      have hc : (S.state d j).card = ∑ _a ∈ S.state d j, 1 := by simp
      rw [hc]
      apply Finset.sum_congr rfl
      intro a _
      cases a.2.2 <;> simp
    rw [he,num_eq hd ht,num_eq hd ht,Finset.card_filter,Finset.card_filter,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    cases ((A i).flip ^^ o) <;> simp
  change ∑ j ∈ Finset.range d, (S.state d j).card = k
  simp_rw [h]
  rw [Finset.sum_comm]
  have hh (i : Fin k) : (∑ j ∈ Finset.range d, if (A i).turn ≡ j [MOD d] then 1 else 0) = 1 := by
    rw [Finset.sum_eq_single_of_mem ((A i).turn % d)
      (Finset.mem_range.mpr (Nat.mod_lt _ (by omega)))]
    · exact ite_eq_left (Nat.mod_modEq ..).symm
    intro j hj hn
    exact ite_eq_right (fun he => hn ((he.symm.trans (Nat.mod_modEq ..).symm).eq_of_lt_of_lt
      (Finset.mem_range.mp hj) (Nat.mod_lt _ (by omega))))
  simp [hh]

def vertex (S : Table) (G : Reading) (b : Bool) (z : ℝ) : ℕ :=
  G false b false (1-S.w-z,0) + G false b true (1-S.w-z,0)

theorem vertex_neg (hr : Readings S d true G) (b : Bool) (z : ℝ) (hz : z < 0) :
    vertex S G b z = 0 := by
  have h (t : Bool) : G false b t (1-S.w-z,0) = 0 := by
    by_contra he
    have hh := (hr.valid _ _ _ _ he).2.2
    dsimp at hh
    linarith
  rw [vertex,h,h,add_zero]

theorem term_zero (hr : Readings S d true G) (f : Bool) (p : Point)
    (h : 1-S.w < p.1) (a : RealActor) : term G S.w f p true a = 0 := by
  by_contra he
  obtain ⟨h₀,_,h₁⟩ := hr.valid _ _ _ _ he
  have h₂ := h₁.trans' (le_add_of_nonneg_left h₀)
  exact h.not_ge h₂

private theorem vertex_term (G : Reading) (w z : ℝ) (a : RealActor) :
    term G w false (1-z,0) false a + term G w true (0,1-z) true a =
      cost w (fun b y => G false b false (1-w-y,0) + G false b true (1-w-y,0)) false z a := by
  have h : 1-z-shift w a = 1-w-(z-delay w false a) := by
    rcases a with ⟨b,_,_⟩
    cases b <;> simp [shift,delay] <;> ring
  simp only [term,pull,cost]
  cases a.2.2 <;> simp [sample,h,add_comm]

private theorem vertex_balance (hr : Readings S d true G) (hh : 2*S.w ≤ 1)
    (h : ∀ i, S.ray (i+2*d) = S.ray i) (hd : 2 ≤ d)
    (j : ℕ) {z : ℝ} (hz : 0 ≤ z) (hw : z < S.w) :
    ∑ a ∈ S.state d j, cost S.w (vertex S G) false z a = 2 := by
  have h₁ := hr.exact j false (1-z,0) (by simp [target,sample]; constructor <;> linarith)
  have h₂ := hr.exact (j+2*d-1) true (0,1-z) (by simp [target,sample]; constructor <;> linarith)
  have h₃ (a : RealActor) : term G S.w false (1-z,0) true a = 0 :=
    term_zero hr _ _ (by dsimp; linarith) _
  have h₄ (a : RealActor) : term G S.w true (0,1-z) false a = 0 := by
    by_contra he
    obtain ⟨h₀,_,h₅⟩ := hr.valid _ _ _ _ he
    have h₆ := h₅.trans' (le_add_of_nonneg_left h₀)
    change 1-z ≤ _ at h₆
    linarith
  simp only [edge,h₃,h₄,Finset.sum_const_zero,add_zero,zero_add,
    show j+2*d-1+1 = j+2*d by omega,state_period h] at h₁ h₂
  unfold vertex
  simp_rw [← vertex_term,Finset.sum_add_distrib,h₁,h₂]

theorem profile_exists (hd : 2 ≤ d) (hl : Legal T A) (ht : Tiles d T A)
    (hu : Extremes A u v) (h₀ : 2*d < k) (h₁ : k < 2*(2*d)) (h₂ : 2*k ≠ 3*(2*d))
    (s o : Bool) :
    ∃ F, Profile (table d A (A u).shift (A v).shift s o) d F := by
  let S := table d A (A u).shift (A v).shift s o
  have hsum : ∑ j ∈ Finset.range d, (S.state d j).card = k := count_table hd ht _ _ _ _
  have hupp (m : ℕ) (hm : ∀ j, (S.state d j).card ≤ m) : k ≤ d*m := by
    rw [← hsum]
    simpa using Finset.sum_le_sum (s := Finset.range d) (fun j _ => hm j)
  have hlow (m : ℕ) (hm : ∀ j, m ≤ (S.state d j).card) : d*m ≤ k := by
    rw [← hsum]
    simpa using Finset.sum_le_sum (s := Finset.range d) (fun j _ => hm j)
  obtain ⟨G,hG⟩ := readings hd hl ht u v s o true
  have hh : 2*S.w ≤ 1 := by
    change 2*((A v).shift-(A u).shift) ≤ 1
    linarith [shift_span_le_half hd hl ht u v]
  have hp : ∀ i, S.ray (i+2*d) = S.ray i := table_period d A _ _ _ _
  refine ⟨vertex S G,sub_pos.mpr hu.lt,hh,table_bound hu d s o,hp,?_,?_,?_,?_,vertex_neg hG,?_⟩
  · by_contra! hn
    have := hlow 4 hn
    omega
  · intro h
    by_contra! hn
    have := hlow 3 h
    have := hupp 3 (fun j => Nat.le_of_lt_succ (hn j))
    omega
  · by_contra! hn
    have := hupp 2 (fun j => Nat.le_of_lt_succ (hn j))
    omega
  · intro b z
    unfold vertex
    exact Nat.add_le_add (hG.small ..) (hG.small ..)
  · intro j b z hz hw
    cases b
    · exact vertex_balance hG hh hp hd j hz hw
    have h := vertex_balance hG hh hp hd (j+d) hz hw
    rw [sum_switch hp] at h
    refine Eq.trans (Finset.sum_congr rfl ?_) h
    intro a _
    rcases a with ⟨b,r⟩
    cases b <;> rfl

end Poly.Lift.Restrict
