module

public import Poly.SignedFlowWalk

@[expose] public section

/-! Push a convex patch along a legal walk. Each step contributes one
signed indicator to one legal direction. The divergence is the difference
of endpoint charges even when the walk revisits edges. -/

noncomputable section
namespace Poly.Signed.Flow
open Set Hepta Complex
open scoped Classical

variable {n p q A B C D l : ℕ} {G : Graph n p q} {K : Set ℂ}
variable {f g : Current n} {u v : Node p q}

def channel (i : Fin n) (c : ℤ) (K : Set ℂ) : Current n :=
  fun j z => if j=i then c * chi K z else 0

def Single (G : Graph n p q) (A : ℕ) (f : Current n) : Prop :=
  ∃ (i : Fin n) (c : ℤ) (K : Set ℂ), |c| ≤ 1 ∧ Patch A K ∧
    (∀ z ∈ K, G.legal i z) ∧ f = channel i c K

def Fine (G : Graph n p q) (A B : ℕ) (f : Current n) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (a : ι → Current n), Fintype.card ι ≤ B ∧
    (∀ i, Single G A (a i)) ∧ f = ∑ i, a i

theorem Single.neg (h : Single G A f) : Single G A (-f) := by
  obtain ⟨i,c,K,hc,hK,hg,rfl⟩ := h
  exact ⟨i,-c,K,by rwa [abs_neg],hK,hg,by funext j z; by_cases h : j=i <;> simp [channel,h]⟩

theorem Fine.zero : Fine G A 0 0 := ⟨Empty,inferInstance,Empty.elim,by simp,fun i => i.elim,by simp⟩

theorem Single.fine (h : Single G A f) : Fine G A 1 f :=
  ⟨Unit,inferInstance,fun _ => f,by simp,fun _ => h,by simp⟩

theorem Fine.mono (h : Fine G A B f) (ha : A ≤ C) (hb : B ≤ D) : Fine G C D f := by
  obtain ⟨ι,t,a,hn,hs,rfl⟩ := h
  refine ⟨ι,t,a,hn.trans hb,fun i => ?_,rfl⟩
  obtain ⟨j,c,K,hc,hK,hg,he⟩ := hs i
  exact ⟨j,c,K,hc,⟨hK.1,hK.2.mono ha⟩,hg,he⟩

theorem Fine.neg (h : Fine G A B f) : Fine G A B (-f) := by
  obtain ⟨ι,t,a,hn,hs,rfl⟩ := h
  exact ⟨ι,t,fun i => -(a i),hn,fun i => (hs i).neg,by rw [Finset.sum_neg_distrib]⟩

theorem Fine.add (h : Fine G A B f) (h' : Fine G A D g) : Fine G A (B+D) (f+g) := by
  obtain ⟨ι,t,a,hn,hs,rfl⟩ := h
  obtain ⟨κ,t',a',hn',hs',rfl⟩ := h'
  refine ⟨ι ⊕ κ,inferInstance,Sum.elim a a',?_,?_,?_⟩
  · rw [Fintype.card_sum]
    exact Nat.add_le_add hn hn'
  · rintro (i|j)
    · exact hs i
    · exact hs' j
  · rw [Fintype.sum_sum_type]; rfl

theorem Fine.sum {ι : Type*} {f : ι → Current n} (I : Finset ι)
    (h : ∀ i ∈ I, Fine G A B (f i)) : Fine G A (I.card*B) (∑ i ∈ I, f i) := by
  induction I using Finset.induction_on with
  | empty => simpa using (Fine.zero (G := G) (A := A))
  | @insert i I hi ih =>
    rw [Finset.card_insert_of_notMem hi,Finset.sum_insert hi,Nat.succ_mul,add_comm (I.card * B)]
    exact (h i (Finset.mem_insert_self ..)).add (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem Fine.legal (h : Fine G A B f) (i : Fin n) (z : ℂ) (hz : ¬ G.legal i z) : f i z = 0 := by
  obtain ⟨ι,t,a,_,hs,rfl⟩ := h
  rw [Finset.sum_apply,Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro j _
  obtain ⟨r,c,K,_,_,hk,he⟩ := hs j
  rw [he,channel]
  split
  · next h => subst r; simp [chi,show z ∉ K from fun h => hz (hk _ h)]
  · rfl

/-- An explicit convex-patch presentation for each direction, with
all patches in the closed unit disk and integer coefficients of size at most one. -/
theorem Fine.direction (h : Fine G A B f) (i : Fin n) :
    ∃ (ι : Type) (_ : Fintype ι) (K : ι → Set ℂ) (c : ι → ℤ), Fintype.card ι ≤ B ∧
      (∀ j, Patch A (K j) ∧ K j ⊆ Metric.closedBall 0 1 ∧ |c j| ≤ 1) ∧
      ∀ z, f i z = ∑ j, c j * chi (K j) z := by
  obtain ⟨ι,t,a,hn,hs,rfl⟩ := h
  unfold Single at hs
  choose r c K hc hK hL he using hs
  refine ⟨ι,t,K,fun j => if i=r j then c j else 0,hn,fun j => ⟨hK j,?_,?_⟩,fun z => ?_⟩
  · intro z hz
    simpa using frame_le G.hn one_ne_zero (hL j z hz).1
  · dsimp only
    split
    · exact hc j
    · simp
  · simp only [Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro j _
    rw [he,channel]
    split <;> simp

theorem Fine.abs_le (h : Fine G A B f) (i : Fin n) (z : ℂ) : |f i z| ≤ B := by
  obtain ⟨ι,t,K,c,hn,hk,he⟩ := h.direction i
  rw [he]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _j : ι, (1:ℤ) := by
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul,chi]
      split
      · simpa using (hk j).2.2
      · simp
    _ ≤ _ := by simpa using hn

def place (K : Set ℂ) (u : Node p q) : Charge p q :=
  fun c z => if c = u.2 then chi K (z-u.1) else 0

variable [NeZero p] [NeZero q] {b b' : Charge p q}

def Sends (G : Graph n p q) (A B : ℕ) (b : Charge p q) : Prop :=
  ∃ f, Fine G A B f ∧ G.div f = b

theorem Sends.zero : Sends G A 0 0 := ⟨0,Fine.zero,map_zero _⟩

theorem Sends.neg (h : Sends G A B b) : Sends G A B (-b) := by
  obtain ⟨f,hf,rfl⟩ := h
  exact ⟨-f,hf.neg,map_neg _ _⟩

theorem Sends.add (h : Sends G A B b) (g : Sends G A D b') : Sends G A (B+D) (b+b') := by
  obtain ⟨f,hf,rfl⟩ := h
  obtain ⟨g,hg,rfl⟩ := g
  exact ⟨f+g,hf.add hg,map_add _ _ _⟩

theorem Sends.mono (h : Sends G A B b) (ha : A ≤ C) (hb : B ≤ D) : Sends G C D b := by
  obtain ⟨f,hf,rfl⟩ := h
  exact ⟨f,hf.mono ha hb,rfl⟩

theorem Sends.small {c : ℤ} (h : Sends G A B b) (hc : |c| ≤ 1) : Sends G A B (c • b) := by
  rw [abs_le] at hc
  rcases (by omega : c = -1 ∨ c = 0 ∨ c = 1) with rfl|rfl|rfl
  · simpa using h.neg
  · rw [zero_smul]
    exact Sends.zero.mono le_rfl (Nat.zero_le _)
  · simpa using h

theorem Sends.sum {ι : Type*} {b : ι → Charge p q} (I : Finset ι)
    (h : ∀ i ∈ I, Sends G A B (b i)) : Sends G A (I.card*B) (∑ i ∈ I, b i) := by
  induction I using Finset.induction_on with
  | empty => simpa using (Sends.zero (G := G) (A := A))
  | @insert i I hi ih =>
    rw [Finset.card_insert_of_notMem hi,Finset.sum_insert hi,Nat.succ_mul,add_comm (I.card * B)]
    exact (h i (Finset.mem_insert_self ..)).add (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem send_one (i : Fin n) (d : ℂ) (hk : Patch A K) (h : ∀ z ∈ K, G.legal i (z+d)) :
    Sends G A 1 (place K (d,G.src i) - place K (d+G.step i,G.dst i)) := by
  let S := {z : ℂ | z-d ∈ K}
  have hl : ∀ z ∈ S, G.legal i z := fun z hz => by simpa using h (z-d) hz
  have hf : Single G A (channel i 1 S) := ⟨_,_,_,by simp,hk.shift d,hl,rfl⟩
  refine ⟨_,hf.fine,?_⟩
  funext c z
  rw [Graph.div_apply,Finset.sum_eq_single i]
  · have he : z-G.step i-d = z-(d+G.step i) := by ring
    simp [channel,place,chi,S,he]
  · intro j _ hj
    simp [channel,hj]
  · simp

theorem Graph.Edge.sends (h : G.Edge K u v) (hk : Patch A K) :
    Sends G A 1 (place K u - place K v) := by
  cases h with
  | forward i d h => exact send_one i d hk h
  | backward i d h => simpa only [neg_sub] using (send_one i d hk h).neg

theorem Graph.Walk.sends (h : G.Walk K l u v) (hk : Patch A K) :
    Sends G A l (place K u - place K v) := by
  induction h with
  | nil => rw [sub_self]; exact Sends.zero
  | snoc _ e ih => simpa only [sub_add_sub_cancel] using ih.add (e.sends hk)

end Poly.Signed.Flow
