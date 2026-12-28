module
public import Hepta.SquareTest

@[expose] public section
noncomputable section
namespace Hepta.Num
open Finset

variable {K ι : Type*} [Field K] {f : ι → ℂ} {s t : Finset ι} {m k : ℕ}

def SamePower (s : Finset ι) (f : ι → K) (k : ℕ) :=
  ∀ i ∈ s, ∀ j ∈ s, f i ^ k = f j ^ k

theorem SamePower.mul {a : ι → K} (h : SamePower s a k) (l : ℕ) : SamePower s a (k*l) := by
  intro i hi j hj
  rw [pow_mul,pow_mul,h i hi j hj]

theorem SamePower.raise {a : ι → K} (h : SamePower s a k) (l : ℕ) :
    SamePower s (Num.raise a l) k := by
  intro i hi j hj
  rw [Num.raise,Num.raise,pow_right_comm (a i),pow_right_comm (a j) l k,h i hi j hj]

theorem sq_32 [DecidableEq ι] {i j l u v : ι} (hij : i ≠ j) (hil : i ≠ l)
    (hjl : j ≠ l) (huv : u ≠ v) (hu : f u ≠ 0) (hv : f v ≠ 0)
    (h : sqSum {i,j,l} f = sqSum {u,v} f) (k : ℕ)
    (hk : sqSum {i,j,l} (raise f k) = sqSum {u,v} (raise f k)) :
    triple (f i) (f j) (f l) = pair (f u/f v) ∧
    triple (f i^k) (f j^k) (f l^k) = pair ((f u/f v)^k) := by
  rw [div_pow,← pair_ratio hu hv,← pair_ratio (pow_ne_zero _ hu) (pow_ne_zero _ hv)]
  simpa [sqSum,triple,raise,hij,hil,hjl,huv,add_assoc] using And.intro h hk

theorem odd_square_lift (ho : Odd m) :
    (m+2).Coprime (2*m) := by
  refine Nat.coprime_mul_iff_right.mpr ⟨Nat.coprime_two_right.mpr ?_,
    Nat.coprime_self_add_left.mpr (Nat.coprime_two_left.mpr ho)⟩
  obtain ⟨k,hk⟩ := ho
  exact ⟨k+1,by omega⟩

theorem five_only (hs : s.card = 3) (ht : t.card = 2)
    (ho : Odd m) (hf : ∀ i, f i ^ (2*m) = 1) (ha : ∀ i ∈ s, f i ^ m = 1)
    (h3 : ¬3 ∣ m ∨ ∀ i ∈ t, f i ^ m = 1) (h : sqSum s f = sqSum t f) :
    SamePower s f 5 ∧ SamePower t f 5 := by
  classical
  have hm : 0 < m := by obtain ⟨k,hk⟩ := ho; omega
  have hn (i) : f i ≠ 0 := nonzero (by omega) (hf i)
  have hk := odd_square_lift ho
  have h₂ := sq_aut (by omega) hk hf h
  have h₄ := sq_aut (by omega) (hk.mul_left hk) hf h
  obtain ⟨i,j,l,hij,hil,hjl,rfl⟩ := card_eq_three.mp hs
  obtain ⟨u,v,huv,rfl⟩ := card_eq_two.mp ht
  obtain ⟨he,he₂⟩ := sq_32 hij hil hjl huv (hn u) (hn v) h _ h₂
  have he₄ := (sq_32 hij hil hjl huv (hn u) (hn v) h _ h₄).2
  have hi := ha i (by simp)
  have hj := ha j (by simp)
  have hl := ha l (by simp)
  have e₂ {x : ℂ} (hx : x^m = 1) : x^(m+2) = x^2 := by rw [pow_add,hx,one_mul]
  have e₄ {x : ℂ} (hx : x^m = 1) : x^((m+2)*(m+2)) = x^4 := by
    rw [pow_mul,e₂ hx,pow_right_comm,e₂ hx,← pow_mul]
  rw [e₂ hi,e₂ hj,e₂ hl] at he₂
  have hz : (f u/f v)^m = 1 := by
    rcases h3 with h3|ht'
    · have hu : ((f u/f v)^m)^2 = 1^2 := by
        rw [← pow_mul,mul_comm m,div_pow,hf,hf,div_one,one_pow]
      rcases eq_or_eq_neg_of_sq_eq_sq _ _ hu with h'|h'
      · exact h'
      rw [pow_add,h',neg_one_mul] at he₂
      exact (opposite_sign hm h3 hi hj hl (div_ne_zero (hn u) (hn v)) he he₂).elim
    · rw [div_pow,ht' u (by simp),ht' v (by simp),div_one]
  rw [e₂ hz] at he₂
  rw [e₄ hi,e₄ hj,e₄ hl,e₄ hz] at he₄
  obtain ⟨hx,hy,hz'⟩ := odd_three_two ho hz (hn i) (hn j) (hn l) he he₂ he₄
  rw [div_pow,div_eq_one_iff_eq (pow_ne_zero _ (hn v))] at hz'
  simp [SamePower,← hx,← hy,← hz']

theorem odd_five (hs : s.card = 3) (ht : t.card = 2) (ho : Odd m)
    (hf : ∀ i, f i ^ m = 1) (h : sqSum s f = sqSum t f) :
    SamePower s f 5 ∧ SamePower t f 5 :=
  five_only hs ht ho (fun i => by rw [mul_comm,pow_mul,hf,one_pow]) (fun i _ => hf i)
    (.inr (fun i _ => hf i)) h

end Hepta.Num

