module
public import Hepta.Lattice

@[expose] public section
noncomputable section
namespace Hepta
open Function Finset Matrix

variable {I J H : Type*} [Fintype I] [Fintype J] [Fintype H]

/-- With a negative image only five of the six vertex differences are
guaranteed, before accounting for the simultaneous right hand sides. -/
def demand (neg : Bool) : ℕ := if neg then 5 else 6

abbrev Counts (neg : Bool) (A : Matrix I J Mass) (b : ℕ) :=
  (A.map intoFrac).rank + demand neg * b ≤ Fintype.card J + b ∧
  (A.map modFive).rank + demand neg * b ≤ Fintype.card J

namespace Lat
variable {L : AddSubgroup ℂ}

def factor (neg : Bool) (x y o : L) : R L :=
  if neg then edge x o * edge (-y) (-o) - edge y o * edge (-x) (-o) else edge x o

def total (I : Type*) [Fintype I] (R : Type*) [CommRing R] : (I → R) →ₗ[R] R :=
  ∑ i, LinearMap.proj i

@[simp] theorem total_eq {D : Type*} [CommRing D] (x : I → D) :
    total I D x = ∑ i, x i := by simp [total,LinearMap.sum_apply]

theorem lattice_bound (neg : Bool) (hf : L.FG) (A : Matrix I J (R L)) (e : H → I → R L)
    (x : H → Fin 6 → L) (o : H → L)
    (ha : ∀ j, red L (∑ i, A i j) = 0) (he : ∀ a, red L (∑ i, e a i) ≠ 0)
    (hi : LinearIndependent ℚ (differences x o))
    (hp : ∀ a i j, ∃ v, A *ᵥ v = factor neg (x a i) (x a j) (o a) • e a) :
    Counts neg (A.map (inc L)) (Fintype.card H) := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  let d := demand neg * Fintype.card H
  let f := red L
  let m := RingHom.ker f
  have : IsNoetherianRing (R L) := noetherian hf
  have : m.IsPrime := RingHom.ker_isPrime _
  have hd (q : Ideal (R L)) (hq : q.IsPrime) (_ : q ≤ m)
      (hk : ∀ a b v, A *ᵥ v = b • e a → b ∈ q) : (d:ℕ∞) ≤ q.height := by
    have h (a i j) : factor neg (x a i) (x a j) (o a) ∈ q := by
      obtain ⟨v,hv⟩ := hp a i j
      exact hk a _ _ hv
    cases neg
    · exact height_six q x o hi fun a i => h a i 0
    · exact height_five q x o hi h
  have hcol (j) : f (total I _ (A.col j)) = 0 := by rw [total_eq]; exact ha j
  have hmark (a) : f (total I _ (e a)) ≠ 0 := by rw [total_eq]; exact he a
  have hn := Height.rank_bound A (intoFrac.comp (inc L)) (intoFrac_inj.comp (injective _))
    e (total I _) m hcol hmark hd
  have hq := Height.residue_bound A f (surj_red _) e (total I _) hcol hmark hd
  exact ⟨hn,hq⟩

end Lat

def minors (neg : Bool) (x y o : ℂ) : Mass :=
  if neg then (X x-X o)*(X (-y)-X (-o))-(X y-X o)*(X (-x)-X (-o)) else X x - X o

theorem Lat.inc_factor {L : AddSubgroup ℂ} (neg : Bool) (x y o : L) :
    Lat.inc L (Lat.factor neg x y o) = minors neg x.val y.val o.val := by
  cases neg <;> simp [Lat.factor,Lat.edge,minors]

omit [Fintype I] in
theorem minor_of_endpoints (neg : Bool) (A : Matrix I J Mass) (e e' : I → Mass)
    (x : Fin 6 → ℂ) (o : ℂ) (hneg : neg = false → e' = 0)
    (hp : ∀ i, ∃ v, A *ᵥ v =
      (X (x i)-X o) • e + (X (-x i)-X (-o)) • e') (i j) :
    ∃ v, A *ᵥ v = minors neg (x i) (x j) o • e := by
  obtain ⟨u,hu⟩ := hp i
  obtain ⟨v,hv⟩ := hp j
  cases neg
  · exact ⟨u,by simpa [minors,hneg rfl] using hu⟩
  refine ⟨(X (-x j)-X (-o)) • u - (X (-x i)-X (-o)) • v,?_⟩
  rw [mulVec_sub,mulVec_smul,mulVec_smul,hu,hv]
  ext a : 1
  simp only [Pi.smul_apply,Pi.add_apply,Pi.sub_apply,smul_eq_mul,minors,ite_true]
  ring


/-- Both rank bounds directly over the integer group algebra of all
complex translations. There is no prescribed finite lattice. -/
theorem endpoint_bound (neg : Bool) (A : Matrix I J Mass) (e e' : H → I → Mass)
    (x : H → Fin 6 → ℂ) (o : H → ℂ)
    (ha : ∀ j, modFive (∑ i, A i j) = 0) (he : ∀ a, modFive (∑ i, e a i) ≠ 0)
    (hi : LinearIndependent ℚ (fun i : H × Fin 6 => x i.1 i.2 - o i.1))
    (hn : neg = false → ∀ a, e' a = 0)
    (hp : ∀ a i, ∃ v, A *ᵥ v =
        (X (x a i)-X (o a)) • e a + (X (-x a i)-X (-(o a))) • e' a) :
    Counts neg A (Fintype.card H) := by
  classical
  choose V hV using (fun a => minor_of_endpoints neg A (e a) (e' a) (x a) (o a)
    (fun h => hn h a) (hp a))
  let r := fun v : I × J => A v.1 v.2
  let b := fun v : H × I => e v.1 v.2
  let u := fun v : H × Fin 6 × Fin 6 × J => V v.1 v.2.1 v.2.2.1 v.2.2.2
  let z := fun v : H × Fin 6 => x v.1 v.2
  obtain ⟨L,hf,h₁,h₂⟩ := Lat.lattice
    (Set.range r ∪ Set.range b ∪ Set.range u) (Set.range z ∪ Set.range o)
    (((Set.finite_range _).union (Set.finite_range _)).union (Set.finite_range _))
    ((Set.finite_range _).union (Set.finite_range _))
  have hA (i j) : ∃ t, Lat.inc L t = A i j :=
    h₁ (.inl (.inl (Set.mem_range_self (i,j))))
  have hB (a i) : ∃ t, Lat.inc L t = e a i :=
    h₁ (.inl (.inr (Set.mem_range_self (a,i))))
  have hU (a i j k) : ∃ t, Lat.inc L t = V a i j k :=
    h₁ (.inr (Set.mem_range_self (a,i,j,k)))
  choose T hT using hA
  choose g hg using hB
  choose W hW using hU
  let A' := Matrix.of T
  let x' (a i) : L := ⟨x a i,h₂ (.inl (Set.mem_range_self (a,i)))⟩
  let o' (a) : L := ⟨o a,h₂ (.inr (Set.mem_range_self a))⟩
  have hu : A'.map (Lat.inc L) = A := Matrix.ext hT
  rw [← hu]
  apply Lat.lattice_bound neg hf A' g x' o' _ _ hi
  · intro a i j
    refine ⟨W a i j,?_⟩
    ext l : 1
    apply Lat.injective L
    simp only [mulVec,dotProduct,map_sum,map_mul,Pi.smul_apply,smul_eq_mul,Lat.inc_factor,hg,
      A',Matrix.of_apply,hT,hW]
    exact congrFun (hV a i j) l
  · intro j
    simp only [Lat.red,RingHom.comp_apply,map_sum,A',Matrix.of_apply,hT]
    simpa only [map_sum] using ha j
  · intro a
    simp only [Lat.red,RingHom.comp_apply,map_sum,hg]
    simpa only [map_sum] using he a

end Hepta
