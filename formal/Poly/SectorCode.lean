module

public import Poly.SectorTrio

@[expose] public section

/-! Encoding a classified real action table by the small integer
states of the finite check. In D5 the nominal width 5 represents
any real width at least 5 in the chosen units. -/
noncomputable section
namespace Poly.Lift.Restrict
open scoped Classical

structure Scale (K : Kind) (w u : ℝ) : Prop where
  pos : 0 < u
  width : w = K.w * u ∨ (K = .D5 ∧ 5*u ≤ w)

/-- In D5 the necessary indices lie within two units of 0, 5 or 10. -/
def coord (K : Kind) (w u : ℝ) (i : ℕ) : ℝ :=
  i * u + (((i+2)/5 : ℕ) : ℝ) * (w - K.w * u)

def inflate (K : Kind) (w u : ℝ) (a : Actor) : RealActor :=
  (a.1,coord K w u a.2.1,a.2.2)

def decode (K : Kind) (w u : ℝ) (U : State) : Finset RealActor :=
  (U.map (inflate K w u)).toFinset

def Codes (S : Table) (d j : ℕ) (K : Kind) (u : ℝ) : Prop :=
  ∃ U ∈ states K, S.state d j = decode K S.w u U

def Pattern (S : Table) (d : ℕ) (K : Kind) (u : ℝ) : Prop :=
  Scale K S.w u ∧ ∀ j, Codes S d j K u

variable {S : Table} {d j : ℕ} {K : Kind} {w u : ℝ}

theorem Scale.regular (h : Scale K w u) (hne : K ≠ .D5) (i : ℕ) :
    coord K w u i = i*u := by
  have e := h.width.resolve_right fun he => hne he.1
  simp [coord,e]

theorem Scale.lower (h : Scale K w u) : K.w*u ≤ w := by
  rcases h.width with e|⟨rfl,e⟩
  · exact e.ge
  · simpa [Kind.w] using e

theorem Scale.origin (h : Scale K w u) : u ≤ w := by
  have he : 1 ≤ K.w := by cases K <;> decide
  exact le_trans (le_mul_of_one_le_left h.pos.le (by exact_mod_cast he)) h.lower

theorem Scale.top (h : Scale K w u) : coord K w u K.w = w := by
  by_cases he : K = .D5
  · subst K
    norm_num [coord,Kind.w]
  · rw [h.regular he]
    exact (h.width.resolve_right fun hh => he hh.1).symm

@[simp] theorem coord_zero (K : Kind) (w u : ℝ) : coord K w u 0 = 0 := by
  norm_num [coord]

@[simp] theorem coord_one (K : Kind) (w u : ℝ) : coord K w u 1 = u := by
  norm_num [coord]

theorem bits_mem (b : Bool) : b ∈ bits := by cases b <;> decide

theorem base_mem (a b : Bool) : both0 a b ∈ base0 :=
  List.mem_flatMap.mpr ⟨a,bits_mem _,List.mem_map.mpr ⟨b,bits_mem _,rfl⟩⟩

theorem base_mem_of (h : K ≠ .E) (a b : Bool) : both0 a b ∈ states K := by
  cases K
  · rw [states]
    refine List.mem_flatMap.mpr ⟨_,base_mem a b,?_⟩
    exact List.mem_flatMap.mpr ⟨false,bits_mem _,List.mem_flatMap.mpr
      ⟨false,bits_mem _,List.mem_flatMap.mpr ⟨false,bits_mem _,List.mem_map.mpr
        ⟨false,bits_mem _,by simp [addW,opt]⟩⟩⟩⟩
  · exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl (base_mem ..))))
  · exact List.mem_append.mpr (Or.inl (base_mem ..))
  · exact List.mem_append.mpr (Or.inl (base_mem ..))
  · exact List.mem_append.mpr (Or.inl (base_mem ..))
  · contradiction

theorem codes_base (h : K ≠ .E) (a b : Bool)
    (he : S.state d j = {(false,0,a),(true,0,b)}) :
    Codes S d j K u := by
  refine ⟨_,base_mem_of h a b,?_⟩
  simp [decode,both0,inflate,he]

theorem Ends.state_eq {F : Bool → ℝ → ℕ} (E : Ends S d j F) :
    S.state d j = insert (E.main false) (insert (E.main true) E.rest) := by
  ext a
  rw [Finset.mem_insert,Finset.mem_insert]
  exact ⟨E.cases_mem,fun h => h.elim (fun he => he.symm ▸ E.mem _)
    (fun he => he.elim (fun he => he.symm ▸ E.mem _) E.rest_mem)⟩

theorem Ends.head_n {F : Bool → ℝ → ℕ} (E : Ends S d j F) {b : Bool}
    (h : E.head b = true) : E.main b = (!b,0,(E.main b).2.2) := by
  have he := E.now b
  simp only [Ends.head] at h
  rw [delay,h,ite_eq_left rfl] at he
  refine Prod.ext ?_ (Prod.ext he rfl)
  have aux (x y : Bool) (hx : (x ^^ y) = true) : x = !y := by cases x <;> cases y <;> simp_all
  exact aux _ _ h

theorem Ends.head_p {F : Bool → ℝ → ℕ} (E : Ends S d j F) {b : Bool}
    (h : E.head b = false) : E.main b = (b,S.w,(E.main b).2.2) := by
  have he := E.now b
  simp only [Ends.head] at h
  rw [delay,h,ite_eq_right (by decide : false ≠ true)] at he
  refine Prod.ext ?_ (Prod.ext (sub_eq_zero.mp he).symm rfl)
  have aux (x y : Bool) (hx : (x ^^ y) = false) : x = y := by cases x <;> cases y <;> simp_all
  exact aux _ _ h

end Poly.Lift.Restrict
