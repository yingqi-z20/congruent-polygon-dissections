module

public import Poly.SectorTerminal

@[expose] public section

/-! The first two classes. In A each radius has a single zero shift
and any subset of the two terminal actions. In B the initial action
at one end is either a zero shift or both terminal actions. -/
noncomputable section
namespace Poly.Lift.Restrict
open scoped Classical

variable {S : Table} {j d : ℕ} {F : Bool → ℝ → ℕ}

theorem stops_singleton {x : ℝ} (h : (stops S j x).card = 1) :
    ∃ a : Bool, stops S j x = {(x,a)} := by
  obtain ⟨⟨y,a⟩,he⟩ := Finset.card_eq_one.mp h
  have hy : (y,a) ∈ stops S j x := by rw [he]; simp
  have ey : y = x := (Finset.mem_filter.mp hy).2
  exact ⟨a,ey ▸ he⟩

theorem stops_pair {x : ℝ} (h : (stops S j x).card = 2) :
    stops S j x = pairW x := by
  apply Finset.eq_of_subset_of_card_le
  · rintro ⟨y,b⟩ hy
    have he : y = x := (Finset.mem_filter.mp hy).2
    cases b <;> simp [pairW,he]
  · simp [pairW,h]

theorem classA_mem (a b e f g h : Bool) :
    both0 a b ++ addW false e f ++ addW true g h ∈ states .A := by
  rw [states]
  exact List.mem_flatMap.mpr ⟨_,base_mem a b,List.mem_flatMap.mpr
    ⟨e,bits_mem _,List.mem_flatMap.mpr ⟨f,bits_mem _,List.mem_flatMap.mpr
      ⟨g,bits_mem _,List.mem_map.mpr ⟨h,bits_mem _,rfl⟩⟩⟩⟩⟩

private theorem extras (w : ℝ) (b : Bool) (U : Finset Ray)
    (h : ∀ x ∈ U, x.1 = w) :
    ∃ i j, U.image (Prod.mk b) = decode .A w w (addW b i j) := by
  refine ⟨decide ((w,false) ∈ U),decide ((w,true) ∈ U),?_⟩
  have hu (x : ℝ) (t : Bool) : (x,t) ∈ U ↔ x = w ∧ (w,t) ∈ U := by
    exact ⟨fun hx => ⟨h (x,t) hx,(show x = w from h (x,t) hx) ▸ hx⟩,by rintro ⟨rfl,hx⟩; exact hx⟩
  ext ⟨s,x,t⟩
  have he : (s,x,t) ∈ U.image (Prod.mk b) ↔ b = s ∧ x = w ∧ (w,t) ∈ U := by
    rw [← hu]
    constructor
    · intro hx
      obtain ⟨r,ha,hb⟩ := Finset.mem_image.mp hx
      exact ⟨congrArg Prod.fst hb,(show r = (x,t) from congrArg Prod.snd hb) ▸ ha⟩
    · rintro ⟨rfl,hh⟩
      exact Finset.mem_image.mpr ⟨_,hh,rfl⟩
  rw [he]
  clear h hu he
  unfold decode addW opt
  cases t <;> split_ifs <;> simp_all only [decide_eq_true_eq] <;>
    simp_all [inflate,eq_comm]

private theorem decode_append (K : Kind) (w u : ℝ) (U V : State) :
    decode K w u (U ++ V) = decode K w u U ∪ decode K w u V := by
  simp [decode]

theorem Profile.patternA (H : Profile S d F) (hf : Full S F true) (hc : F false 0 = 0) :
    Pattern S d .A S.w := by
  have h (j : ℕ) (b : Bool) : ∃ a e f : Bool,
      (S.ray j).image (Prod.mk b) = insert (b,0,a) (decode .A S.w S.w (addW b e f)) := by
    have hn := H.stops_eq hf (j+d)
    rw [hc,mul_zero,zero_add,show j+d+d = j+2*d by omega] at hn
    have he : stops S (j+2*d) 0 = stops S j 0 := by rw [stops,H.period]; rfl
    rw [he] at hn
    obtain ⟨a,ha⟩ := stops_singleton (show (stops S j 0).card = 1 by omega)
    have hm : (0,a) ∈ S.ray j :=
      (Finset.mem_filter.mp (show (0,a) ∈ stops S j 0 by rw [ha];simp)).1
    obtain ⟨e,f,hef⟩ := extras S.w b ((S.ray j).erase (0,a)) (by
      intro x hx
      obtain ⟨hne,hx⟩ := Finset.mem_erase.mp hx
      exact (H.ray_bound hx).2.eq_or_lt.resolve_right fun h =>
        hne (H.ray_unique hf hx hm h H.pos))
    refine ⟨a,e,f,?_⟩
    rw [← hef,← Finset.image_insert,Finset.insert_erase hm]
  refine ⟨⟨H.pos,Or.inl (by simp [Kind.w])⟩,fun j => ?_⟩
  obtain ⟨a,e,f,ha⟩ := h j false
  obtain ⟨b,g,h,hb⟩ := h (j+d) true
  refine ⟨_,classA_mem a b e f g h,?_⟩
  rw [Table.state,ha,hb,decode_append,decode_append]
  have hh : decode .A S.w S.w (both0 a b) = {(false,0,a),(true,0,b)} := by
    simp [decode,both0,inflate]
  rw [hh]
  ext
  simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton]
  tauto

theorem Profile.choicesB (H : Profile S d F) (hf : Full S F true) (hc : F false 0 = 1)
    (j : ℕ) :
    (∃ a, stops S j S.w = ∅ ∧ stops S (j+d) 0 = {(0,a)}) ∨
      stops S j S.w = pairW S.w ∧ stops S (j+d) 0 = ∅ := by
  have h := H.stops_eq hf j
  rw [hc,mul_one] at h
  by_cases he : (stops S (j+d) 0).card = 1
  · obtain ⟨a,ha⟩ := stops_singleton he
    exact Or.inl ⟨a,Finset.card_eq_zero.mp (by omega),ha⟩
  · exact Or.inr ⟨stops_pair (by omega),Finset.card_eq_zero.mp (by omega)⟩

theorem Profile.patternB (H : Profile S d F) (hf : Full S F true) (hc : F false 0 = 1) :
    Pattern S d .B S.w := by
  refine ⟨⟨H.pos,Or.inl (by simp [Kind.w])⟩,fun j => ?_⟩
  have e₀ := H.choicesB hf hc j
  have e₁ := H.choicesB hf hc (j+d)
  have he : stops S (j+d+d) 0 = stops S j 0 := by
    rw [stops,show j+d+d = j+2*d by omega,H.period]; rfl
  rw [he] at e₁
  have hs : S.state d j =
      (stops S j 0 ∪ stops S j S.w).image (Prod.mk false) ∪
      (stops S (j+d) 0 ∪ stops S (j+d) S.w).image (Prod.mk true) := by
    rw [← H.ray_decomp hf hc,← H.ray_decomp hf hc]; rfl
  rcases e₀ with ⟨a,h₀,h₁⟩|⟨h₀,h₁⟩ <;> rcases e₁ with ⟨b,h₂,h₃⟩|⟨h₂,h₃⟩ <;>
    rw [h₀,h₁,h₂,h₃] at hs
  · exact codes_base (by decide) b a (by simpa using hs)
  · refine ⟨[(true,0,a),(true,1,false),(true,1,true)],by cases a <;> decide,?_⟩
    simp [hs,decode,pairW,inflate]
    ext
    simp only [Finset.mem_insert,Finset.mem_singleton]
    tauto
  · refine ⟨[(false,0,b),(false,1,false),(false,1,true)],by cases b <;> decide,?_⟩
    simp [hs,decode,pairW,inflate]
    ext
    simp only [Finset.mem_insert,Finset.mem_singleton]
    tauto
  · refine ⟨[(false,1,false),(false,1,true),(true,1,false),(true,1,true)],by decide,?_⟩
    simp [hs,decode,pairW,inflate]
    ext
    simp only [Finset.mem_insert,Finset.mem_singleton]
    tauto

end Poly.Lift.Restrict
