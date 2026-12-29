module
public import Hepta.ConjugateMode

@[expose] public section
noncomputable section
namespace Hepta.Diagram
open Complex Jet
open scoped ComplexConjugate


variable {m : ℕ} {g : Fin 5 → Placement} (D : Diagram g m)

/-- A list of at most n scalar Fourier coordinates suffices to test the
vanishing of all entries in E in every second-order lift. -/
def Observe (E : List ℕ) (n : ℕ) : Prop :=
  ∃ J : List ℕ, J.length ≤ n ∧ ∀ u w y, D.Strand u w y →
    (∀ i ∈ J, u i false = 0) → ∀ i ∈ E, u i false = 0

namespace Observe
variable {D} {E F : List ℕ} {n k : ℕ}

theorem full (D : Diagram g m) (E : List ℕ) : D.Observe E E.length :=
  ⟨E,le_rfl,fun _ _ _ _ h => h⟩

theorem weaken (h : D.Observe E n) (hk : n ≤ k) : D.Observe E k := by
  obtain ⟨J,hJ,h⟩ := h
  exact ⟨J,hJ.trans hk,h⟩

theorem append (h : D.Observe E n) (f : D.Observe F k) : D.Observe (E++F) (n+k) := by
  obtain ⟨A,ha,h⟩ := h
  obtain ⟨B,hb,f⟩ := f
  refine ⟨A++B,by rw [List.length_append]; omega,?_⟩
  intro u w y hs hz i hi
  rcases List.mem_append.mp hi with ht|ht
  · exact h u w y hs (fun j hj => hz j (List.mem_append_left _ hj)) i ht
  · exact f u w y hs (fun j hj => hz j (List.mem_append_right _ hj)) i ht

theorem mirror [NeZero m] (h : D.Observe E n) : D.Observe (E.map (opp m)) n := by
  obtain ⟨J,hJ,h⟩ := h
  refine ⟨J.map (opp m),by rwa [List.length_map],?_⟩
  intro u w y hs hz i hi
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
  have ht := h _ _ _ hs.reflect (fun k hk => by
    simp [reflectMode,hz _ (List.mem_map_of_mem (f:=opp m) hk)]) j hj
  simpa [reflectMode] using ht

theorem double [NeZero m] (h : D.Observe E n) : D.Observe (E++E.map (opp m)) (n+n) :=
  h.append h.mirror

theorem lower [NeZero m] {L : Layout 7} (h : D.Observe E n) (hg : L.realizes g)
    (h₇ : 7 ∣ m) (ha : D.axis = 1)
    (hc : ∀ i : Fin m, (D.base i.val).det=0 →
      (D.base i.val).b ≠ 0 ∧ ∃ j ∈ E, j%m=i.val) :
    4*groups m ≤ n := by
  obtain ⟨J,hJ,h⟩ := h
  rw [← Fintype.card_fin J.length] at hJ
  refine le_trans (D.need_coordinates hg h₇ J.get (fun _ => false) ?_) hJ
  intro u w y hs hz i
  by_cases hd : (D.base i.val).det=0
  · obtain ⟨hb,j,hj,e⟩ := hc i hd
    have h0 : u i.val false=0 := by
      rw [← e,Function.Periodic.map_mod_nat hs.periodic]
      exact h _ _ _ hs (fun a hm => by
        obtain ⟨r,rfl⟩ := List.mem_iff_get.mp hm
        exact hz r) j hj
    rw [hs.resolved ha hb,amplitude,h0,zero_div,zero_smul]
  exact hs.absent ha hd

end Observe
end Hepta.Diagram

