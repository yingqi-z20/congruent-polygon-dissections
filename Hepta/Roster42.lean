module
public import Hepta.Checked42
public import Hepta.Shuffle42

@[expose] public section
noncomputable section
namespace Hepta.Q42
variable {g : Fin 5 → Placement} {L : Layout 7} {b f : Bool} {w : Word}

theorem listed_iff : w.listed f = true ↔ w ∈ catalog f := by
  rw [Word.listed,List.any_eq_true]
  constructor
  · rintro ⟨v,hv,he⟩
    simp only [Bool.and_eq_true,beq_iff_eq] at he
    obtain ⟨⟨ha,hb⟩,hc⟩ := he
    have h : w = v := by cases w; cases v; simp_all only
    exact h.symm ▸ hv
  · exact fun h => ⟨w,h,by simp⟩

theorem found (hw : w.Small) (hr : w.ready f = true) : w.found f = true := by
  have h := extract42 (extract42 (extract42 checked hw.1) hw.2.1) hw.2.2
  change ((!w.ready false || w.found false) && (!w.ready true || w.found true)) = true at h
  cases f <;> simp [hr] at h
  · exact h.1
  · exact h.2

/-- The 14 order-42 orbits and one order-21 orbit. -/
theorem roster (hg : L.realizes g) (he : ∀ i z, (g i).atPt z = L.f i z) (hp : L.Period 42) :
    ∃ b f, ∃ (n : Names g b f) (D : Diagram g 42), ∃ z w, w ∈ catalog f ∧ Spelling n D z w := by
  obtain ⟨D₀⟩ := Diagram.exists_of L hg ((Layout.period_iff he).mp hp)
  obtain ⟨b,f,⟨n⟩⟩ := Names.obtain_names hg
  obtain ⟨D,w,s⟩ := spell n D₀
  obtain ⟨o,ho,hm⟩ := List.any_eq_true.mp (found s.small (s.ready hg he))
  obtain ⟨⟨u,v⟩,h,hc⟩ := List.any_eq_true.mp hm
  obtain ⟨D',hs⟩ := s.change ho h
  exact ⟨b,f,rename n ho,D',_,_,listed_iff.mp hc,hs⟩

end Hepta.Q42
