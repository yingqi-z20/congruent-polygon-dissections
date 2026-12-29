module
public import Hepta.FreePivot

@[expose] public section
noncomputable section
namespace Hepta.Diagram
open Complex Jet
open scoped ComplexConjugate


namespace TrioWindow
variable {m : ℕ} {g : Fin 5 → Placement} {D : Diagram g m}
  {j : ℕ} (t : D.TrioWindow j)
include t

theorem law {u w y} (hs : D.Strand u w y) :
    (D.joint j).Law (D.amplitude (j+2) u) (D.amplitude (j+4) u) (D.amplitude (j+5) u) := by
  constructor
  · have he := hs.one (j+4)
    simp only [D.as_panel t.axis,hs.absent t.axis (j:=j+6) t.r6,map_zero,add_zero] at he
    have h := congrArg (D.base (j+5)).left he
    rw [map_add,show (D.panel (j+5) 0 0)=D.base (j+5) by rfl,Panel.cancel _ t.s5.1,
      zero_add,map_zero,hs.resolved t.axis t.s4.2,map_smul,map_smul] at h
    exact h
  · have he := hs.one (j+3)
    simp only [D.as_panel t.axis,hs.absent t.axis (j:=j+3) t.r3,map_zero,zero_add] at he
    have h := congrArg (D.base (j+4)).left he
    rw [map_add,show (D.panel (j+4) 0 0)=D.base (j+4) by rfl,Panel.cancel _ t.s4.1,
      zero_add,map_zero,hs.resolved t.axis t.s5.2,map_smul,map_smul] at h
    exact h
  · have he := hs.second t.axis (j:=j) t.r1 t.s2.1 t.r3
    rw [hs.absent t.axis t.r0,hs.resolved t.axis t.s2.2,hs.resolved t.axis t.s4.2] at he
    simp only [joint,relay,← D.skip_smul,← D.skip_add,smul_zero,add_zero,zero_add]
    exact he
  · intro hb
    have he := hs.erase t.axis (j:=j+2) t.s4 (.inl t.r3) (.inr ⟨t.s5,hb⟩)
    rw [hs.absent t.axis t.r6,hs.resolved t.axis t.s2.2,hs.resolved t.axis t.s4.2] at he
    simp only [joint,← D.residual_smul,← D.residual_add,smul_zero,add_zero,zero_add]
    exact he
  · intro ha
    have he := hs.erase t.axis (j:=j+3) t.s5 (.inr ⟨t.s4,ha⟩) (.inl t.r6)
    rw [hs.absent t.axis t.r3,hs.absent t.axis t.r7,hs.resolved t.axis t.s5.2] at he
    simp only [joint,← D.residual_smul,smul_zero]
    exact he

theorem quota {I : List ℕ}
    (h : ∀ x y z, (D.joint j).Law x y z →
      (j+2 ∈ I → x=0) → (j+4 ∈ I → y=0) → (j+5 ∈ I → z=0) → x=0 ∧ y=0 ∧ z=0) :
    D.Observe (trioAt j) I.length := by
  refine ⟨I,le_rfl,?_⟩
  intro u w y hs hz i hi
  have ⟨a,b,c⟩ := h _ _ _ (t.law hs)
    (fun hi => (t.s2.zero u).mpr (hz _ hi))
    (fun hi => (t.s4.zero u).mpr (hz _ hi))
    (fun hi => (t.s5.zero u).mpr (hz _ hi))
  simp only [trioAt,List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl
  · exact (t.s2.zero u).mp a
  · exact (t.s4.zero u).mp b
  exact (t.s5.zero u).mp c

theorem two (h : ¬ (D.joint j).free) : D.Observe (trioAt j) 2 := by
  rcases Coupled.two h with a|b|c
  · exact t.quota (I:=[j+2,j+5]) fun x y z h hx _ hz =>
      ⟨hx (by simp),a x y z h (hx (by simp)) (hz (by simp)),hz (by simp)⟩
  · exact t.quota (I:=[j+4,j+5]) fun x y z h _ hy hz =>
      ⟨b x y z h (hy (by simp)) (hz (by simp)),hy (by simp),hz (by simp)⟩
  exact t.quota (I:=[j+2,j+4]) fun x y z h hx hy _ =>
    ⟨hx (by simp),hy (by simp),c x y z h (hx (by simp)) (hy (by simp))⟩

theorem one (ha : ¬(D.joint j).across) (hb : ¬(D.joint j).back)
    (hc : ¬(D.joint j).dual) : D.Observe (trioAt j) 1 := by
  rcases Coupled.one ha hb hc with a|b|c
  · exact t.quota (I:=[j+2]) fun x y z h hx _ _ =>
      ⟨hx (by simp),a x y z h (hx (by simp))⟩
  · refine t.quota (I:=[j+4]) fun x y z h _ hy _ => ?_
    obtain ⟨x0,z0⟩ := b x y z h (hy (by simp))
    exact ⟨x0,hy (by simp),z0⟩
  refine t.quota (I:=[j+5]) fun x y z h _ _ hz => ?_
  obtain ⟨x0,y0⟩ := c x y z h (hz (by simp))
  exact ⟨x0,y0,hz (by simp)⟩

theorem none (ha : (D.joint j).a≠0) (hb : (D.joint j).b≠0) (hd : (D.joint j).d≠0) :
    D.Observe (trioAt j) 0 :=
  t.quota (I:=[]) fun _ _ _ h _ _ _ => ⟨h.keepY hd (h.y0 ha),h.y0 ha,h.z0 hb⟩

end TrioWindow
end Hepta.Diagram

