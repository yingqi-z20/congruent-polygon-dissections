module
public import Hepta.OrderRoot

@[expose] public section
noncomputable section
namespace Hepta
open Gr Num Finset Function

variable {g : Fin 5 → Placement} {b f : Bool} {L : Layout 7}

def Names.paired (n : Names g b f) :=
  (g (n.e 0)).u^7 = (g (n.e 1)).u^7 ∨
    (f = false ∧ (g (n.e 3)).u^7 = (g (n.e 4)).u^7)

theorem Twin.names (h : Twin g) (hg : L.realizes g) :
    ∃ b f, ∃ n : Names g b f, n.paired := by
  obtain ⟨i,j,hij,hr,hp⟩ := h
  let b := (g i).rev
  have h₀ := part_pos hg (!b)
  have h₁ := part_card g b
  have hi : i ∈ part g b := mem_part.mpr rfl
  have hj : j ∈ part g b := mem_part.mpr hr
  obtain ⟨s,hs,_,_,hc⟩ := rest _ hi hj hij
  rcases (show s.card=0 ∨ s.card=1 ∨ s.card=2 by omega) with hh|hh|hh
  · rw [card_eq_zero.mp hh] at hs
    obtain ⟨x,y,z,_,_,_,ht⟩ := card_eq_three.mp (show (part g (!b)).card = 3 by omega)
    obtain ⟨e,a₀,a₁,a₂,a₃,a₄⟩ := label_equiv ht (by rw [Bool.not_not]; exact hs)
    have hj' : (g (e 4)).rev = !!b := by rw [a₄,Bool.not_not]; exact hr
    refine ⟨!b,false,⟨e,mem_part.mp (by simp [ht,a₀]),mem_part.mp (by simp [ht,a₁]),
      mem_part.mp (by simp [ht,a₂]),by rw [a₃,Bool.not_not],hj'⟩,Or.inr ⟨rfl,?_⟩⟩
    change (g (e 3)).u^7 = (g (e 4)).u^7
    rw [a₃,a₄,hp]
  · obtain ⟨l,rfl⟩ := card_eq_one.mp hh
    obtain ⟨x,y,_,ht⟩ := card_eq_two.mp (show (part g (!b)).card = 2 by omega)
    obtain ⟨e,a₀,a₁,a₂,a₃,a₄⟩ := label_equiv hs ht
    have hy : (g (e 4)).rev = !b := mem_part.mp (by simp [ht,a₄])
    refine ⟨b,false,⟨e,by rw [a₀],by rw [a₁]; exact hr,mem_part.mp (by simp [hs,a₂]),
      mem_part.mp (by simp [ht,a₃]),hy⟩,Or.inl ?_⟩
    change (g (e 0)).u^7 = (g (e 1)).u^7
    rw [a₀,a₁,hp]
  · obtain ⟨x,y,_,rfl⟩ := card_eq_two.mp hh
    obtain ⟨z,ht⟩ := card_eq_one.mp (show (part g (!b)).card = 1 by omega)
    let e : Fin 5 → Fin 5 := ![i,j,x,z,y]
    have he : Surjective e := by
      intro a
      have ha : a ∈ part g b ∨ a ∈ part g (!b) := by
        cases b <;> cases ht : (g a).rev <;> simp [ht]
      rw [hs,ht] at ha
      simp only [mem_insert,mem_singleton] at ha
      rcases ha with (rfl|rfl|rfl|rfl)|rfl
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
      · exact ⟨2,rfl⟩
      · exact ⟨4,rfl⟩
      · exact ⟨3,rfl⟩
    refine ⟨b,true,⟨Equiv.ofBijective e ⟨Finite.injective_iff_surjective.mpr he,he⟩,
      rfl,hr,?_,?_,?_⟩,Or.inl hp.symm⟩
    · exact mem_part.mp (show x ∈ part g b by simp [hs])
    · exact mem_part.mp (show z ∈ part g (!b) by simp [ht])
    exact mem_part.mp (show y ∈ part g b by simp [hs])

end Hepta
