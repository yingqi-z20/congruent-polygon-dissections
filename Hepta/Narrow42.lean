module
public import Hepta.Axial42

@[expose] public section
noncomputable section
namespace Hepta.Q42

structure Type42 where
  w : Word
  k : ℕ
  t : ℕ

def candidates (f : Bool) : List Type42 :=
  if f then [⟨⟨1,7,14⟩,2,2⟩,
    ⟨⟨1,7,35⟩,2,2⟩,
    ⟨⟨1,8,15⟩,2,0⟩,
    ⟨⟨1,14,22⟩,1,5⟩,
    ⟨⟨1,14,28⟩,1,5⟩,
    ⟨⟨1,15,21⟩,1,4⟩,
    ⟨⟨2,9,16⟩,1,3⟩,
    ⟨⟨2,14,28⟩,1,4⟩]
  else [⟨⟨1,14,6⟩,1,5⟩,
    ⟨⟨1,15,8⟩,1,4⟩,
    ⟨⟨1,21,14⟩,1,4⟩,
    ⟨⟨2,14,5⟩,1,5⟩,
    ⟨⟨3,21,14⟩,1,2⟩]

variable {g : Fin 5 → Placement} {b f : Bool} {L : Layout 7}
    {n : Names g b f} {D : Diagram g 42} {z : ℂ} {w : Word}

theorem Spelling.narrow (s : Spelling n D z w) (hg : L.realizes g) (hw : w ∈ remaining f) :
    ∃ v ∈ candidates f, w = v.w ∧ OrderPhase D z v.k v.t ∧ v.k ∣ 6 := by
  cases f <;>
    simp only [remaining,catalog,Bool.false_eq_true,ite_false,ite_true,List.tail_cons,List.mem_cons,
      List.not_mem_nil,or_false] at hw
  · rcases hw with rfl|rfl|rfl|rfl|rfl|rfl
    · refine ⟨⟨⟨1,14,6⟩,1,5⟩,by simp [candidates],rfl,?_,by decide⟩
      apply s.phase hg (k:=1) (t:=5) (Or.inl (by decide))
      intro d hd
      norm_num [Word.relation]
      linear_combination (d^5+2*d^4+2*d^3-2*d-2)*hd
    · refine ⟨⟨⟨1,15,8⟩,1,4⟩,by simp [candidates],rfl,?_,by decide⟩
      apply s.phase hg (k:=1) (t:=4) (Or.inl (by decide))
      intro d hd
      norm_num [Word.relation]
      linear_combination (d^5+d^4+d^3-d-1)*hd
    · refine ⟨⟨⟨1,21,14⟩,1,4⟩,by simp [candidates],rfl,?_,by decide⟩
      apply s.phase hg (k:=1) (t:=4) (Or.inl (by decide))
      intro d hd
      norm_num [Word.relation]
      linear_combination (d^5+d^4+d^3-d-1)*hd
    · refine ⟨⟨⟨2,14,5⟩,1,5⟩,by simp [candidates],rfl,?_,by decide⟩
      apply s.phase hg (k:=1) (t:=5) (Or.inl (by decide))
      intro d hd
      norm_num [Word.relation]
      linear_combination (2*d^5+2*d^4+d^3-d^2-2*d-1)*hd
    · exact (s.illegal hg).elim
    · refine ⟨⟨⟨3,21,14⟩,1,2⟩,by simp [candidates],rfl,?_,by decide⟩
      apply s.phase hg (k:=1) (t:=2) (Or.inl (by decide))
      intro d hd
      norm_num [Word.relation]
      linear_combination (2*d^3+d^2-d-1)*hd
  · rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · refine ⟨⟨⟨1,7,14⟩,2,2⟩,by simp [candidates],rfl,?_,by decide⟩
      apply s.phase hg (k:=2) (t:=2) (Or.inr ⟨rfl,by decide +kernel⟩)
      intro d hd
      norm_num [Word.relation]
      linear_combination (d^6+d^5+2*d^4+d^3-d-1)*hd
    · refine ⟨⟨⟨1,7,35⟩,2,2⟩,by simp [candidates],rfl,?_,by decide⟩
      apply s.phase hg (k:=2) (t:=2) (Or.inr ⟨rfl,by decide +kernel⟩)
      intro d hd
      norm_num [Word.relation]
      linear_combination (d^6+d^5+2*d^4+d^3-d-1)*hd
    · refine ⟨⟨⟨1,8,15⟩,2,0⟩,by simp [candidates],rfl,?_,by decide⟩
      apply s.phase hg (k:=2) (t:=0) (Or.inr ⟨rfl,by decide +kernel⟩)
      intro d hd
      norm_num [Word.relation]
      linear_combination (d^2+d+1)*hd
    · refine ⟨⟨⟨1,14,22⟩,1,5⟩,by simp [candidates],rfl,?_,by decide⟩
      apply s.phase hg (k:=1) (t:=5) (Or.inl (by decide))
      intro d hd
      norm_num [Word.relation]
      linear_combination (d^7+d^6+d^5+d^4+d^3-d-1)*hd
    · refine ⟨⟨⟨1,14,28⟩,1,5⟩,by simp [candidates],rfl,?_,by decide⟩
      apply s.phase hg (k:=1) (t:=5) (Or.inl (by decide))
      intro d hd
      norm_num [Word.relation]
      linear_combination (d^7+d^6+d^5+d^4+d^3-d-1)*hd
    · refine ⟨⟨⟨1,15,21⟩,1,4⟩,by simp [candidates],rfl,?_,by decide⟩
      apply s.phase hg (k:=1) (t:=4) (Or.inl (by decide))
      intro d hd
      norm_num [Word.relation]
      linear_combination (2*d^5+2*d^4+d^3-d-1)*hd
    · refine ⟨⟨⟨2,9,16⟩,1,3⟩,by simp [candidates],rfl,?_,by decide⟩
      apply s.phase hg (k:=1) (t:=3) (Or.inl (by decide))
      intro d hd
      norm_num [Word.relation]
      linear_combination (d^5+2*d^4+2*d^3-d-1)*hd
    · refine ⟨⟨⟨2,14,28⟩,1,4⟩,by simp [candidates],rfl,?_,by decide⟩
      apply s.phase hg (k:=1) (t:=4) (Or.inl (by decide))
      intro d hd
      norm_num [Word.relation]
      linear_combination (d^6+d^5+2*d^4+d^3-d-1)*hd

theorem phased (hg : L.realizes g) (he : ∀ i z, (g i).atPt z = L.f i z) (hp : L.Period 42) :
    ∃ b f, ∃ (n : Names g b f) (D : Diagram g 42), ∃ z, ∃ v ∈ candidates f,
      Spelling n D z v.w ∧ OrderPhase D z v.k v.t ∧ D.axis^42 = 1 := by
  obtain ⟨b,f,n,D,z,w,hw,s⟩ := reduced hg he hp
  obtain ⟨v,hv,rfl,ht,hd⟩ := s.narrow hg hw
  exact ⟨b,f,n,D,z,v,hv,s,ht,ht.closed hd s.prim⟩

end Hepta.Q42
