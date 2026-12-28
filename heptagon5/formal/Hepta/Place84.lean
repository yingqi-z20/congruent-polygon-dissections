module
public import Hepta.Unmixed84

@[expose] public section
namespace Hepta.Q84
open Complex Jet
open scoped ComplexConjugate

open Mirror Finset
noncomputable section

theorem Trio.perm {w v : Trio} {k : ℕ} (h : w.covers v k) :
    ∃ e : Equiv.Perm (Fin 3), ∀ i, w.val (e i) = k * v.val i %84 := by
  simp only [covers,matches3,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at h
  have perm (i j l : Fin 3) (hi : Function.Bijective ![i,j,l])
      (h₀ : w.val i = k*v.a%84) (h₁ : w.val j = k*v.b%84) (h₂ : w.val l = k*v.c%84) :
      ∃ e : Equiv.Perm (Fin 3), ∀ r, w.val (e r) = k*v.val r%84 := by
    refine ⟨Equiv.ofBijective _ hi,fun r => ?_⟩
    fin_cases r
    exact h₀
    exact h₁
    exact h₂
  rcases h with (((((h|h)|h)|h)|h)|h)
  · exact perm 0 1 2 (by decide +kernel) h.1.1 h.1.2 h.2
  · exact perm 0 2 1 (by decide +kernel) h.1.1 h.2 h.1.2
  · exact perm 1 0 2 (by decide +kernel) h.1.2 h.1.1 h.2
  · exact perm 2 0 1 (by decide +kernel) h.2 h.1.1 h.1.2
  · exact perm 1 2 0 (by decide +kernel) h.1.2 h.2 h.1.1
  · exact perm 2 1 0 (by decide +kernel) h.2 h.1.2 h.1.1

structure Placement84 (F : Mirror.Frame) (z : ℂ) (r : Job) where
  prim : IsPrimitiveRoot z 84
  size : F.m=84
  dir : F.straight
  index : Equiv.Perm (Fin 3)
  value : ∀ i, (F.u (index i):ℂ)=z^(r.w.val i)

theorem fit84 (F : Mirror.Frame) (hm : F.m=84) (hh : 6<F.h) :
    ∃ (G : Mirror.Frame) (z : ℂ) (r : Job), r ∈ jobs ∧ Nonempty (Placement84 G z r) := by
  obtain ⟨G,hg,he,hg'⟩ := F.direct_form (F.uniform84 hm hh)
  have hm' := he.trans hm
  obtain ⟨w,hw,h⟩ := G.known84 hm' (by omega) hg
  obtain ⟨r,hr,h⟩ := List.any_eq_true.mp h
  obtain ⟨k,_,h⟩ := List.any_eq_true.mp h
  obtain ⟨hk,h⟩ := Bool.and_eq_true _ _ |>.mp h
  obtain ⟨e,he⟩ := Trio.perm h
  have hz := root_primitive (by decide : 0<84)
  refine ⟨G,root 84^k,r,hr,⟨hz.pow_of_coprime k (of_decide_eq_true hk),hm',hg,e,fun i => ?_⟩⟩
  rw [hw,he,pow_mod_eq hz.pow_eq_one,pow_mul]

end
end Hepta.Q84

