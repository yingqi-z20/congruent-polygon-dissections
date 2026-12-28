module
public import Hepta.Operators84

@[expose] public section
namespace Hepta.Q84
open Complex Jet
open scoped ComplexConjugate

open Mirror

namespace Job
variable (r : Job)

def line := r.left (r.edge+1) (r.op r.edge 1 0 (r.inv r.edge (duoE 1 1)))

def hop (j : ℕ) (u v : Vec) :=
  -r.inv (j+1) (r.op j 1 0 u + r.op (j+2) 0 1 v)

def skip (j : ℕ) (u v w : Vec) : Expr :=
  r.left (j+2) (
    (r.op (j+1) 1 0 (r.hop j u v) + r.op (j+3) 0 1 (r.hop (j+2) v w)) +
    (scaleE (.num 169) (r.op j 2 0 u) + r.op (j+2) 1 1 v +
     scaleE (.num 169) (r.op (j+4) 0 2 w)))

def diag (j : ℕ) := r.skip j 0 (r.right (j+2)) 0

def equations : Block → List Expr
  | .solo j => [r.diag j]
  | .up j => [r.left (j+1) (r.op j 1 0 (r.right j))]
  | .down j => [r.left (j+1) (r.op (j+2) 0 1 (r.right (j+2)))]
  | .pair j => [r.diag j,r.diag (j+2),r.skip (j+2) (r.right (j+2)) 0 0,
      r.skip j 0 0 (r.right (j+4))]

def system (S : List Block) := (r.line :: S.flatMap r.equations).map Expr.rows

end Job

namespace Placement84
variable {G : Mirror.Frame} {z : ℂ} {r : Job} (h : Placement84 G z r) (hr : r ∈ jobs)
    {u v w : Vec} {x y t : Duo} {j : ℕ}
include hr

theorem line : Expr.At z h.x r.line 0 := by
  obtain ⟨_,_,_,_,_,hl,hn,_⟩ := plan_valid r hr
  rw [← h.edge hr]
  exact h.left _ (h.op _ 1 0 (by decide) (h.inv hr (by omega) hn
    (Read.pair (.one _ _) (.one _ _))))

theorem hop (hl : j+1<84) (hj : j+1 ∉ r.hits) (hu : Read z h.x u x) (hv : Read z h.x v y) :
    Read z h.x (r.hop j u v) (G.D.hop j x y) :=
  (h.inv hr hl hj ((h.op j 1 0 (by decide) hu).add (h.op _ 0 1 (by decide) hv))).neg

theorem skip (hl : j+3<84) (h₁ : j+1 ∉ r.hits) (h₃ : j+3 ∉ r.hits)
    (hu : Read z h.x u x) (hv : Read z h.x v y) (hw : Read z h.x w t) :
    Expr.At z h.x (r.skip j u v w) (G.D.skip j x y t) := by
  have e₁ := h.hop hr (by omega) h₁ hu hv
  have e₂ := h.hop hr (j:=j+2) hl h₃ hv hw
  have e₃ := (h.op (j+1) 1 0 (by decide) e₁).add (h.op (j+3) 0 1 (by decide) e₂)
  have e₄ := (((h.op j 2 0 (by decide) hu).scale (.half _ _)).add
    (h.op (j+2) 1 1 (by decide) hv)).add ((h.op (j+4) 0 2 (by decide) hw).scale (.half _ _))
  exact h.left _ (e₃.add e₄)

theorem equations (b : Block) (hb : b ∈ r.blocks) (he : Block.Holds G.D b) :
    ∀ e ∈ r.equations b, Expr.At z h.x e 0 := by
  have ht := (plan_valid r hr).2.2.1 b hb
  cases b with
  | solo j =>
    obtain ⟨hl,_,h₁,_,h₃,_⟩ := of_decide_eq_true ht
    simp only [Job.equations,List.mem_singleton,forall_eq]
    rw [Block.Holds] at he
    rw [← he]
    exact h.skip hr (by omega) h₁ h₃ (.zero _ _) (h.right _) (.zero _ _)
  | up j =>
    simp only [Job.equations,List.mem_singleton,forall_eq]
    rw [Block.Holds] at he
    rw [← he]
    exact h.left _ (h.op _ 1 0 (by decide) (h.right _))
  | down j =>
    simp only [Job.equations,List.mem_singleton,forall_eq]
    rw [Block.Holds] at he
    rw [← he]
    exact h.left _ (h.op _ 0 1 (by decide) (h.right _))
  | pair j =>
    obtain ⟨hl,_,h₁,_,h₃,_,h₅,_⟩ := of_decide_eq_true ht
    simp only [Job.equations,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
    simp only [Block.Holds,Residual.vanishes,Diagram.relay] at he
    obtain ⟨ha,hb,hc,hd⟩ := he
    refine ⟨?_,?_,?_,?_⟩
    · rw [← ha]
      exact h.skip hr (by omega) h₁ h₃ (.zero _ _) (h.right _) (.zero _ _)
    · rw [← hd]
      exact h.skip hr (j:=j+2) (by omega) h₃ h₅ (.zero _ _) (h.right _) (.zero _ _)
    · rw [← hc]
      exact h.skip hr (j:=j+2) (by omega) h₃ h₅ (h.right _) (.zero _ _) (.zero _ _)
    · rw [← hb]
      exact h.skip hr (by omega) h₁ h₃ (.zero _ _) (.zero _ _) (h.right _)

theorem witness : ∃ S ∈ r.blocks.sublistsLen 7, ∀ p ∈ r.system S, Eval z h.x p 0 := by
  obtain ⟨S,hs,he⟩ := h.seven hr
  refine ⟨S,hs,?_⟩
  intro p hp
  obtain ⟨e,hm,rfl⟩ := List.mem_map.mp hp
  rcases List.mem_cons.mp hm with rfl|hm
  · exact h.line hr
  obtain ⟨b,hb,ht⟩ := List.mem_flatMap.mp hm
  exact h.equations hr b ((List.mem_sublistsLen.mp hs).1.subset hb) (he b hb) e ht

end Placement84
end Hepta.Q84

