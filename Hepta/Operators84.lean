module
public import Hepta.Expr84

@[expose] public section
namespace Hepta.Q84
open Complex Jet
open scoped ComplexConjugate

open Mirror

namespace Job

def variableAt (i : Fin 3) (c : Bool) : Expr :=
  Expr.var (if c then ![3,4,5] i else ![0,1,2] i)

def moment (r : Job) (j p q : ℕ) (c : Bool) :=
  let f := fun i : Fin 3 => Expr.num (phase c (r.w.val i) j) *
    (variableAt i c).exp p * (variableAt i (!c)).exp q
  f 0 + f 1 + f 2

/-- Only positive-degree panels are needed in this operator. -/
def op (r : Job) (j p q : ℕ) (v : Vec) : Vec := fun b => r.moment j p q b * v b
def right (r : Job) (j) := duoE 1 (-Expr.num (r.w.top false j))
def left (r : Job) (j) (v : Vec) := Expr.num (r.w.top true j) * v false - v true
def inv (r : Job) (j) (v : Vec) :=
  let rate := Expr.num ((r.w.det j)^335%337)
  scaleE rate (duoE (r.left j v) (Expr.num (r.w.top false j)*v true-v false))

end Job

namespace Placement84
variable {G : Mirror.Frame} {z : ℂ} {r : Job} (h : Placement84 G z r)
    {v : Vec} {y : Duo}

theorem variableAt (i : Fin 3) (b : Bool) :
    Expr.At z h.x (Job.variableAt i b) (swapConj b (h.T i)) := by
  fin_cases i <;> cases b <;> exact Expr.At.var _ _ _

theorem moment (j p q : ℕ) (b : Bool) :
    Expr.At z h.x (r.moment j p q b)
      (swapConj b (∑ i : Fin 3, (z^r.w.val i)^j*h.T i^p*conj (h.T i)^q)) := by
  have ht (i) := ((Expr.At.num h.x (phase_red h.prim b (r.w.val i) j)).mul
    ((h.variableAt i b).exp p)).mul ((h.variableAt i (!b)).exp q)
  rw [Fin.sum_univ_three]
  have hu := ((ht 0).add (ht 1)).add (ht 2)
  cases b <;> simpa [Job.moment] using hu

theorem op (j p q : ℕ) (hp : 0<p+q) (hv : Read z h.x v y) :
    Read z h.x (r.op j p q v) ((G.D.panel j p q).act y) := by
  have hg : Frame.gate p q=0 := by rw [Frame.gate,← pow_add,zero_pow hp.ne']
  intro b
  rw [h.panel,hg,zero_add]
  cases b
  · rw [Panel.act_false,zero_mul,add_zero]
    exact (h.moment j p q false).mul (hv _)
  rw [Panel.act_true,map_zero,zero_mul,zero_add]
  exact (h.moment j p q true).mul (hv _)

theorem right (j) : Read z h.x (r.right j) (G.D.base j).R := by
  rw [h.base]
  exact Read.pair (.one _ _) (Expr.At.num _ (Trio.top_red h.prim r.w false j)).neg

theorem left (j) (hv : Read z h.x v y) :
    Expr.At z h.x (r.left j v) ((G.D.base j).left y) := by
  rw [h.base,Panel.left_apply,one_mul]
  exact ((Expr.At.num _ (Trio.top_red h.prim r.w true j)).mul (hv false)).sub (hv true)

theorem inverse (hr : r∈jobs) {j} (hl : j<84) (hj : j ∉ r.hits) :
    Expr.At z h.x (Expr.num ((r.w.det j)^335%337)) (G.D.base j).det⁻¹ := by
  have ht := List.all_eq_true.mp (Job.verified r hr) j (List.mem_range.mpr hl)
  simp only [List.contains_iff_mem,hj,↓reduceIte,bne_iff_ne] at ht
  have hn : (r.w.det j:F)≠0 := by
    intro e
    have he := congrArg ZMod.val e
    rw [ZMod.val_natCast,ZMod.val_zero] at he
    apply ht
    simpa only [Trio.det,Nat.mod_mod] using he
  apply Expr.At.num
  have hw : (r.w.det j:F)^335 = (r.w.det j:F)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← pow_succ]
    exact ZMod.pow_card_sub_one_eq_one hn
  rw [ZMod.natCast_mod,Nat.cast_pow,hw,h.base,Panel.det,map_one,mul_one]
  exact (Trio.det_red h.prim _ j).inv h.prim hn

theorem inv (hr : r∈jobs) {j} (hl : j<84) (hj : j ∉ r.hits) (hv : Read z h.x v y) :
    Read z h.x (r.inv j v) ((G.D.base j).inv y) := by
  have hw : Read z h.x (duoE (r.left j v) (Expr.num (r.w.top false j)*v true-v false))
      ((G.D.base j).adj.act y) := by
    rintro (_|_)
    · exact h.left j hv
    rw [h.base,Panel.act_true,Panel.adj,map_neg,map_one,neg_one_mul,starRingEnd_self_apply,
      add_comm,← sub_eq_add_neg]
    exact ((Expr.At.num _ (Trio.top_red h.prim r.w false j)).mul (hv true)).sub (hv false)
  exact hw.scale (h.inverse hr hl hj)

end Placement84
end Hepta.Q84

