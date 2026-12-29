module
public import Hepta.SunWide

@[expose] public section
noncomputable section
namespace Hepta.Sun
open Complex
open scoped ComplexConjugate

open Real (pi)
open Q42 Gap Mix.Play


namespace Track
variable {h : ℕ} {x b s t u : ℝ} (D : Track h x b s)


theorem drift {a e u : ℝ} (he : 0<e) (R : ℝ → Prop)
    (seed : R a) (hb : ∀ t, R t → t≤u) (step : ∀ t, R t → R (t+e)) : False := by
  obtain ⟨n,hn⟩ := exists_nat_gt ((u-a)/e)
  have hit (k : ℕ) : R (a+k*e) := by
    induction k with
    | zero => simpa using seed
    | succ k ih => simpa [add_mul,add_assoc] using step _ ih
  linarith [hb _ (hit n),(div_lt_iff₀ he).mp hn]

theorem Wide.stop (w : Wide x b s) (h₀ : 0<D.Q 0) : False := by
  have ⟨hx,hb,hc,_,_⟩ := w
  have hz : D.Q x=0 := w.ban D (by linarith) (by linarith)
  have hf : D.Q (b-x)=0 := D.small (by linarith) (by linarith) (by linarith)
  have he := D.sym x
  rw [sub_self,show -x+b=b-x by ring,← D.plus (-x-x),show 1+(-x-x)=1-2*x by ring] at he
  have hd : 0<D.Q (1-2*x) := by omega
  have hu : 1-2*x≤b-1/7 := by
    by_contra! hn
    exact hd.ne' (w.ban D hn (by linarith))
  exact drift (a:=1-2*x) (u:=b-1/7) (sub_pos.mpr hb)
    (fun t => 1/7≤t ∧ t≤b-1/7 ∧ 0<D.Q t+D.Q (b-t))
    ⟨by linarith,hu,by omega⟩ (fun _ ht => ht.2.1) (fun _ ht => w.step D ht.1 ht.2.1 ht.2.2)

end Track
end Hepta.Sun

