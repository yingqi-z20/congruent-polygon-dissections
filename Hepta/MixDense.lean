module
public import Hepta.MixNormal

@[expose] public section
noncomputable section
namespace Hepta.Mirror.Hub
open Complex Jet
open scoped ComplexConjugate

open Gr Finset
variable (M : Hub) {j k : ℕ}

open Petal
open scoped Classical
variable {p : ℂ} (w : Germ M.L p) (g : Iso)

open Gap

open Mix Q42
open Filter hiding pi
open Real (pi)

variable {x y : ℝ}


theorem occ_spin (d e : Circle) : M.occ w (spin g d) e=M.occ w g (d*e) := by
  simp only [occ,M.q_spin,mul_div_assoc]

theorem e_lower (hc : M.c<0) : M.E 64 0 := by
  obtain ⟨w,ho,hq⟩ := M.lower_seed hc
  refine ⟨_,w,M.atRoot,ho,?_⟩
  intro t ht hu _ hh
  norm_num at ht hu
  by_contra hn
  exact hq t (by linarith) (by linarith) hn hh

theorem e_upper (hc : 0<M.c) : M.E 32 32 := by
  obtain ⟨w⟩ := Germ.exists_germ M.L (subset_convexHull ℝ _
    (show (1:ℂ)∈crown 7 1 from rfl))
  obtain ⟨ho,hq⟩ := M.upper_seed hc w
  refine ⟨_,w,M.atRoot,ho,?_⟩
  intro t ht hu _ hh
  norm_num at ht hu
  by_contra hn
  exact hq t (by linarith) (by linarith) hn hh

theorem backward (hc : M.c<0) {B : ℕ} (hn : ¬ M.E 64 B) :
    ∃ (w : Germ M.L Mix.tip) (t : ℝ), 0<t ∧ t<B/224 ∧ M.occ w M.atRoot (tick (-t))=1 := by
  obtain ⟨w,ho,hq⟩ := M.lower_seed hc
  by_contra! h
  apply hn
  refine ⟨_,w,M.atRoot,ho,?_⟩
  intro t ht hu _ hh
  rcases lt_trichotomy t 0 with he|he|he
  · exact False.elim (h w (-t) (by linarith) (by linarith) (by rwa [neg_neg]))
  · exact he
  norm_num at hu
  exact False.elim (hq t (by linarith) (by linarith) he.ne' hh)

theorem dense {F : ℕ} (hn : ¬M.E F 0) (ho : M.occ w g 1=1) (z : Circle) :
    ∃ t : ℝ, 0<t ∧ t<F/224 ∧ M.occ w g (z*tick t)=1 := by
  let U := Finset.univ.filter (fun d : Cycle M.h => M.occ w g d.val=1)
  have hu : U.Nonempty := ⟨⟨1,one_pow _⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ho⟩⟩
  obtain ⟨d,hd,hm⟩ := Finset.exists_min_image U (fun d => Gap.val (z/d.val)) hu
  have he := (Finset.mem_filter.mp hd).2
  let r := Gap.val (z/d.val)
  have hr : 0≤r ∧ r<1 ∧ tick r=z/d.val := val_range _
  by_contra! h
  apply hn
  refine ⟨_,w,spin g d.val,by rw [M.occ_spin,mul_one,he],?_⟩
  intro t ht hs hl hh
  rw [M.occ_spin] at hh
  norm_num at ht
  by_cases hj : t≤r
  · let u : Cycle M.h := ⟨d.val*tick t,by change (d.val*tick t)^M.h=1;rw [mul_pow,hl,show d.val^M.h=1 from d.property,mul_one]⟩
    have hm' : r≤Gap.val (z/(d.val*tick t)) :=
      hm u (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩)
    rw [← div_div,← hr.2.2,← tick_sub,val_tick (by linarith) (by linarith [hr.2.1])] at hm'
    linarith
  apply False.elim
  apply h (t-r) (by linarith) (by linarith [hr.1])
  rw [show z*tick (t-r)=d.val*tick t by rw [tick_sub,hr.2.2,div_eq_mul_inv,inv_div,mul_left_comm,mul_div_cancel,mul_comm]]
  exact hh

end Hepta.Mirror.Hub

