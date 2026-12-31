module

public import Poly.TriAxisBoard

@[expose] public section

/-! The starting-height polynomials, the two jump equations, and the
number of copies meeting the apex. -/
noncomputable section
namespace Poly.TriAxis.Raised
open Hepta Set Complex Function

variable {k : ℕ} (w : Raised k)

def ids (b : Bool) := Finset.univ.filter (fun i => (w.p i).y = b)
def group (b : Bool) (x : ℝ) := (w.ids b).filter (fun i => w.start i = x)
def slots (b : Bool) := ∑ i ∈ w.ids b, Y (w.start i)

theorem mem_group {i : Fin k} {b : Bool} {x : ℝ} :
    i ∈ w.group b x ↔ (w.p i).y = b ∧ w.start i = x := by simp [group,ids]

theorem slots_coeff (b : Bool) (x : ℝ) :
    (w.slots b).coeff x = (w.group b x).card := by
  rw [slots,coeff_sum]
  simp only [coeff_Y,eq_comm (a := x),Finset.sum_boole,group]

theorem slots_range (b : Bool) : Band (w.slots b) 0 w.d := by
  intro x hx
  rw [w.slots_coeff,Nat.cast_ne_zero,← Nat.pos_iff_ne_zero,Finset.card_pos] at hx
  obtain ⟨i,hi⟩ := hx
  rw [← (w.mem_group.mp hi).2]
  exact w.start_range i

theorem count : mass (w.slots false) + mass (w.slots true) = k := by
  simp only [slots,ids,map_sum,mass_Y,Finset.sum_const,nsmul_eq_mul,mul_one]
  rw [← Nat.cast_add]
  exact congrArg Nat.cast (by simpa using
    (Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i => (w.p i).y = false)))

theorem partition (V W : Series) :
    (∑ i, Y (w.p i).t.im * (if (w.p i).y then W else V)) =
      w.slots false * V + Y w.H * w.slots true * W := by
  simp only [slots,ids,Finset.sum_filter,Finset.mul_sum,Finset.sum_mul]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  cases h : (w.p i).y
  · simp [start,h]
  · simp [start,h,Y_mul]

theorem horizontal : w.slots false * J w.P - Y w.H * w.slots true * rev (J w.P) = 1 := by
  have h := J_sum w.tile w.region
  simp only [Pose.J_image _ w.shape,w.partition,J_T,mul_neg,← sub_eq_add_neg] at h
  exact h

theorem oblique : w.slots false * U w.P + Y w.H * w.slots true * rev (U w.P) = 1-Y 1 := by
  have h := U_sum w.tile w.region
  simp only [Pose.U_image,w.partition,U_T] at h
  exact h

theorem J_range : Band (J w.P) 0 w.H := by
  intro x hx
  obtain ⟨z,hz,_,_,_,rfl,_⟩ := J_pair w.shape hx
  exact w.heights z hz

theorem J_high : (J w.P).coeff w.H = 0 := by
  by_contra hn
  obtain ⟨z,hz,y,hy,hne,he,he'⟩ := J_pair w.shape hn
  exact hne ((w.unique_high _ hy he').trans (w.unique_high _ hz he).symm)

theorem base_total : (w.slots false).coeff 0 * (J w.P).coeff 0 = 1 := by
  have h := congrArg (fun f : Series => f.coeff 0) w.horizontal
  rw [mul_comm (Y w.H) (w.slots true),mul_assoc (w.slots true)] at h
  simpa only [AddMonoidAlgebra.coeff_sub_apply,(w.slots_range false).at_zero w.J_range,
    (w.slots_range true).at_zero w.J_range.reflect,coeff_Y_mul,coeff_rev,zero_sub,
    neg_neg,w.J_high,mul_zero,sub_zero,AddMonoidAlgebra.coeff_one_zero] using h

theorem base_pos : 0 < (w.slots false).coeff 0 := by
  have hn := left_ne_zero_of_mul (w.base_total.trans_ne one_ne_zero)
  rw [w.slots_coeff] at *
  exact lt_of_le_of_ne (by positivity) hn.symm

theorem no_inverted_top {i : Fin k} (hi : w.start i = w.d) : (w.p i).y = false := by
  by_contra! hn
  have hy : (w.p i).y = true := by simpa using hn
  have hj := right_ne_zero_of_mul (w.base_total.trans_ne one_ne_zero)
  obtain ⟨z,hz,v,hv,hne,he,he'⟩ := J_pair w.shape hj
  have h (u : ℂ) (hu : u ∈ w.P) (hx : u.im = 0) : (w.p i).iso u = I := by
    apply at_top (w.placed i hu)
    rw [w.backward hy,hi,d,hx]
    ring
  exact hne ((w.p i).iso.injective ((h v hv he').trans (h z hz he).symm))

theorem no_apex : (w.slots true).coeff w.d = 0 := by
  rw [w.slots_coeff]
  have h : w.group true w.d = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro i hi
    have hh := w.mem_group.mp hi
    exact Bool.false_ne_true ((w.no_inverted_top hh.2).symm.trans hh.1)
  simp [h]

theorem apex_pos : 0 < (w.slots false).coeff w.d := by
  obtain ⟨i,hi⟩ := w.apex_hit
  have hs := w.start_top hi
  rw [w.slots_coeff,Nat.cast_pos,Finset.card_pos]
  exact ⟨i,w.mem_group.mpr ⟨w.no_inverted_top hs,hs⟩⟩

theorem top_same {i j : Fin k} (hi : i ∈ w.group false w.d) (hj : j ∈ w.group false w.d)
    (he : (w.p i).x = (w.p j).x) : i = j := by
  have h {l} (hl : l ∈ w.group false w.d) : (w.p l).iso w.high = I := by
    apply at_top (w.placed l w.high_mem)
    obtain ⟨hh,hs⟩ := w.mem_group.mp hl
    rw [w.forward hh,hs,w.high_im,d]
    ring
  exact w.injective (Pose.eq_of_eval he
    ((w.mem_group.mp hi).1.trans (w.mem_group.mp hj).1.symm) ((h hi).trans (h hj).symm))

theorem apex_bound : (w.slots false).coeff w.d ≤ 2 := by
  have h : Injective (fun i : ↥(w.group false w.d) => (w.p i).x) :=
    fun i j he => Subtype.ext (w.top_same i.property j.property he)
  have hc := Fintype.card_le_of_injective _ h
  rw [Fintype.card_coe,Fintype.card_bool] at hc
  rw [w.slots_coeff]
  exact_mod_cast hc

theorem apex_unique (hd : w.direct) : (w.slots false).coeff w.d ≤ 1 := by
  rw [w.slots_coeff,Nat.cast_le_one,Finset.card_le_one]
  intro i hi j hj
  exact w.top_same hi hj (by rw [hd i,hd j,(w.mem_group.mp hi).1,(w.mem_group.mp hj).1])

end Poly.TriAxis.Raised
