module

public import Poly.SignedBasic

@[expose] public section

/-! Oriented triangle identities. Everything in this file holds before
modding out any motions, and no quadrilateral is required to be simple. -/

noncomputable section
namespace Poly.Signed
open Set Hepta Complex Winding

variable (R : AddSubgroup Fn) {a b c : ℂ}

def E (R : AddSubgroup Fn) (a b : ℂ) : Q R := project R (fun z => edge z a b)

theorem E_swap (x y : ℂ) : E R y x = -E R x y := by
  have he (z p : ℂ) : weight z (x-y) p = weight z (y-x) p := by
    have h : (x-y).re * det (x-y) (z-p) = (y-x).re * det (y-x) (z-p) := by
      simp only [det,sub_re,sub_im]
      ring
    rw [weight,weight,h]
  rw [E,E,← map_neg]
  congr 1
  funext z
  change edge z y x = -edge z x y
  rw [edge,edge,he,he,neg_sub]

@[simp] theorem E_self (x : ℂ) : E R x x = 0 := by simp [E,edge]; exact map_zero _

/-- A collinear triple needs no exceptional set, irrespective of order. -/
theorem E_add (h : det (b-a) (c-a) = 0) : E R a b + E R b c = E R a c := by
  by_cases hab : a = b
  · subst b; simp
  by_cases hbc : b = c
  · subst c; simp
  by_cases hac : a = c
  · subst c
    rw [E_swap R a b,E_self,add_neg_cancel]
  have ha := sub_ne_zero.mpr (Ne.symm hab)
  have hb := sub_ne_zero.mpr (Ne.symm hbc)
  have hc := sub_ne_zero.mpr (Ne.symm hac)
  have hh : det (c-b) (c-a) = 0 := by
    simp only [det,sub_re,sub_im] at h ⊢
    linear_combination -h
  rw [E,E,E,← map_add]
  congr 1
  funext z
  change edge z a b + edge z b c = edge z a c
  simp only [edge,weight_parallel ha hc h,weight_parallel hb hc hh]
  abel

private theorem A_edges_pos (hp : 0 < det (b-a) (c-a)) :
    A R a b c = E R a b + E R b c + E R c a := by
  rw [A_pos R hp,piece,E,E,E,← map_add,← map_add]
  apply project_off
  exact (Off.good hp).mono (fun _ hz => (Winding.triangle hp hz).symm)

theorem A_edges (a b c : ℂ) :
    A R a b c = E R a b + E R b c + E R c a := by
  rcases lt_trichotomy 0 (det (b-a) (c-a)) with hp|hp|hp
  · exact A_edges_pos R hp
  · rw [A_zero R hp.symm,E_add R hp.symm,E_swap R a c,add_neg_cancel]
  · have hn : 0 < det (c-a) (b-a) := by rw [det_swap]; exact neg_pos.mpr hp
    rw [A_swap R a c b,A_edges_pos R hn,E_swap R a b,E_swap R b c,E_swap R c a]
    abel

/-- The two diagonals have the same signed sum, including for self-crossing data. -/
theorem four (a b c d : ℂ) :
    A R a b c + A R a c d = A R a b d + A R b c d := by
  simp only [A_edges]
  rw [E_swap R a c,E_swap R b d]
  abel

theorem split_edge (a : ℂ) {b c d : ℂ} (h : det (d-b) (c-b) = 0) :
    A R a b c = A R a b d + A R a d c := by
  rw [four,A_zero R h,add_zero]

theorem A_reverse (a b c : ℂ) : A R c b a = -A R a b c := by
  rw [A_rotate R a c b,A_swap]

def T (R : AddSubgroup Fn) (u v : ℂ) := A R 0 u (u+v)

def B (R : AddSubgroup Fn) (u v : ℂ) := T R u v - T R v u

theorem B_swap (x y : ℂ) : B R y x = -B R x y := by rw [B,B,neg_sub]

@[simp] theorem B_self (x : ℂ) : B R x x = 0 := sub_self _

theorem B_tri (x y : ℂ) : B R x y = A R 0 x (x+y) + A R 0 (x+y) y := by
  rw [B,T,T,add_comm y x,A_swap R 0 y (x+y),sub_eq_add_neg]

theorem B_edges (x y : ℂ) : B R x y =
    E R 0 x + E R x (x+y) + E R (x+y) y + E R y 0 := by
  rw [B_tri,A_edges,A_edges,E_swap R 0 (x+y)]
  abel

end Poly.Signed
