module

public import Poly.TriAxisSeries

@[expose] public section

/-! The signed endpoints of translated angular records cannot reproduce
the middle interval of a half-turn. A support argument gives uniqueness
over the group algebra, including the hexagonal case. -/

noncomputable section
namespace Poly.Rotation.Angular
open TriAxis AddMonoidAlgebra

variable {A B U V U' V' : Series} {a b x : ℝ}

/-- The allowed translations are strictly between the two boundary
directions. Their total signed multiplicity is integral. -/
structure Narrow (a : ℝ) (U : Series) : Prop where
  band : Band U 0 a
  left : U.coeff 0 = 0
  right : U.coeff a = 0
  integer : ∃ m : ℤ, mass U = m

namespace Narrow

theorem zero (a : ℝ) : Narrow a 0 :=
  ⟨fun _ h => (h rfl).elim,rfl,rfl,⟨0,by simp⟩⟩

theorem point (hx : 0 < x) (ha : x < a) : Narrow a (Y x) := by
  refine ⟨?_,?_,?_,⟨1,by simp⟩⟩
  · intro y hy
    have he : y = x := by_contra fun h => hy (by rw [coeff_Y,ite_eq_right h])
    rw [he]
    exact ⟨hx.le,ha.le⟩
  · rw [coeff_Y,ite_eq_right hx.ne]
  · rw [coeff_Y,ite_eq_right ha.ne']

theorem add (h : Narrow a U) (g : Narrow a V) : Narrow a (U+V) := by
  obtain ⟨u,hu⟩ := h.integer
  obtain ⟨v,hv⟩ := g.integer
  exact ⟨h.band.add g.band,by simp [h.left,g.left],by simp [h.right,g.right],
    u+v,by simp [hu,hv]⟩

theorem neg (h : Narrow a U) : Narrow a (-U) := by
  obtain ⟨u,hu⟩ := h.integer
  exact ⟨fun x hx => h.band x (by simpa using hx),by simp [h.left],by simp [h.right],
    -u,by simp [hu]⟩

theorem sub (h : Narrow a U) (g : Narrow a V) : Narrow a (U-V) := by
  rw [sub_eq_add_neg]
  exact h.add g.neg

theorem reflect (h : Narrow a U) : Narrow a (Y a * rev U) :=
  ⟨h.band.reflect,by simp [h.right],by simp [h.left],by simpa using h.integer⟩

end Narrow

/-- All finite signed combinations of the two kinds of isolated contact,
with the harmless relaxation to real coefficients of integral total. -/
def contacts (a : ℝ) (A B : Series) : AddSubgroup Series where
  carrier := {S | ∃ U V, Narrow a U ∧ Narrow a V ∧ U*A + V*B = S}
  zero_mem' := ⟨0,0,Narrow.zero a,Narrow.zero a,by simp⟩
  add_mem' := by
    rintro _ _ ⟨u,v,hu,hv,rfl⟩ ⟨x,y,hx,hy,rfl⟩
    exact ⟨u+x,v+y,hu.add hx,hv.add hy,by ring⟩
  neg_mem' := by
    rintro _ ⟨u,v,hu,hv,rfl⟩
    exact ⟨-u,-v,hu.neg,hv.neg,by ring⟩

theorem in_contacts (hx : 0 < x) (ha : x < a) (s : Bool) :
    Y x * (if s then B else A) ∈ contacts a A B := by
  cases s
  · exact ⟨Y x,0,Narrow.point hx ha,Narrow.zero a,by simp⟩
  exact ⟨0,Y x,Narrow.zero a,Narrow.point hx ha,by simp⟩

/-- If the longer binomial divides the shorter binomial times an
internal record, extremal terms of the product force the record to vanish. -/
private theorem eliminate (ha : 0 < a) (hb : a < b) (h : Narrow a U)
    (he : (Y b-1)*V = (Y b-Y a)*U) : U = 0 := by
  have hb' := ha.trans hb
  have coeff_one_apply (t : ℝ) : (1:Series).coeff t = if t = 0 then 1 else 0 := by
    rw [← Y_zero,coeff_Y]
  have hD : Band (Y b-1) 0 b := by
    intro x hx
    by_cases hx' : x = 0
    · subst x; exact ⟨le_rfl,hb'.le⟩
    by_cases he' : x = b
    · subst x; exact ⟨hb'.le,le_rfl⟩
    exact (hx (by simp [coeff_Y,he',coeff_one_apply,hx'])).elim
  have hR : Band (Y b-Y a) a b := by
    intro x hx
    by_cases hx' : x = a
    · subst x; exact ⟨le_rfl,hb.le⟩
    by_cases he' : x = b
    · subst x; exact ⟨hb.le,le_rfl⟩
    exact (hx (by simp [coeff_Y,he',hx'])).elim
  have h₀ : (Y b-1).coeff 0 ≠ 0 := by simp [coeff_Y,hb'.ne]
  have h₁ : (Y b-1).coeff b ≠ 0 := by simp [coeff_Y,coeff_one_apply,hb'.ne']
  have h' : Band V a a := hD.factor h₀ h₁ (by rw [he]; simpa using hR.mul h.band)
  have hv : V.coeff a = 0 := by
    have hlow := congrArg (fun f : Series => f.coeff a) he
    have hleft : ((Y b-1)*V).coeff a = (Y b-1).coeff 0 * V.coeff a := by simpa using hD.lo h'
    have hright : ((Y b-Y a)*U).coeff a = (Y b-Y a).coeff a * U.coeff 0 :=
      by simpa using hR.lo h.band
    change ((Y b-1)*V).coeff a = ((Y b-Y a)*U).coeff a at hlow
    rw [hleft,hright,h.left,mul_zero] at hlow
    exact (mul_eq_zero.mp hlow).resolve_left h₀
  have hv' : V = 0 := by
    apply series_ext
    intro x
    rcases lt_trichotomy x a with hx | rfl | hx
    · exact h'.zero (.inl hx)
    · exact hv
    exact h'.zero (.inr hx)
  rw [hv',mul_zero] at he
  have hn : Y b - Y a ≠ 0 := series_ne (x := b) (by simp [coeff_Y,hb.ne'])
  exact (mul_eq_zero.mp he.symm).resolve_left hn

theorem unique (ha : 0 < a) (hb : a < b) (hd : A+B = Y b - 1)
    (hu : Narrow a U) (hv : Narrow a V) (hu' : Narrow a U') (hv' : Narrow a V')
    (he : U*A+V*B = Y b-Y a) (he' : U'*A+V'*B = Y b-Y a) : U = U' ∧ V = V' := by
  have h₁ : (U-V)*A + V*(Y b-1) = Y b-Y a := by rw [← hd,← he]; ring
  have h₂ : (U'-V')*A + V'*(Y b-1) = Y b-Y a := by rw [← hd,← he']; ring
  have h := eliminate ha hb ((hu.sub hv).sub (hu'.sub hv')) (V := V'*(U-V)-V*(U'-V')) (by
    linear_combination (U-V)*h₂ - (U'-V')*h₁)
  have hp := sub_eq_zero.mp h
  have hq : V*(Y b-1) = V'*(Y b-1) := by rw [hp] at h₁; exact add_left_cancel (h₁.trans h₂.symm)
  have hn : Y b-1 ≠ 0 := series_ne (x := 0) (by simp [coeff_Y,(ha.trans hb).ne])
  have hV := mul_right_cancel₀ hn hq
  rw [hV] at hp
  exact ⟨sub_left_inj.mp hp,hV⟩

/-- Reflection gives a second expression. By uniqueness its two records
are interchanged, making their totals equal. Their first moments would
then force an integer strictly between zero and one. -/
theorem obstruction (ha : 0 < a) (hb : a < b) (hd : A+B = Y b-1)
    (hR : B = -Y b*rev A) (hA : mass A = 0) : Y b-Y a ∉ contacts a A B := by
  rintro ⟨U,V,hu,hv,he⟩
  have hR' : A = -Y b * rev B := by
    rw [hR,map_mul,map_neg,rev_Y,rev_rev]
    simp [← mul_assoc,Y_mul]
  have he' : Y a * rev V * A + Y a * rev U * B = Y b-Y a := by
    have heq := congrArg (fun f => -Y a * Y b * rev f) he
    simp only [map_sub,map_add,map_mul,rev_Y] at heq
    calc
      _ = -Y a * Y b * (rev U * rev A + rev V * rev B) := by
        conv_lhs =>
          lhs; rhs; rw [hR']
        conv_lhs =>
          rhs; rhs; rw [hR]
        ring
      _ = _ := by
        rw [heq,mul_sub]
        have hl : -Y a * Y b * Y (-b) = -Y a := by simp [Y_mul]
        have hr : -Y a * Y b * Y (-a) = -Y b := by rw [mul_right_comm]; simp [Y_mul]
        rw [hl,hr]
        ring
  have huv := (unique ha hb hd hu hv hv.reflect hu.reflect he he').1
  have hM : mass U = mass V := by rw [huv]; simp
  have hB : mass B = 0 := by simp [hR,hA]
  have hd' := congrArg (fun f => mass (deriv f)) hd
  have he'' := congrArg (fun f => mass (deriv f)) he
  simp only [deriv_add,deriv_sub,deriv_mul,deriv_Y,deriv_one,map_add,map_sub,map_mul,
    mass_Y,mass_C,hA,hB,mul_zero,zero_add,mul_one,sub_zero,hM] at hd' he''
  obtain ⟨j,hj⟩ := hv.integer
  have heq : (j:ℝ)*b = b-a := by
    rw [← mul_add,hd'] at he''
    rwa [← hj]
  have hj' : (0:ℝ) < j := pos_of_mul_pos_left (heq.symm ▸ sub_pos.mpr hb) (ha.trans hb).le
  have hj₀ : 0 < j := by exact_mod_cast hj'
  have hj₁ : (1:ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
  linarith [mul_le_mul_of_nonneg_right hj₁ (ha.trans hb).le]

end Poly.Rotation.Angular
