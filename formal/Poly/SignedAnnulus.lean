module

public import Poly.SignedSector
public import Poly.SignedFrame

@[expose] public section

/-! Equation (2) of `families/有符号分割.md`. The orbit sum removes
every rotation difference. We obtain an actual finite list of translation
terms and a finite exceptional family of affine lines. -/

noncomputable section
namespace Poly.Signed
open Set Hepta Complex Winding

variable {Γ : AddSubgroup ℂ} {p q n : ℕ}

def annulus (n p q : ℕ) : Set ℂ := frame n (radiusRatio p q) \ frame n 1

def imbalance (n p q : ℕ) : Fn := p • chi (frame n 1) - q • chi (annulus n p q)

theorem frame_balance (hn : 3 ≤ n) (he : Even n) (hs : Stable n Γ) (hq : 0 < q)
    (hC : (multiplier p q : ℂ) ∈ coeff n) (ha : small q ∈ Γ) :
    q • piece (swept Γ n) (frame n (radiusRatio p q)) =
      (p+q) • piece (swept Γ n) (frame n 1) := by
  have hr : (radiusRatio p q : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (zero_lt_one.trans_le (radius_ge p q)).ne'
  have h := sector hn he hs hq hC ha
  rw [piece,piece,← map_nsmul,← map_nsmul] at h
  have hu := orbit_project (by omega : 0 < n) h
  rwa [map_nsmul,map_nsmul,map_nsmul,map_nsmul,orbit_frame _ hn hr,
    orbit_frame _ hn one_ne_zero] at hu

theorem annulus_mem (hn : 3 ≤ n) (he : Even n) (hs : Stable n Γ) (hq : 0 < q)
    (hC : (multiplier p q : ℂ) ∈ coeff n) (ha : small q ∈ Γ) :
    imbalance n p q ∈ null ⊔ swept Γ n := by
  have h := frame_balance hn he hs hq hC ha
  rw [piece,piece] at h
  have heq : project (swept Γ n) (imbalance n p q) = 0 := by
    rw [imbalance,annulus,chi_diff (frame_subset hn (radius_ge p q)),map_sub,map_nsmul,
      map_nsmul,map_sub,nsmul_sub,h,add_nsmul]
    abel
  exact (QuotientAddGroup.eq_zero_iff _).mp heq

/-- The pointwise sum of a triangle and the negative of its translate,
over all rotations. The vertices here are genuine complex coordinates. -/
def Jump.term (j : Jump Γ) (n : ℕ) (z : ℂ) : ℤ :=
  ∑ i : Fin n, (chi (tri (root n^i.val*j.a) (root n^i.val*j.b) (root n^i.val*j.c)) z -
    chi (tri (root n^i.val*(j.a+j.t)) (root n^i.val*(j.b+j.t)) (root n^i.val*(j.c+j.t))) z)

theorem Jump.term_eq (j : Jump Γ) (n : ℕ) (z : ℂ) :
    orbit n j.diff z = j.term n z := by
  rw [orbit_jump,Finset.sum_apply]
  rfl

/-- Outside finitely many affine lines, the signed imbalance equals a
finite integer combination of whole rotation orbits of translations. -/
theorem annulus_identity (hn : 3 ≤ n) (he : Even n) (hs : Stable n Γ) (hq : 0 < q)
    (hC : (multiplier p q : ℂ) ∈ coeff n) (ha : small q ∈ Γ) :
    ∃ (ι : Type) (_ : Fintype ι) (j : ι → Jump Γ) (c : ι → ℤ),
      Off (fun z => (p:ℤ)*chi (frame n 1) z - (q:ℤ)*chi (annulus n p q) z =
        ∑ i, c i * (j i).term n z) := by
  obtain ⟨f,hf,g,hg,h⟩ := AddSubgroup.mem_sup.mp (annulus_mem hn he hs hq hC ha)
  obtain ⟨I,t,j,c,rfl⟩ := swept_repr hg
  refine ⟨I,t,j,c,Off.mono hf ?_⟩
  intro z hz
  have hz' := congrFun h z
  simp only [imbalance,Pi.add_apply,hz,zero_add,Pi.sub_apply,Pi.smul_apply,
    Finset.sum_apply,Jump.term_eq] at hz'
  simp only [nsmul_eq_mul,zsmul_eq_mul,Int.cast_id] at hz'
  exact hz'.symm

/-- The specialization t = (2 q d)⁻¹. In particular each translation
belongs to the integer span of the allowed root-of-unity steps. -/
theorem lattice_annulus (hn : 3 ≤ n) (he : Even n) (hq : 0 < q)
    (hC : (multiplier p q : ℂ) ∈ coeff n) {d : ℂ} (hd : d ∈ coeff n) (hd' : d ≠ 0) :
    ∃ (ι : Type) (_ : Fintype ι) (j : ι → Jump (lattice n (2*(q:ℂ)*d)⁻¹)) (c : ι → ℤ),
      Off (fun z => (p:ℤ)*chi (frame n 1) z - (q:ℤ)*chi (annulus n p q) z =
        ∑ i, c i * (j i).term n z) :=
  annulus_identity hn he (lattice_stable _ _) hq hC (small_mem hd hd' q)

end Poly.Signed
