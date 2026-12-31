module

public import Poly.HexPlaneStrip
public import Poly.HexStripLift

@[expose] public section

/-! Nondegenerate parallelograms, their edge increments and lifted coordinates. -/

noncomputable section
namespace Poly.HexStrip
open Set Hepta Complex

variable {u v p d : ℂ}

def paraLin (u v : ℂ) : (ℝ × ℝ) →ₗ[ℝ] ℂ where
  toFun z := z.1 • u + z.2 • v
  map_add' a b := by rw [Prod.fst_add,Prod.snd_add,add_smul,add_smul]; abel
  map_smul' r z := by
    simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul,smul_add,mul_smul,RingHom.id_apply]

theorem paraLin_bijective (hu : u ≠ 0) (hv : height u v ≠ 0) :
    Function.Bijective (paraLin u v) := by
  constructor
  · intro z w he
    change z.1 • u + z.2 • v = w.1 • u + w.2 • v at he
    have h := congrArg (height u) he
    simp only [map_add,map_smul,height_self,mul_zero,zero_add,smul_eq_mul] at h
    have h₂ := mul_right_cancel₀ hv h
    rw [h₂,add_left_inj] at he
    exact Prod.ext (smul_left_injective ℝ hu he) h₂
  · intro z
    let b := height u z / height u v
    have h : height u z = height u (b • v) := by
      rw [map_smul,smul_eq_mul,show b * height u v = _ from div_mul_cancel₀ _ hv]
    obtain ⟨a,ha⟩ := (height_eq hu).mp h
    refine ⟨(a,b), ?_⟩
    change a • u + b • v = z
    exact (add_comm _ _).trans ha.symm

def paraBasis (hu : u ≠ 0) (hv : height u v ≠ 0) : (ℝ × ℝ) ≃L[ℝ] ℂ :=
  (LinearEquiv.ofBijective (paraLin u v) (paraLin_bijective hu hv)).toContinuousLinearEquiv

def paraMap (p : ℂ) (hu : u ≠ 0) (hv : height u v ≠ 0) : (ℝ × ℝ) ≃ₜ ℂ :=
  (paraBasis hu hv).toHomeomorph.trans (IsometryEquiv.addLeft p).toHomeomorph

theorem paraMap_apply (p : ℂ) (hu : u ≠ 0) (hv : height u v ≠ 0) (z : ℝ × ℝ) :
    paraMap p hu hv z = p + z.1 • u + z.2 • v := (add_assoc ..).symm

theorem para_image (p : ℂ) (hu : u ≠ 0) (hv : height u v ≠ 0) :
    para p u v = paraMap p hu hv '' (Icc (0:ℝ) 1 ×ˢ Icc 0 1) := by
  ext z
  constructor
  · rintro ⟨a,ha,b,hb,rfl⟩
    exact ⟨(a,b),⟨ha,hb⟩,paraMap_apply p hu hv _⟩
  · rintro ⟨⟨a,b⟩,⟨ha,hb⟩,rfl⟩
    exact ⟨a,ha,b,hb,paraMap_apply p hu hv _⟩

theorem para_interior (p : ℂ) (hu : u ≠ 0) (hv : height u v ≠ 0) :
    interior (para p u v) = paraMap p hu hv '' (Ioo (0:ℝ) 1 ×ˢ Ioo 0 1) := by
  rw [para_image p hu hv, ← Homeomorph.image_interior,interior_prod_eq,interior_Icc]

theorem para_cell (p : ℂ) (hu : u ≠ 0) (hv : height u v ≠ 0) : Cell (para p u v) := by
  constructor
  · let V : Set (ℝ × ℝ) := ({0,1} : Set ℝ) ×ˢ ({0,1} : Set ℝ)
    have hf : V.Finite := ((finite_singleton _).insert _).prod ((finite_singleton _).insert _)
    refine ⟨_,(hf.image (paraLin u v)).image (IsometryEquiv.addLeft p),?_⟩
    dsimp only [V]
    rw [← iso_hull,← LinearMap.image_convexHull,convexHull_prod,
      convexHull_pair,segment_eq_Icc zero_le_one, image_image, para_image p hu hv]
    rfl
  · rw [para_interior p hu hv]
    exact ((nonempty_Ioo.mpr zero_lt_one).prod (nonempty_Ioo.mpr zero_lt_one)).image _

theorem para_vertices (p u v : ℂ) :
    p ∈ para p u v ∧ p+u ∈ para p u v ∧ p+v ∈ para p u v ∧ p+u+v ∈ para p u v := by
  have h0 : (0:ℝ) ∈ Icc 0 1 := ⟨le_rfl,zero_le_one⟩
  have h1 : (1:ℝ) ∈ Icc 0 1 := ⟨zero_le_one,le_rfl⟩
  exact ⟨⟨0,h0,0,h0,by simp⟩,⟨1,h1,0,h0,by simp⟩,⟨0,h0,1,h1,by simp⟩,
    ⟨1,h1,1,h1,by simp⟩⟩

end Poly.HexStrip
