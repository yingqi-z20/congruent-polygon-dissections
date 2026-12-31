module

public import Poly.OctBoundaryOuter

@[expose] public section

/-! The row products commute in the quotient by the center. Arbitrary
lifts to the original group leave a central discrepancy on each edge.
It is a difference of weights depending only on direction and endpoint. -/

noncomputable section
namespace Poly.HexStrip.Rows.Oct
open Set Hepta
variable {k m : ℕ} {R : Rows 4 k m} {D : R.PerpData} {G : Type} [Group G]
  (O : OddData D) (g : Dir → G)

abbrev Q (G : Type) [Group G] := G ⧸ Subgroup.center G

def proj : G →* Q G := QuotientGroup.mk' (Subgroup.center G)

def sectionQ : Q G → G := Function.surjInv (QuotientGroup.mk'_surjective (Subgroup.center G))

theorem proj_section (x : Q G) : proj (sectionQ x) = x :=
  Function.rightInverse_surjInv (QuotientGroup.mk'_surjective (Subgroup.center G)) x

theorem proj_one (x : G) : proj x = 1 ↔ x ∈ Subgroup.center G :=
  QuotientGroup.eq_one_iff x

theorem proj_flat (z : Dir → G) (h : Relations g z O.word) :
    Flat O (proj ∘ g) := by
  intro s
  have hz : proj (z (R.axis s)) = 1 := (proj_one _).mpr
    (Subgroup.mem_center_iff.mpr fun a => (h.central _ a).eq.symm)
  have hp : proj (runTo O g s m) = runTo O (proj ∘ g) s m := by
    rw [runTo,runTo,map_list_prod,List.map_map]
    congr 2
  have hw : proj (wide D g s) = wide D (proj ∘ g) s := map_zpow ..
  simpa only [map_mul,hz,hp,hw,one_mul] using congrArg proj (run_last O g s z h)

scoped instance centerComm : CommGroup ↥(Subgroup.center G) :=
  { (inferInstance : Group ↥(Subgroup.center G)) with
    mul_comm := fun x y => Subtype.ext (Subgroup.mem_center_iff.mp y.property x) }

abbrev C (G : Type) [Group G] := Additive ↥(Subgroup.center G)
def out (x : C G) : G := x.toMul.val

theorem out_inj : Function.Injective (out (G := G)) :=
  fun _ _ e => Additive.toMul.injective (Subtype.ext e)

theorem out_comm (x : C G) (y : G) : y * out x = out x * y :=
  Subgroup.mem_center_iff.mp x.toMul.property y

@[simp] theorem out_zero : out (0 : C G) = 1 := rfl
theorem out_add (x y : C G) : out (x+y) = out x * out y := rfl
theorem out_neg (x : C G) : out (-x) = (out x)⁻¹ := rfl

def remQ (a : G) : C G :=
  Additive.ofMul ⟨sectionQ (proj a) * a⁻¹,(proj_one _).mp
    (by rw [map_mul,proj_section,map_inv,mul_inv_cancel])⟩

theorem out_rem {x y : G} (h : proj x = proj y) :
    out (remQ y - remQ x) = x*y⁻¹ := by
  rw [sub_eq_neg_add,out_add,out_neg]
  change (sectionQ (proj x) * x⁻¹)⁻¹ * (sectionQ (proj y) * y⁻¹) = x*y⁻¹
  rw [h,mul_inv_rev,inv_inv,mul_assoc,inv_mul_cancel_left]

def aux (D : R.PerpData) (g : Dir → G) (F : ℂ → G) (i : Dir) (x : ℂ) :=
  F x * (g i ^ D.point x i)⁻¹

theorem aux_step (D : R.PerpData) (g : Dir → G) (F : ℂ → G) (i : Dir) (x y : ℂ) :
    aux D g F i x * (aux D g F i y)⁻¹ = F x * travel D g i x y * (F y)⁻¹ := by
  rw [aux,aux,mul_inv_rev,inv_inv,travel,sub_eq_neg_add,zpow_add,zpow_neg]
  simp only [mul_assoc]

def Defect (D : R.PerpData) (g : Dir → G) (F : ℂ → G) (W : Dir → ℂ → C G)
    (i : Dir) (x y : ℂ) :=
  F x * travel D g i x y = out (W i y - W i x) * F y

theorem defect_exists (z : Dir → G) (h : Relations g z O.word) :
    ∃ (F : ℂ → G) (W : Dir → ℂ → C G), Edges R (Defect D g F W) := by
  obtain ⟨f,hf⟩ := transport O (proj ∘ g) (proj_flat O g z h)
  let F := sectionQ ∘ f
  have hF (x) : proj (F x) = f x := proj_section _
  refine ⟨F,fun i x => remQ (aux D g F i x),hf.imp ?_⟩
  intro i x y hxy
  have e : proj (travel D g i x y) = travel D (proj ∘ g) i x y := map_zpow ..
  have hp : proj (aux D g F i x) = proj (aux D g F i y) := by
    rw [← mul_inv_eq_one,← map_inv,← map_mul,aux_step,map_mul,map_mul,map_inv,
      hF,hF,e,← hxy,mul_inv_cancel_left,mul_inv_cancel]
  rw [Defect,out_rem hp,aux_step,inv_mul_cancel_right]

end Poly.HexStrip.Rows.Oct
