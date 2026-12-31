import Rounding
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.Complex.Isometry

/-! 草稿，不属于任何 Lake 工程。families/两组旋转.md 定理 1 的数据骨架。
说明见 `families/形式化评估/README.md` 第 7 节。 -/

open Rounding Set Complex

namespace FamSkel

noncomputable def zeta (n : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / n)

theorem zeta_prim (n : ℕ) [NeZero n] : IsPrimitiveRoot (zeta n) n :=
  Complex.isPrimitiveRoot_exp n (NeZero.ne n)

theorem toCircle_eq (n : ℕ) [NeZero n] (j : ZMod n) :
    ((ZMod.toCircle j : Circle) : ℂ) = zeta n ^ j.val := by
  rw [ZMod.toCircle_apply, zeta, ← Complex.exp_natCast_mul]
  congr 1
  ring

theorem zeta_add_val (n : ℕ) [NeZero n] (j k : ZMod n) :
    zeta n ^ (j + k).val = zeta n ^ j.val * zeta n ^ k.val := by
  rw [← toCircle_eq, ← toCircle_eq, ← toCircle_eq, AddChar.map_add_eq_mul, Circle.coe_mul]

/-- The rotation representation of `H = ℤ/n`. -/
noncomputable def rot (n : ℕ) [NeZero n] : Multiplicative (ZMod n) →* (ℂ ≃ₗᵢ[ℝ] ℂ) :=
  rotation.comp (ZMod.toCircle (N := n)).toMonoidHom

theorem rot_apply (n : ℕ) [NeZero n] (h : Multiplicative (ZMod n)) (z : ℂ) :
    rot n h z = zeta n ^ (Multiplicative.toAdd h).val * z := by
  rw [← toCircle_eq]
  exact rotation_apply _ z

theorem rot_injective (n : ℕ) [NeZero n] : Function.Injective (rot n) :=
  fun _ _ hab => ZMod.injective_toCircle (rotation_injective hab)

theorem rot_direct (n : ℕ) [NeZero n] (h : Multiplicative (ZMod n)) :
    ∃ c : ℂ, ∀ z, rot n h z = c * z :=
  ⟨_, rot_apply n h⟩

/-- `ℤ/n` acts on the labels `ℤ/p` through reduction. -/
instance actMod (n p : ℕ) [Fact (p ∣ n)] : MulAction (Multiplicative (ZMod n)) (ZMod p) :=
  MulAction.compHom (ZMod p)
    (AddMonoidHom.toMultiplicative (ZMod.castHom (Fact.out : p ∣ n) (ZMod p)).toAddMonoidHom)

theorem smul_mod (n p : ℕ) [Fact (p ∣ n)] (h : Multiplicative (ZMod n)) (s : ZMod p) :
    h • s = ZMod.castHom (Fact.out : p ∣ n) (ZMod p) (Multiplicative.toAdd h) + s := rfl

theorem pretrans (n p : ℕ) [NeZero n] [NeZero p] [Fact (p ∣ n)] :
    MulAction.IsPretransitive (Multiplicative (ZMod n)) (ZMod p) := by
  refine ⟨fun s s' => ⟨Multiplicative.ofAdd (((s' - s).val : ℕ) : ZMod n), ?_⟩⟩
  rw [smul_mod, toAdd_ofAdd, map_natCast, ZMod.natCast_zmod_val, sub_add_cancel]

theorem card_stab (n p : ℕ) [NeZero n] [NeZero p] [Fact (p ∣ n)] (s : ZMod p) :
    Nat.card (MulAction.stabilizer (Multiplicative (ZMod n)) s) = n / p := by
  have := pretrans n p
  have h1 := Subgroup.card_mul_index (MulAction.stabilizer (Multiplicative (ZMod n)) s)
  rw [MulAction.index_stabilizer_of_transitive, Nat.card_zmod] at h1
  have h2 : Nat.card (Multiplicative (ZMod n)) = n := by
    rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
  rw [h2] at h1
  exact (Nat.div_eq_of_eq_mul_left (NeZero.pos p) h1.symm).symm

theorem regular (n : ℕ) (i j : ZMod n) : ∃! g : Multiplicative (ZMod n), g • i = j := by
  refine ⟨Multiplicative.ofAdd (j - i), ?_, fun g hg => ?_⟩
  · show j - i + i = j
    abel
  · have h1 : Multiplicative.toAdd g + i = j := hg
    apply Multiplicative.toAdd.injective
    rw [toAdd_ofAdd, ← h1]
    abel

variable (n p q : ℕ) [NeZero n] [Fact (p ∣ n)] [Fact (q ∣ n)] (t : ℂ)

noncomputable def vec (j : ZMod n) : cyclotomicGroup t (zeta n) :=
  ⟨t * zeta n ^ j.val, AddSubgroup.subset_closure ⟨j.val, rfl⟩⟩

/-- `p` source layers (copies of `X`), `q` target layers (copies of `Y`),
edge `j` from layer `j mod p` to layer `j mod q` with vector `t ζ^j`. -/
noncomputable def pat (X Y : Set ℂ) :
    Pattern (cyclotomicGroup t (zeta n)) (ZMod n) (ZMod p) (ZMod q) where
  src j := ZMod.castHom (Fact.out : p ∣ n) (ZMod p) j
  dst j := ZMod.castHom (Fact.out : q ∣ n) (ZMod q) j
  v := vec n t
  source _ := X
  target _ := Y
  legal j := X ∩ {x | x + t * zeta n ^ j.val ∈ Y}
  ends _ _ hx := hx

theorem rot_mem (h : Multiplicative (ZMod n)) {a : ℂ} (ha : a ∈ cyclotomicGroup t (zeta n)) :
    rot n h a ∈ cyclotomicGroup t (zeta n) := by
  rw [rot_apply, ← Orbit.cyclotomic_rotate (NeZero.pos n) (zeta_prim n) t
    (Multiplicative.toAdd h).val]
  exact AddSubgroup.mem_map_of_mem _ ha

noncomputable def sym (X Y D : Set ℂ)
    (hD : ∀ h x, rot n h x ∈ D ↔ x ∈ D)
    (hDΓ : ∀ x ∈ D, ∀ a : cyclotomicGroup t (zeta n), x + (a : ℂ) ∈ D)
    (hX : ∀ h, ∀ x ∈ D, rot n h x ∈ X ↔ x ∈ X)
    (hY : ∀ h, ∀ x ∈ D, rot n h x ∈ Y ↔ x ∈ Y) :
    (pat n p q t X Y).Symmetry (Multiplicative (ZMod n)) D :=
  Pattern.Symmetry.linear (pat n p q t X Y) D (rot n)
    (fun h _ ha => rot_mem n t h ha) hD
    (fun h i => by
      show ZMod.castHom _ (ZMod p) (Multiplicative.toAdd h + i) = _
      rw [map_add]; rfl)
    (fun h i => by
      show ZMod.castHom _ (ZMod q) (Multiplicative.toAdd h + i) = _
      rw [map_add]; rfl)
    (fun h i => by
      show t * zeta n ^ (Multiplicative.toAdd h + i).val = rot n h (t * zeta n ^ i.val)
      rw [rot_apply, zeta_add_val]; ring)
    (fun h _ x hx => hX h x hx)
    (fun h _ x hx => hY h x hx)
    (fun h i x hx => by
      show rot n h x ∈ X ∧ rot n h x + t * zeta n ^ (Multiplicative.toAdd h + i).val ∈ Y ↔
        x ∈ X ∧ x + t * zeta n ^ i.val ∈ Y
      have e : rot n h x + t * zeta n ^ (Multiplicative.toAdd h + i).val =
          rot n h (x + t * zeta n ^ i.val) := by
        rw [map_add, rot_apply n h (t * _), zeta_add_val]; ring
      have hm : x + t * zeta n ^ i.val ∈ D := hDΓ x hx (vec n t i)
      rw [e, hX h x hx, hY h _ hm])

theorem hyp (X Y D : Set ℂ) (ht : t ≠ 0) (hn : 4 ≤ n.totient)
    (hD : ∀ h x, rot n h x ∈ D ↔ x ∈ D)
    (hDΓ : ∀ x ∈ D, ∀ a : cyclotomicGroup t (zeta n), x + (a : ℂ) ∈ D)
    (hX : ∀ h, ∀ x ∈ D, rot n h x ∈ X ↔ x ∈ X)
    (hY : ∀ h, ∀ x ∈ D, rot n h x ∈ Y ↔ x ∈ Y)
    (hae : ∀ᵐ x ∂MeasureTheory.volume, x ∈ D)
    (hc : (pat n p q t X Y).PeriodCover D) (hp : (pat n p q t X Y).BoundedPaths D) :
    (sym n p q t X Y D hD hDΓ hX hY).Hypotheses (n.totient - 2) :=
  Pattern.Symmetry.Hypotheses.cyclotomic _ (NeZero.pos n) (zeta_prim n) ht hn hae
    (rot_injective n) hc hp

/-- The conditional assembly: every hypothesis of `exact_parent` resolves for this
instantiation (instances included). -/
theorem conditional [NeZero p] [NeZero q] (X Y D A : Set ℂ) {R : ℝ} (hR : R ≠ 0) (ht : t ≠ 0)
    (hn : 4 ≤ n.totient)
    (hD : ∀ h x, rot n h x ∈ D ↔ x ∈ D)
    (hDΓ : ∀ x ∈ D, ∀ a : cyclotomicGroup t (zeta n), x + (a : ℂ) ∈ D)
    (hX : ∀ h, ∀ x ∈ D, rot n h x ∈ X ↔ x ∈ X)
    (hY : ∀ h, ∀ x ∈ D, rot n h x ∈ Y ↔ x ∈ Y)
    (hae : ∀ᵐ x ∂MeasureTheory.volume, x ∈ D)
    (hc : (pat n p q t X Y).PeriodCover D) (hp : (pat n p q t X Y).BoundedPaths D)
    (hXp : Tiling.Polygons X) (hYp : Tiling.Polygons Y)
    (hw : (sym n p q t X Y D hD hDΓ hX hY).Witness)
    {w : ZMod n → ℂ → ℝ} (hr : Pattern.Symmetry.Weights (pat n p q t X Y) D w)
    (hne : A.Nonempty) (hcov : X ∪ Y = Tiling.dilate R A)
    (hdisj : Disjoint (interior X) (interior Y)) :
    Tiling.Dissects A (n / p + n / q) := by
  have := cyclotomic_finite (NeZero.pos n) (zeta_prim n) t
  have sh (U : Set ℂ) : Tiling.shift 0 U = U := by
    ext x; simp [Tiling.shift]
  refine (sym n p q t X Y D hD hDΓ hX hY).exact_parent
    (hyp n p q t X Y D ht hn hD hDΓ hX hY hae hc hp) (regular n) (fun _ => hXp) (fun _ => hYp)
    hw hr 0 (IsometryEquiv.refl ℂ) (IsometryEquiv.refl ℂ) hne hR ?_ ?_ ?_
  · change id '' Tiling.shift 0 X ∪ id '' Tiling.shift 0 Y = _
    rw [image_id, image_id, sh, sh, hcov]
  · change Disjoint (interior (id '' Tiling.shift 0 X)) (interior (id '' Tiling.shift 0 Y))
    rw [image_id, image_id, sh, sh]
    exact hdisj
  · rw [card_stab, card_stab]

/-- `ζ - 1` is a unit of `ℤ[ζ]` (not merely of `ℂ`) when `n` is not a prime power. -/
theorem unit_in_ring (n : ℕ) [NeZero n] (hn : 1 < n) (hn' : ¬ IsPrimePow n) :
    ∃ u ∈ Algebra.adjoin ℤ ({zeta n} : Set ℂ), (zeta n - 1) * u = 1 := by
  let R := Algebra.adjoin ℤ ({zeta n} : Set ℂ)
  let z : R := ⟨zeta n, Algebra.subset_adjoin rfl⟩
  have hz : IsPrimitiveRoot z n := IsPrimitiveRoot.coe_submonoidClass_iff.mp (zeta_prim n)
  obtain ⟨u, hu⟩ := hz.isUnit_sub_one_of_not_isPrimePow hn hn'
  refine ⟨((u⁻¹ : Rˣ) : R), ((u⁻¹ : Rˣ) : R).2, ?_⟩
  have h1 : ((z - 1) * ((u⁻¹ : Rˣ) : R) : R) = 1 := by rw [← hu, Units.mul_inv]
  have h2 := congrArg Subtype.val h1
  simpa [z] using h2

end FamSkel

#print axioms FamSkel.conditional
#print axioms FamSkel.unit_in_ring
