module

public import Rounding.Pattern
public import Rounding.OrbitBasic

/-! Coordinate systems may be translated separately on each layer.
The group acts linearly on physical points x+p and by
x ↦ g x + (g p - p') on the computational coordinates. -/

@[expose] public section
noncomputable section
namespace Rounding.Pattern
variable {Γ : AddSubgroup ℂ} {I S T : Type} (P : Pattern Γ I S T)
    {H : Type} [Group H] [MulAction H I] [MulAction H S] [MulAction H T]

def actTag (h : H) : S ⊕ T ≃ S ⊕ T :=
  Equiv.sumCongr (MulAction.toPerm h) (MulAction.toPerm h)

@[simp] theorem actTag_inl (h : H) (s : S) :
    actTag h (Sum.inl s : S ⊕ T) = Sum.inl (h • s) := rfl

@[simp] theorem actTag_inr (h : H) (t : T) :
    actTag h (Sum.inr t : S ⊕ T) = Sum.inr (h • t) := rfl

@[simp] theorem actTag_one (t : S ⊕ T) : actTag (1 : H) t = t := by
  cases t <;> simp

theorem actTag_mul (h k : H) (t : S ⊕ T) :
    actTag (h * k) t = actTag h (actTag k t) := by
  cases t <;> simp [mul_smul]

structure Symmetry (H : Type) [Group H] [MulAction H I] [MulAction H S] [MulAction H T]
    (D : Set ℂ) where
  g : H →* (ℂ ≃ₗᵢ[ℝ] ℂ)
  p : S ⊕ T → ℂ
  δ : H → S ⊕ T → Γ
  delta : ∀ h a, (δ h a : ℂ) = g h (p a) - p (actTag h a)
  preserve : ∀ h (a : ℂ), a ∈ Γ → g h a ∈ Γ
  stable : ∀ h x, g h x ∈ D ↔ x ∈ D
  translated : ∀ h a x, g h x + (δ h a : ℂ) ∈ D ↔ x ∈ D
  src : ∀ (h : H) i, P.src (h • i) = h • P.src i
  dst : ∀ (h : H) i, P.dst (h • i) = h • P.dst i
  v : ∀ (h : H) i, g h (P.v i : ℂ) + (δ h (.inr (P.dst i)) : ℂ) =
    (δ h (.inl (P.src i)) : ℂ) + (P.v (h • i) : ℂ)
  source : ∀ h s x, x ∈ D → (g h x + (δ h (.inl s):ℂ) ∈ P.source (h • s) ↔ x ∈ P.source s)
  target : ∀ h t x, x ∈ D → (g h x + (δ h (.inr t):ℂ) ∈ P.target (h • t) ↔ x ∈ P.target t)
  legal : ∀ h i x, x ∈ D → (g h x + (δ h (.inl (P.src i)):ℂ) ∈ P.legal (h • i) ↔ x ∈ P.legal i)

namespace Symmetry
variable {P} {D : Set ℂ} (sym : P.Symmetry H D)

@[simp] theorem g_one (x : ℂ) : sym.g 1 x = x := by
  rw [map_one]
  rfl

theorem g_mul (h k : H) (x : ℂ) : sym.g (h * k) x = sym.g h (sym.g k x) := by
  rw [map_mul]
  rfl

/-- The restriction of the orthogonal action to Γ. -/
def rot (h : H) : Γ ≃+ Γ where
  toFun a := ⟨sym.g h a, sym.preserve h a a.property⟩
  invFun a := ⟨sym.g h⁻¹ a, sym.preserve h⁻¹ a a.property⟩
  left_inv a := by
    apply Subtype.ext
    change sym.g h⁻¹ (sym.g h a) = (a : ℂ)
    rw [← sym.g_mul, inv_mul_cancel, sym.g_one]
  right_inv a := by
    apply Subtype.ext
    change sym.g h (sym.g h⁻¹ a) = (a : ℂ)
    rw [← sym.g_mul, mul_inv_cancel, sym.g_one]
  map_add' a b := Subtype.ext (map_add (sym.g h) (a : ℂ) (b : ℂ))

@[simp] theorem coe_rot (h : H) (a : Γ) : (sym.rot h a : ℂ) = sym.g h (a : ℂ) := rfl

@[simp] theorem rot_one (a : Γ) : sym.rot 1 a = a := Subtype.ext (sym.g_one a)

theorem rot_mul (h k : H) (a : Γ) : sym.rot (h*k) a = sym.rot h (sym.rot k a) :=
  Subtype.ext (sym.g_mul h k a)

/-- Mathlib writes composition of additive automorphisms additively. -/
def rotHom : H →* Multiplicative (AddAut Γ) where
  toFun h := Multiplicative.ofAdd (sym.rot h)
  map_one' := Multiplicative.ext (AddEquiv.ext sym.rot_one)
  map_mul' h k := Multiplicative.ext (AddEquiv.ext (sym.rot_mul h k))

@[simp] theorem rotHom_apply (h : H) : (sym.rotHom h).toAdd = sym.rot h := rfl

def move (h : H) (u : S ⊕ T) : ℂ ≃ᵢ ℂ :=
  (sym.g h).toIsometryEquiv.trans (IsometryEquiv.addRight (sym.δ h u : ℂ))

theorem move_apply (h : H) (u : S ⊕ T) (x : ℂ) :
    sym.move h u x = sym.g h x + (sym.δ h u : ℂ) := rfl

theorem move_stable (h : H) (u : S ⊕ T) (x : ℂ) :
    sym.move h u x ∈ D ↔ x ∈ D := sym.translated h u x

theorem physical (h : H) (u : S ⊕ T) (x : ℂ) :
    sym.move h u x + sym.p (actTag h u) = sym.g h (x + sym.p u) := by
  rw [sym.move_apply,sym.delta,map_add,add_assoc,sub_add_cancel]

@[simp] theorem delta_one (u : S ⊕ T) : sym.δ 1 u = 0 := by
  apply Subtype.ext
  simp [sym.delta]

@[simp] theorem move_one (u : S ⊕ T) (x : ℂ) : sym.move 1 u x = x := by
  simp [sym.move_apply]

theorem delta_mul (h k : H) (u : S ⊕ T) :
    sym.δ (h*k) u = sym.rot h (sym.δ k u) + sym.δ h (actTag k u) := by
  apply Subtype.ext
  rw [sym.delta,AddSubgroup.coe_add,sym.coe_rot,sym.delta,sym.delta,
    actTag_mul,sym.g_mul,map_sub,sub_add_sub_cancel]

theorem move_mul (h k : H) (u : S ⊕ T) (x : ℂ) :
    sym.move (h*k) u x = sym.move h (actTag k u) (sym.move k u x) := by
  rw [sym.move_apply,sym.move_apply,sym.move_apply,sym.delta_mul,
    sym.g_mul,map_add,AddSubgroup.coe_add,sym.coe_rot,add_assoc]

theorem move_edge (h : H) (i : I) (x : ℂ) :
    sym.move h (.inr (P.dst i)) (x + (P.v i:ℂ)) =
      sym.move h (.inl (P.src i)) x + (P.v (h • i):ℂ) := by
  rw [sym.move_apply,sym.move_apply,map_add,add_assoc,sym.v,add_assoc]

theorem move_back (h : H) (i : I) (y : ℂ) :
    sym.move h (.inl (P.src i)) (y - (P.v i:ℂ)) =
      sym.move h (.inr (P.dst i)) y - (P.v (h • i):ℂ) := by
  rw [eq_sub_iff_add_eq,← sym.move_edge,sub_add_cancel]

theorem rot_v (h : H) (i : I) :
    sym.rot h (P.v i) + sym.δ h (.inr (P.dst i)) =
      sym.δ h (.inl (P.src i)) + P.v (h • i) := Subtype.ext (sym.v h i)

theorem layer (h : H) (t : S ⊕ T) (x : ℂ) (hx : x ∈ D) :
    sym.move h t x ∈ P.layer (actTag h t) ↔ x ∈ P.layer t := by
  cases t with
  | inl s => exact sym.source h s x hx
  | inr t => exact sym.target h t x hx

end Symmetry
end Rounding.Pattern
