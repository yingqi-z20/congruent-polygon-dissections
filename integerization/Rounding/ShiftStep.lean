module

public import Rounding.ShiftLoop
public import Rounding.Packet

@[expose] public section

/-! The initial replacement and every unit shift are instances of the
same estimate. A single connector is chosen for each vertex and reused by
all incident edges. -/

noncomputable section
namespace Rounding.Graph
open scoped Classical

def Shift.radius (B d : ℕ) : ℕ := liftBound B d+B+1

def shiftRadius (B d : ℕ) : ℕ := 2 * Shift.radius B d

def Shift.cost (B d : ℕ) (M : ℝ) : ℝ :=
  ((vol d (Shift.radius B d) * B^2 : ℕ) : ℝ) * (M * (4 * Shift.radius B d))

def shiftConst (B d : ℕ) (M : ℝ) : ℝ := 2 * Shift.cost B d M

theorem Shift.cost_nonneg (B d : ℕ) {M : ℝ} (hm : 0 ≤ M) : 0 ≤ Shift.cost B d M := by
  unfold Shift.cost
  positivity

theorem shiftConst_nonneg (B d : ℕ) {M : ℝ} (hm : 0 ≤ M) : 0 ≤ shiftConst B d M :=
  mul_nonneg (by norm_num) (Shift.cost_nonneg B d hm)

namespace Shift

variable {V E : Type} {d B N r : ℕ} {M : ℝ} {G : Graph V E}
variable {s S : Finset E} {π : V → Grid d} {z : E → ℝ}

theorem exchange (P Q : V → V) (A F : E → E → ℝ) (t : Grid d)
    (hm : 0 ≤ M) (hz : ∀ e ∈ s, |z e| ≤ M) (hbal : G.Bal s z)
    (hsrc : ∀ e ∈ s, π (G.src e) ∈ box (0 : Grid d) N)
    (hdst : ∀ e ∈ s, π (G.dst e) ∈ box (0 : Grid d) N)
    (hspan : ∀ e ∈ s, π (G.dst e) ∈ box (π (G.src e)) B)
    (hf : ∀ x : Grid d, (s.filter (fun e => π (G.src e) = x)).card ≤ B^2)
    (hA : ∀ e ∈ s, G.Chain S (A e) (P (G.src e)) (P (G.dst e)) ∧
      G.Near S π (π (G.src e)+t) (radius B d) (A e))
    (hF : ∀ e ∈ s, G.Chain S (F e) (Q (G.src e)) (Q (G.dst e)) ∧
      G.Near S π (π (G.src e)+t) (radius B d) (F e))
    (h : ∀ x, π x ∈ box (0 : Grid d) N →
      ∃ w, G.Chain S w (P x) (Q x) ∧ G.Near S π (π x+t) (liftBound B d) w) :
    G.Packed S π (shiftRadius B d) (cost B d M)
      (fun a => (∑ e ∈ s, z e * A e a) - ∑ e ∈ s, z e * F e a) := by
  obtain ⟨K, hK⟩ := connectors h
  have bound : liftBound B d+B ≤ radius B d := Nat.le_succ _
  have hK₁ (e) (he : e ∈ s) :
      G.Near S π (π (G.src e)+t) (radius B d) (K (G.src e)) :=
    near_extend (hK _ (hsrc e he)).2 (self_box _ B) bound
  have hK₂ (e) (he : e ∈ s) :
      G.Near S π (π (G.src e)+t) (radius B d) (K (G.dst e)) :=
    near_extend (hK _ (hdst e he)).2 (box_add (hspan e he) t) bound
  have loc (e) (he : e ∈ s) (a) (ha : a ∈ S) :
      quad G z A F K e a ≠ 0 → π (G.src a) ∈ box (π (G.src e)+t) (radius B d) :=
    quad_loc ((hA e he).2 a ha).2 ((hF e he).2 a ha).2
      (hK₁ e he a ha).2 (hK₂ e he a ha).2
  refine Packed.of_finset s (quad G z A F K) ?_ ?_ (fun a _ => sum_quad hbal a) ?_
  · intro e he
    exact quad_bal (hA e he).1 (hF e he).1 (hK _ (hsrc e he)).1 (hK _ (hdst e he)).1
  · intro e he a ha b hb h₁ h₂
    exact diameter (loc e he a ha h₁) (loc e he b hb h₂)
  · intro a ha
    unfold cost
    refine charge_le hf (by positivity) ?_ (fun e he => loc e he a ha)
    intro e he
    exact quad_abs (hz e he) ((hA e he).2 a ha).1 ((hF e he).2 a ha).1
      (hK₁ e he a ha).1 (hK₂ e he a ha).1

variable {R : ℕ} {w : E → ℝ} {u : Grid d → E → ℝ}

/-- At distance at most k, use one initial replacement and k shifts. -/
theorem iterate (h0 : G.Packed S π R M (w - u 0))
    (hstep : ∀ x ∈ box (0 : Grid d) r, ∀ y ∈ box (0 : Grid d) r, y ∈ box x 1 →
      G.Packed S π R M (u x - u y)) (k : ℕ) (hk : k ≤ r) (t : Grid d) (ht : t ∈ box 0 k) :
    G.Packed S π R (((k : ℝ)+1)*M) (w - u t) := by
  induction k generalizing t with
  | zero =>
    have h : t = 0 := by
      funext i
      simpa using mem_box.mp ht i
    simpa only [h, Nat.cast_zero, zero_add, one_mul] using h0
  | succ k ih =>
    obtain ⟨x,hx,htx⟩ := predecessor ht
    have h₁ := ih (by omega) x hx
    have h₂ := hstep x (box_extend (self_box _ 0) hx (by omega))
      t (box_extend (self_box _ 0) ht (by omega)) htx
    have h := h₁.add h₂
    rw [sub_add_sub_cancel] at h
    refine h.mono ?_
    rw [Nat.cast_succ]
    exact le_of_eq (by ring)

/-- The same congestion bound survives averaging over two boxes,
including the singleton box of radius zero. -/
theorem average (r : ℕ) (h : ∀ x ∈ box (0 : Grid d) (2*r),
    G.Packed S π R M (w - u x)) :
    G.Packed S π R M (fun a => w a - avg₂ r (fun t => u t a)) := by
  let I := box (0 : Grid d) r
  have hI : I.Nonempty := ⟨0, self_box _ _⟩
  have hp : 0 < ((I ×ˢ I).card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr (hI.product hI))
  have hpack : G.Packed S π R M (fun a =>
      (∑ p ∈ I ×ˢ I, (w - u (p.1+p.2)) a)/((I ×ˢ I).card : ℝ)) := by
    apply Packed.avg (I ×ˢ I) (fun p => w - u (p.1+p.2)) (hI.product hI)
    intro p hp'
    obtain ⟨hx,hy⟩ := Finset.mem_product.mp hp'
    apply h
    rw [two_mul]
    exact box_pair hx hy
  refine hpack.congr ?_
  intro a _
  simp only [Pi.sub_apply, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
    sub_div, mul_div_cancel_left₀ _ hp.ne']
  rw [Finset.sum_product, Finset.card_product, Nat.cast_mul]
  simp only [I, card_box, avg₂, vol, sq]

end Shift
end Rounding.Graph
