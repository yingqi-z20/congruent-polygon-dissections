module

public import Rounding.CoverGreedy

@[expose] public section

/-! The selected centres and their colours depend only on a finite labelled ball.
For the tests at radii L and R, A temporary colours require at most A layers of R-neighbours. -/

noncomputable section
namespace Rounding.Cover
open scoped Classical

variable {V : Type} {A B d L : ℕ}
  {ρ : V → V → ℕ} {π : V → V → Grid d} {t : V → Fin A}

variable {W : Type} {ρ' : W → W → ℕ}

theorem offer_congr {f : V → Option (Fin (J B d))} {f' : W → Option (Fin (J B d))}
    {x : V} {y : W}
    (h : ∀ j r, r = L ∨ r = conflict B L →
      ((∃ z, f z = some j ∧ ρ x z ≤ r) ↔ (∃ z, f' z = some j ∧ ρ' y z ≤ r))) :
    offer ρ L f x = offer ρ' L f' y := by
  have hb : Blocked ρ L f x ↔ Blocked ρ' L f' y := by
    constructor
    · rintro ⟨z,j,hz,hd⟩
      obtain ⟨z',hz',hd'⟩ := (h j _ (.inl rfl)).mp ⟨z,hz,hd⟩
      exact ⟨z',j,hz',hd'⟩
    · rintro ⟨z,j,hz,hd⟩
      obtain ⟨z',hz',hd'⟩ := (h j _ (.inl rfl)).mpr ⟨z,hz,hd⟩
      exact ⟨z',j,hz',hd'⟩
  have hf : free ρ L f x = free ρ' L f' y := by
    ext j
    simp only [free,Finset.mem_filter,h j _ (.inr rfl)]
  simp only [offer,hb,hf]

/-- The neighbourhood equivalence need not preserve any of the coordinate systems.
In fact it only needs to preserve two binary relations and the temporary labels. -/
theorem local_tests {π' : W → W → Grid d} {t' : W → Fin A}
    (g : Geometry ρ π B) (g' : Geometry ρ' π' B) (L : ℕ) (x : V) (y : W)
    (e : {z // ρ x z ≤ A * conflict B L} ≃ {z // ρ' y z ≤ A * conflict B L})
    (eroot : (e ⟨x, by rw [g.refl]; exact Nat.zero_le _⟩).val = y)
    (ecol : ∀ u, t u.val = t' (e u).val)
    (edist : ∀ u v r, r = L ∨ r = conflict B L →
      (ρ u.val v.val ≤ r ↔ ρ' (e u).val (e v).val ≤ r)) :
    colour B d L ρ t x = colour B d L ρ' t' y := by
  let R := conflict B L
  have hR : L ≤ R := by
    have hb : 0 < B := g.pos
    exact Nat.le_mul_of_pos_left _ (by positivity)
  have h (k : ℕ) (u : {z // ρ x z ≤ A*R}) (hu : ρ x u.val + k*R ≤ A*R)
      (hu' : ρ' y (e u).val + k*R ≤ A*R) :
      state B d L ρ t k u.val = state B d L ρ' t' k (e u).val := by
    induction k generalizing u with
    | zero => rfl
    | succ k ih =>
      rw [Nat.succ_mul] at hu hu'
      rw [state,state,ecol u,ih u (by omega) (by omega)]
      by_cases hk : (t' (e u).val).val = k
      · rw [ite_eq_left hk,ite_eq_left hk]
        apply offer_congr
        intro j r hr
        have hr' : r ≤ R := by rcases hr with rfl|rfl <;> first | exact hR | exact le_rfl
        have hv (v : V) (hz : ρ u.val v ≤ r) : ρ x v + k*R ≤ A*R := by
          have := g.tri x u.val v
          omega
        have hw (w : W) (hz : ρ' (e u).val w ≤ r) : ρ' y w + k*R ≤ A*R := by
          have := g'.tri y (e u).val w
          omega
        constructor
        · rintro ⟨v,hv₀,hv₁⟩
          have ha := hv v hv₁
          let a : {z // ρ x z ≤ A*R} := ⟨v,by omega⟩
          have hb := (edist u a r hr).mp hv₁
          exact ⟨(e a).val,(ih a ha (hw _ hb)).symm.trans hv₀,hb⟩
        · rintro ⟨w,hw₀,hw₁⟩
          have hb := hw w hw₁
          obtain ⟨a,ha⟩ := e.surjective ⟨w,by change ρ' y w ≤ A*R; omega⟩
          have he : (e a).val = w := congrArg Subtype.val ha
          rw [← he] at hw₀ hw₁ hb
          have hc := (edist u a r hr).mpr hw₁
          exact ⟨a.val,(ih a (hv _ hc) hb).trans hw₀,hc⟩
      · rw [ite_eq_right hk,ite_eq_right hk]
  let a : {z // ρ x z ≤ A*R} := ⟨x,by rw [g.refl]; exact Nat.zero_le _⟩
  have he : (e a).val = y := eroot
  have hh := h A a (by simp only [a,g.refl,zero_add,le_refl])
    (by simp only [he,g'.refl,zero_add,le_refl])
  rw [he] at hh
  exact hh

theorem local_eq {π' : W → W → Grid d} {t' : W → Fin A}
    (g : Geometry ρ π B) (g' : Geometry ρ' π' B) (L : ℕ) (x : V) (y : W)
    (e : {z // ρ x z ≤ A * conflict B L} ≃ {z // ρ' y z ≤ A * conflict B L})
    (eroot : (e ⟨x, by rw [g.refl]; exact Nat.zero_le _⟩).val = y)
    (ecol : ∀ u, t u.val = t' (e u).val)
    (edist : ∀ u v, ρ u.val v.val = ρ' (e u).val (e v).val) :
    colour B d L ρ t x = colour B d L ρ' t' y := by
  apply local_tests g g' L x y e eroot ecol
  intro u v r _
  rw [edist]

/-- The entire calculation at x can be run on its induced labelled ball.
Under the hypotheses of `valid`, `Geometry.ball_bound` bounds its size. -/
theorem colour_restrict (g : Geometry ρ π B) (t : V → Fin A) (L : ℕ) (x : V) :
    colour B d L ρ t x =
      colour B d L (fun u v : {z // ρ x z ≤ A * conflict B L} => ρ u.val v.val)
        (fun u => t u.val) ⟨x,by rw [g.refl]; exact Nat.zero_le _⟩ := by
  let U := {z // ρ x z ≤ A * conflict B L}
  let a : U := ⟨x,by rw [g.refl]; exact Nat.zero_le _⟩
  let δ : U → U → ℕ := fun u v => ρ u.val v.val
  let P : U → U → Grid d := fun u v => π u.val v.val
  have h : Geometry δ P B :=
    ⟨g.pos,fun u => g.refl u.val,fun u v => g.symm u.val v.val,
      fun u v w => g.tri u.val v.val w.val,fun u => g.origin u.val,
      fun c u v => g.upper c.val u.val v.val,fun c u v => g.lower c.val u.val v.val⟩
  let e : U ≃ {z // δ a z ≤ A * conflict B L} :=
    ⟨fun u => ⟨u,u.property⟩,Subtype.val,fun _ => rfl,fun _ => rfl⟩
  exact local_eq g h (t := t) (t' := fun u => t u.val) L x a e rfl
    (fun _ => rfl) (fun _ _ => rfl)

end Rounding.Cover
