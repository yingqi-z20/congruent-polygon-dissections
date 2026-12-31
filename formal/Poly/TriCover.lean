module

public import Poly.TriBoard

@[expose] public section

/-! Composition rules for finite chessboard tilings. -/

namespace Poly.TriBoard
open Set

variable {m s : ℕ} {S T : Set Point} {ι : Type} {A : ι → Set Point} {G : ι → Type}

theorem Cover.iUnion {p : (i : ι) → G i → Piece}
    (h : ∀ i, Cover m (A i) (p i)) (hp : Pairwise fun i j => Disjoint (A i) (A j)) :
    Cover m (⋃ i, A i) (fun g : Sigma G => p g.1 g.2) where
  fits g r := mem_iUnion.mpr ⟨g.1, (h g.1).fits _ _⟩
  onto x hx := by
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    obtain ⟨g,r,e⟩ := (h i).onto x hi
    exact ⟨⟨i,g⟩,r,e⟩
  inj := by
    rintro ⟨i,g⟩ ⟨j,f⟩ r t e
    change (p i g).loc r = (p j f).loc t at e
    have eq : i = j := by
      by_contra ne
      exact (disjoint_left.mp (hp ne)) ((h i).fits g r) (e.symm ▸ (h j).fits f t)
    subst j
    obtain ⟨rfl,rfl⟩ := (h i).inj e
    exact ⟨rfl,rfl⟩

theorem Paired.sigma {p : (i : ι) → G i → Piece} [Fintype ι]
    (h : ∀ i, Paired s (p i)) : Paired s (fun g : Sigma G => p g.1 g.2) := by
  unfold Paired at h
  choose I f e he using h
  let _inst : ∀ i, Fintype (I i) := f
  refine ⟨Sigma I, inferInstance, (Equiv.sigmaProdDistrib I Bool).trans
    ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaProdDistrib G Bool).symm), ?_⟩
  rintro ⟨i,x⟩
  exact he i x

theorem Tiled.iUnion [Fintype ι] (h : ∀ i, Tiled m (A i))
    (hp : Pairwise fun i j => Disjoint (A i) (A j)) : Tiled m (⋃ i, A i) := by
  unfold Tiled at h
  choose G f p h using h
  let _inst : ∀ i, Fintype (G i) := f
  exact ⟨Sigma G, inferInstance, _, Cover.iUnion h hp⟩

theorem Doubled.iUnion [Fintype ι] (h : ∀ i, Doubled m s (A i))
    (hp : Pairwise fun i j => Disjoint (A i) (A j)) : Doubled m s (⋃ i, A i) := by
  unfold Doubled at h
  choose G f p h using h
  let _inst : ∀ i, Fintype (G i) := f
  exact ⟨Sigma G, inferInstance, _, Cover.iUnion (p := p) (fun i => (h i).1) hp,
    Paired.sigma (p := p) (fun i => (h i).2)⟩

theorem Tiled.empty (m : ℕ) : Tiled m ∅ := by
  refine ⟨Empty, inferInstance, Empty.elim, ?_, ?_, ?_⟩
  · intro g
    cases g
  · intro x hx
    cases hx
  · intro g
    cases g

theorem Tiled.union (h : Tiled m S) (g : Tiled m T) (hd : Disjoint S T) : Tiled m (S ∪ T) := by
  let U (b : Bool) := if b then T else S
  have hu : ∀ b, Tiled m (U b) := by
    rintro (_|_)
    · exact h
    · exact g
  have hd' : Pairwise (fun a b => Disjoint (U a) (U b)) := by
    rintro (_|_) (_|_) ne
    · exact (ne rfl).elim
    · exact hd
    · exact hd.symm
    · exact (ne rfl).elim
  have eq : S ∪ T = ⋃ b, U b := by
    ext x
    rw [mem_union, mem_iUnion]
    exact ⟨fun h => h.elim (fun h => ⟨false,h⟩) (fun h => ⟨true,h⟩), by
      rintro ⟨(_|_),hx⟩
      · exact .inl hx
      · exact .inr hx⟩
  rw [eq]
  exact Tiled.iUnion hu hd'

private theorem arm_ne (b : Bool) (d : Fin 3) (i : ℕ) : (i+1) • dir b d ≠ 0 := by
  cases b <;> fin_cases d <;>
    simp [dir, vec, Prod.ext_iff] <;> omega

private theorem arm_inj (b c : Bool) (d f : Fin 3) (i j : ℕ)
    (e : (i+1) • dir b d = (j+1) • dir c f) : b = c ∧ i = j := by
  cases b <;> cases c <;> fin_cases d <;> fin_cases f <;>
    simp [dir, vec, Prod.ext_iff] at e ⊢ <;> omega

theorem Piece.loc_injective (m : ℕ) (p : Piece) : Function.Injective (p.loc (m := m)) := by
  rintro (_ | ⟨b,i⟩) (_ | ⟨c,j⟩) e
  · rfl
  · exact (arm_ne c (p.ax c) j.val (add_left_cancel
      ((show p.c + (j.val+1) • dir c (p.ax c) = p.c from e.symm).trans
        (add_zero p.c).symm))).elim
  · exact (arm_ne b (p.ax b) i.val (add_left_cancel
      ((show p.c + (i.val+1) • dir b (p.ax b) = p.c from e).trans
        (add_zero p.c).symm))).elim
  · obtain ⟨rfl,he⟩ := arm_inj b c (p.ax b) (p.ax c) i.val j.val
      (add_left_cancel (a := p.c) e)
    rw [Fin.ext he]

theorem Tiled.piece (m : ℕ) (p : Piece) : Tiled m (range (p.loc (m := m))) :=
  ⟨Unit, inferInstance, fun _ => p, fun _ r => ⟨r, rfl⟩, fun _ ⟨r,hr⟩ => ⟨(),r,hr⟩,
    fun e => ⟨rfl,p.loc_injective m e⟩⟩

theorem Tiled.affine (h : Tiled m S) (F : Point → Point) (hi : Function.Injective F)
    (e : Bool ≃ Bool) (a : Bool → Fin 3 → Fin 3)
    (hstep : ∀ p b d (j : ℕ), F (p + j • dir b d) = F p + j • dir (e b) (a b d)) :
    Tiled m (F '' S) := by
  obtain ⟨G,f,p,h⟩ := h
  let p' (g : G) : Piece := ⟨F (p g).c, fun b => a (e.symm b) ((p g).ax (e.symm b))⟩
  let r : Spot m ≃ Spot m := Equiv.optionCongr (Equiv.prodCongr e (Equiv.refl _))
  have act (g : G) (u : Spot m) : (p' g).loc (r u) = F ((p g).loc u) := by
    rcases u with (_|⟨b,i⟩)
    · rfl
    · change F (p g).c + (i.val+1) • dir (e b) (a (e.symm (e b))
        ((p g).ax (e.symm (e b)))) = F ((p g).c + (i.val+1) • dir b ((p g).ax b))
      rw [e.symm_apply_apply,hstep]
  refine ⟨G,f,p',?_,?_,?_⟩
  · intro g v
    obtain ⟨u,rfl⟩ := r.surjective v
    exact ⟨_,h.fits g u,(act g u).symm⟩
  · rintro _ ⟨x,hx,rfl⟩
    obtain ⟨g,u,rfl⟩ := h.onto x hx
    exact ⟨g,r u,act _ _⟩
  · intro g k v w he
    obtain ⟨u,rfl⟩ := r.surjective v
    obtain ⟨t,rfl⟩ := r.surjective w
    rw [act, act] at he
    obtain ⟨rfl,rfl⟩ := h.inj (hi he)
    exact ⟨rfl,rfl⟩

theorem Tiled.translate (h : Tiled m S) (v : Point) : Tiled m ((fun p => v+p) '' S) :=
  h.affine _ (fun _ _ e => add_left_cancel (a := v) e) (Equiv.refl _) (fun _ => id)
    (fun _ _ _ _ => (add_assoc ..).symm)

end Poly.TriBoard
