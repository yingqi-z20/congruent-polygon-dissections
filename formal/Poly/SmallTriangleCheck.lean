module

public import Poly.SmallTriangleGrid

@[expose] public section

/-! The prototype consists of t chambers and a congruent image of them.
Using k placements of this doubled prototype, or 2k of its two halves,
gives two results from a single finite check. -/

noncomputable section
namespace Poly.SmallTriangle
open Set Hepta Boards TriChamber

/-- The data for both dissections, including the relative motion of the
second half. No assumption about the square of that motion is needed. -/
structure Pattern (k t : ℕ) where
  part : Fin t → Label
  pair : Rigid
  outer : Fin k → Rigid

namespace Pattern

variable {N k t : ℕ} (P : Pattern k t)

def both (N : ℕ) (b : Bool) (j : Fin t) : Label :=
  if b then P.pair.act N (P.part j) else P.part j

def target (N : ℕ) (v : Fin k × Bool × Fin t) : Label :=
  (P.outer v.1).act N (P.both N v.2.1 v.2.2)

def serial (N : ℕ) (a : Label) : ℕ :=
  a.1.index N * 6 + (if a.2.1 then 3 else 0) + a.2.2.val

def slots (k t : ℕ) : List (Fin k × Bool × Fin t) :=
  (List.finRange k).product ([false,true].product (List.finRange t))

def numbers (N : ℕ) : List ℕ :=
  (slots k t).map (serial N ∘ P.target N)

/-- Only distinctness of the computed numbers is used. An error in the
encoding of a label could never make repeated labels appear distinct. -/
def Checks (N : ℕ) : Prop :=
  (∀ i b j, (P.target N (i,b,j)).1.Fits N) ∧
  (P.numbers N).Nodup

instance (N : ℕ) : Decidable (P.Checks N) := by unfold Checks; infer_instance

private theorem target_inj (hc : P.Checks N) : Function.Injective (P.target N) := by
  have hm (v : Fin k × Bool × Fin t) : v ∈ slots k t := by
    rcases v with ⟨i,_|_,j⟩ <;> simp [slots]
  intro v w he
  exact List.inj_on_of_nodup_map hc.2 (hm v) (hm w) (congrArg (serial N) he)

theorem fine (hN : 0 < N) (hsize : k*(2*t) = N^2*6) (hc : P.Checks N) :
    Tiling (frame 3 1)
      (fun v : Fin k × Bool × Fin t =>
        (P.outer v.1).iso N '' tile N (P.both N v.2.1 v.2.2)) := by
  simp_rw [Rigid.image]
  exact tiling_of_labels hN (P.target N) (by simpa using hsize)
    (fun i => hc.1 _ _ _) (P.target_inj hc)

def halfIso (N : ℕ) (b : Bool) : Iso :=
  if b then P.pair.iso N else IsometryEquiv.refl ℂ

theorem half_image (N : ℕ) (b : Bool) (j : Fin t) :
    P.halfIso N b '' tile N (P.part j) = tile N (P.both N b j) := by
  cases b
  · exact Set.image_id _
  · exact P.pair.image N _

def half (N : ℕ) : Set ℂ := ⋃ j, tile N (P.part j)
def whole (N : ℕ) : Set ℂ := ⋃ v : Bool × Fin t, tile N (P.both N v.1 v.2)

theorem whole_eq (N : ℕ) : P.whole N = P.half N ∪ P.pair.iso N '' P.half N := by
  rw [whole, iUnion_prod', half, image_iUnion]
  ext z
  simp only [mem_iUnion,mem_union]
  constructor
  · rintro ⟨_|_,j,hj⟩
    · exact Or.inl ⟨j,hj⟩
    · exact Or.inr ⟨j,(P.pair.image N _).symm ▸ hj⟩
  · rintro (⟨j,hj⟩|⟨j,hj⟩)
    · exact ⟨false,j,hj⟩
    · rw [Rigid.image] at hj
      exact ⟨true,j,hj⟩

theorem verify (hN : 0 < N) (hsize : k*(2*t) = N^2*6) (hc : P.Checks N) :
    Realizes N k (2*t) (P.whole N) ∧ Realizes N (2*k) t (P.half N) := by
  have : 0 < k * (2*t) := by rw [hsize]; positivity
  let _ : NeZero k := ⟨by intro e; simp [e] at this⟩
  let _ : NeZero t := ⟨by intro e; simp [e] at this⟩
  have hf := P.fine hN hsize hc
  refine ⟨count_tiles hN (fun i => (P.outer i).iso N)
    (fun x : Bool × Fin t => P.both N x.1 x.2) hf (by simp) (by simp), ?_⟩
  refine count_tiles hN (fun x : Fin k × Bool =>
    (P.halfIso N x.2).trans ((P.outer x.1).iso N)) P.part ?_ (by simp [mul_comm]) (by simp)
  have he (v : (Fin k × Bool) × Fin t) :
      ((P.halfIso N v.1.2).trans ((P.outer v.1.1).iso N)) '' tile N (P.part v.2) =
        (P.outer v.1.1).iso N '' tile N (P.both N v.1.2 v.2) := by
    change ((P.outer v.1.1).iso N ∘ P.halfIso N v.1.2) '' tile N (P.part v.2) = _
    rw [image_comp, half_image]
  simp_rw [he]
  exact hf.reindex (Equiv.prodAssoc _ _ _)

/-- Each large prototype is tiled by two congruent halves. The argument
uses disjointness of interiors in the original fine tiling. -/
theorem bisect (hN : 0 < N) (hsize : k*(2*t) = N^2*6) (hc : P.Checks N) :
    Tiling (P.whole N) (fun b => P.halfIso N b '' P.half N) := by
  have : 0 < k * (2*t) := by rw [hsize]; positivity
  let _ : NeZero k := ⟨by intro e; simp [e] at this⟩
  have ht : Tiling (P.whole N) (fun x : Bool × Fin t => tile N (P.both N x.1 x.2)) := by
    refine ⟨rfl,?_⟩
    intro i j hij
    have hd := (P.fine hN hsize hc).apart
      (show ((0 : Fin k), i) ≠ (0, j) from fun h => hij (congrArg Prod.snd h))
    change Disjoint (interior ((P.outer 0).iso N '' tile N (P.both N i.1 i.2)))
      (interior ((P.outer 0).iso N '' tile N (P.both N j.1 j.2))) at hd
    rwa [← iso_int, ← iso_int, disjoint_image_iff ((P.outer 0).iso N).injective] at hd
  simp_rw [half, image_iUnion, half_image]
  exact Tiling.group (B := fun b j => tile N (P.both N b j)) ht
    (fun _ _ => (region_cell (tile_cell hN _)).closed)

theorem cut_square {h : ℕ} (hN : 0 < N) (hsize : k*(2*t) = N^2*6) (hc : P.Checks N)
    (hh : 0 < h) :
    ∃ (D : Dissection 3 (k*h^2)) (E : Dissection 3 (2*k*h^2)) (f : Bool → Iso),
      Tiling D.P (fun b => f b '' E.P) := by
  obtain ⟨⟨D,_,hD,_⟩,⟨E,_,hE,_⟩⟩ := P.verify hN hsize hc
  obtain ⟨D',hd⟩ := triangle_refine_square hh D
  obtain ⟨E',he⟩ := triangle_refine_square hh E
  have hs : (h:ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  let u := Homeomorph.mulLeft₀ (h:ℂ) hs
  refine ⟨D', E', fun b => scaledIso hs (P.halfIso N b), ?_⟩
  rw [hd,he,hD,hE]
  have ht := (P.bisect hN hsize hc).homeo u.symm
  have hf (b : Bool) : scaledIso hs (P.halfIso N b) '' TriGrid.shrink h (P.half N) =
      u.symm '' (P.halfIso N b '' P.half N) := by
    change scaledIso hs (P.halfIso N b) '' (u.symm '' P.half N) = _
    rw [image_image,image_image]
    apply image_congr
    intro z _
    change u.symm (P.halfIso N b (u (u.symm z))) = _
    rw [u.apply_symm_apply]
  simp_rw [hf]
  exact ht

end Pattern
end Poly.SmallTriangle
