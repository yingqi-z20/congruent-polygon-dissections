module

public import Poly.HexGridRealize
public import Poly.HexGridFixed

@[expose] public section

/-! Classification for the fixed prototype in the real plane. The input
is a positive real side length and a finite family of arbitrary Euclidean
isometries. No orientation, lattice, or edge-to-edge assumption is made. -/

noncomputable section
namespace Poly.HexRigid
open Hepta Set HexPlane HexGrid HexStrip

variable {ι : Type*} {s : ℝ} {T : Set ℂ}

theorem refine_proto {f : ι → Iso} (h : Tiling T (fun i => f i '' P E)) :
    Tiling T (fun ij : ι × Fin 6 => f ij.1 '' triangle (prot ij.2)) :=
  h.bind (B := fun i j => f i '' triangle (prot j)) (fun i => proto_tiling.image (f i))

/-- Every motion of the entire prototype in a tiling is a grid motion. -/
theorem rigid_grid [Fintype ι] (hs : 0 < s) {f : ι → Iso}
    (h : Tiling (H s) (fun i => f i '' P E)) :
    ∃ n : ℕ, s = (n:ℝ) ∧ ∀ i, ∃ m, motion m = f i := by
  let g (ij : ι × Fin 6) := (motion (localPose ij.2)).trans (f ij.1)
  choose F hu he hg using (fun ij => as_triangle (g ij))
  have ht : Tiling (H s) (fun ij => tri (F ij)) := by
    have ha (ij) : tri (F ij) = f ij.1 '' triangle (prot ij.2) := by
      rw [← he,← local_image,← image_comp]
      rfl
    simp_rw [ha]
    exact refine_proto h
  obtain ⟨n,rfl⟩ := side_nat hs F hu ht
  have hn : 0 < n := by exact_mod_cast hs
  refine ⟨n,rfl,fun i => ?_⟩
  obtain ⟨m,hm⟩ := hg (i,0) (triangles_align hn F hu ht (i,0))
  refine ⟨m, hm.trans (IsometryEquiv.ext fun z => ?_)⟩
  change f i (motion (localPose 0) z) = f i z
  rw [local_zero]

theorem valid_act (m : Pose) {p : Site} (hp : valid p) : valid (act m p) := by
  rcases m with ⟨c,a,b⟩
  fin_cases c <;> simp [act,lin,valid] at hp ⊢ <;> omega

theorem valid_thick {p : Site} (hp : valid p) : (interior (triangle p)).Nonempty := by
  have hex : ∃ m, act m (prot 0) = p := by
    rcases p with ⟨x,y⟩
    unfold valid at hp
    by_cases h : x % 3 = 1
    · exact ⟨⟨0,x/3,y/3⟩,by simp [act,lin,prot]; omega⟩
    · exact ⟨⟨1,x/3+1,y/3+1⟩,by simp [act,lin,prot]; omega⟩
  obtain ⟨m,rfl⟩ := hex
  rw [← motion_triangle _ (prot_valid 0),triangle_zero,← iso_int]
  exact (sector_cell (by decide : 3 ≤ 6) 0).thick.image _

/-- An exact cover of the closed region by valid triangles induces a
bijection on their labels. Even boundary cells have nonempty interior. -/
theorem labels [Countable ι] {n : ℕ} {a : ι → Site} (ha : ∀ i, valid (a i))
    (h : Tiling (H n) (fun i => triangle (a i))) :
    ∃ e : ι ≃ {p : Site // board n p}, ∀ i, (e i).val = a i := by
  have hb (i) : board n (a i) := by
    obtain ⟨z,hz⟩ := valid_thick (ha i)
    exact triangle_board (ha i) (interior_subset hz) (interior_mono (h.sub i) hz)
  let b (i) : {p : Site // board n p} := ⟨a i,hb i⟩
  refine ⟨Equiv.ofBijective b ⟨?_,?_⟩,fun _ => rfl⟩
  · intro i j he
    have he' : a i = a j := congrArg Subtype.val he
    obtain ⟨z,hz⟩ := valid_thick (ha i)
    by_contra hij
    exact disjoint_left.mp (h.apart hij) hz (he' ▸ hz)
  · rintro ⟨p,hp⟩
    have ht : interior (triangle p) ⊆ ⋃ i, triangle (a i) := by
      rw [h.cover]
      exact interior_subset.trans (triangle_subset hp)
    obtain ⟨i,z,hz,hw⟩ := open_hits_interior (A := fun i => triangle (a i))
      (fun _ => triangle_closed _) isOpen_interior (valid_thick hp.1) ht
    exact ⟨i,Subtype.ext (triangle_unique (ha i) hp.1 hw hz)⟩

/-- All six elementary triangles of every copy match the board exactly. -/
theorem rigid_exact [Fintype ι] (hs : 0 < s) {f : ι → Iso}
    (h : Tiling (H s) (fun i => f i '' P E)) :
    ∃ (n : ℕ) (m : ι → Pose) (e : ι × Fin 6 ≃ {p : Site // board n p}),
      s = (n:ℝ) ∧ (∀ i, motion (m i) = f i) ∧
      ∀ i j, (e (i,j)).val = act (m i) (prot j) := by
  obtain ⟨n,rfl,hg⟩ := rigid_grid hs h
  choose m hm using hg
  have hr := refine_proto h
  simp_rw [← hm,motion_triangle _ (prot_valid _)] at hr
  obtain ⟨e,he⟩ := labels (a := fun ij : ι × Fin 6 => act (m ij.1) (prot ij.2))
    (fun ij => valid_act _ (prot_valid _)) hr
  exact ⟨n,m,e,rfl,hm,fun i j => he (i,j)⟩

/-- All real side lengths and piece counts for copies of the fixed P. -/
theorem fixed_hexagon_iff (hs : 0 < s) (k : ℕ) :
    (∃ f : Fin k → Iso, Tiling (H s) (fun i => f i '' P E)) ↔
      ∃ n : ℕ, s = (n:ℝ) ∧ n ≠ 1 ∧ n ≠ 4 ∧ k = n^2 := by
  constructor
  · rintro ⟨f,h⟩
    obtain ⟨n,m,e,hns,_,he⟩ := rigid_exact hs h
    obtain ⟨h1,h4⟩ := (fixed_iff n).mp ⟨k,m,e,he⟩
    refine ⟨n,hns,h1,h4,?_⟩
    have hc := Fintype.card_congr (e.trans (chartEquiv n).symm)
    rw [chart_size,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at hc
    omega
  · rintro ⟨n,rfl,h1,h4,rfl⟩
    have hn : 0 < n := by exact_mod_cast hs
    obtain ⟨m,e,he⟩ := grid n (by omega) h4
    rw [H_frame hn]
    exact ⟨_,transport hn prot_valid prototype_eq m e he⟩

end Poly.HexRigid
