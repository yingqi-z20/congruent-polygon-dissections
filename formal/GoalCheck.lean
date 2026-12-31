import Poly

/-!
# End-to-end checks for the dissection statements
Use the original list-of-polygons definition in the Euclidean plane,
independently of the internal complex-coordinate constructions.
-/

open Set Hepta Poly
open scoped ComplexConjugate

noncomputable section

private def Possible (n k : ℕ) : Prop :=
  ∃ (P : Set (EuclideanSpace ℝ (Fin 2))) (g : Fin k → Plane ≃ᵢ Plane),
    Polygonal P ∧ (⋃ i, g i '' P) = polygon n ∧
      Pairwise fun i j => Disjoint (interior (g i '' P)) (interior (g j '' P))

variable {n k m : ℕ}

example (hn : 3 ≤ n) : Splits n k ↔ Possible n k := splits_iff_admits (by omega)
example (hn : 3 ≤ n) : Splits n 5 ↔ Hepta.Five n := splits_five_iff (by omega)

example : Possible 10 14 := decagon_fourteen_admits
example : Possible 12 14 := dodecagon_fourteen_admits
example : Possible 3 5 := triangle_five_admits
example : Possible 3 10 := triangle_ten_admits
example (hm : 0 < m) (h : k = 5 ∨ k = 10 ∨ k = 15 ∨ k = 30) :
    Possible 3 (k*m^2) := triangle_small_admits hm h

example (hk : 0 < k) (hd : 3 ∣ k) : Possible 3 k := triangle_admits hk hd
example (hk : 0 < k) (h : k < 11 ∨ ¬ k.Coprime 6 ∨ ¬ Squarefree k) :
    Possible 6 k := hexagon_admits hk h
example (hn : 4 ≤ n) (he : Even n)
    (h : 2*k = 3*n ∨ 3*k = 5*n ∨ k = 3*n) : Possible n k :=
  even_ratios_admits hn he h

example (hn : 3 ≤ n) :
    (∃ (P : Set Plane) (g : Fin k → Plane ≃ᵢ Plane),
      Polygonal P ∧ (⋃ i, g i '' P) = polygon n ∧
      Pairwise (fun i j => Disjoint (interior (g i '' P)) (interior (g j '' P))) ∧
      Metric.diam P = Metric.diam (polygon n)) ↔ k ∣ 2*n := by
  rw [← retains_iff_dvd hn]
  simp only [Retains, Cuts, and_assoc]

example (hn : 3 ≤ n) (hk : ¬ k ∣ 2*n) (P : Set Plane) (g : Fin k → Plane ≃ᵢ Plane)
    (hP : Polygonal P) (hc : (⋃ i, g i '' P) = polygon n)
    (hd : Pairwise fun i j => Disjoint (interior (g i '' P)) (interior (g j '' P))) :
    ∀ i, Metric.diam (g i '' P) < Metric.diam (polygon n) :=
  Cuts.strict_diameter ⟨hP,hc,hd⟩ hn hk

example (hn : 5 ≤ n) (ho : Odd n) (h3 : ¬ 3 ∣ n)
    (P : Set Plane) (g : Fin 6 → Plane ≃ᵢ Plane)
    (hP : Polygonal P) (hc : (⋃ i, g i '' P) = polygon n)
    (hd : Pairwise fun i j => Disjoint (interior (g i '' P)) (interior (g j '' P))) :
    (∃ (i : Fin 6) (u : Circle) (t : ℂ), ∀ x, coords (g i x) = (u:ℂ) * coords x + t) ∧
    (∃ (i : Fin 6) (u : Circle) (t : ℂ), ∀ x, coords (g i x) = (u:ℂ) * conj (coords x) + t) := by
  have H : Cuts n P g := ⟨hP,hc,hd⟩
  obtain ⟨⟨i,u,t,hi⟩,⟨j,v,s,hj⟩⟩ :=
    (H.dissection (by omega)).six_both_placements hn ho h3
  refine ⟨⟨i,u,t,fun x => ?_⟩,⟨j,v,s,fun x => ?_⟩⟩
  · simpa [Cuts.dissection,toComplex] using hi (coords x)
  · simpa [Cuts.dissection,toComplex] using hj (coords x)

/- Restricted predicates must remain explicit. -/
example (hn : 3 ≤ n) (hk : 1 < k) :
    (∃ (P : Set Plane) (t : Fin k → Plane), Polygonal P ∧
      (⋃ i, (fun x => t i + x) '' P) = polygon n ∧
      Pairwise fun i j => Disjoint (interior ((fun x => t i + x) '' P))
                                   (interior ((fun x => t j + x) '' P))) ↔ n = 4 :=
  Translation.pure_iff hn hk

example (r p : ℕ) (hp : p.Prime) (m : Fin r → ℕ)
    (Q : Fin r → Set Plane) (t : (i : Fin r) → Fin (m i) → Plane)
    (hQ : ∀ i, Polygonal (Q i))
    (hc : (⋃ w : (i : Fin r) × Fin (m i), (fun x => x + t w.1 w.2) '' Q w.1) = polygon 8)
    (ha : Pairwise fun w v : (i : Fin r) × Fin (m i) =>
      Disjoint (interior ((fun x => x + t w.1 w.2) '' Q w.1))
               (interior ((fun x => x + t v.1 v.2) '' Q v.1)))
    (hm : ∀ i, p ∣ m i) : 3 ≤ r := by
  simp_rw [add_comm _ (t _ _)] at hc ha
  have hb := Translation.euclidean (by decide : 3 ≤ 8) hp m Q t hQ hc ha hm
  have e : Translation.bound 8 = 3 := (Translation.bound_of_two_pow 3).trans (by decide)
  rwa [e] at hb

example (hn : 4 ≤ n) (he : Even n) (hl : n < k) (hu : k < 2*n) :
    Lift.Model n k ↔ 2*k = 3*n ∨ 3*k = 5*n :=
  Lift.model_iff_ratios hn he hl hu
example : ¬ Lift.Model 10 16 := Lift.no_decagon_sixteen
example (hk : 0 < k) : Poly.HexStrip.StripDissection 8 k ↔ 8 ∣ k := octagon_strip_iff hk

#print axioms Poly.polygon_strip_iff
#print axioms Poly.Rotation.rotation
#print axioms Poly.Dissection.six_both_placements
#print axioms Poly.retains_iff_dvd
#print axioms Poly.Signed.signed_flow_complete
#print axioms Poly.Lift.model_iff_ratios
#print axioms Poly.triangle_chambers
#print axioms Poly.decagon_fourteen_admits
#print axioms Poly.dodecagon_fourteen_admits
#print axioms Poly.hexagon_admits
#print axioms Poly.Translation.euclidean
#print axioms Poly.Translation.count_and_pieces
#print axioms Poly.Translation.cosets
#print axioms Poly.Translation.pure_iff
#print axioms Poly.Translation.pentagon_cyclic
