import Existence

/-! Check the statements in the Euclidean model and audit the entire local
import closure, including private declarations and generated data. -/

open Set Hepta Poly Existence

example : ∃ (P : Set (EuclideanSpace ℝ (Fin 2))) (g : Fin 24 → Plane ≃ᵢ Plane),
    Polygonal P ∧ (⋃ i, g i '' P) = polygon 9 ∧
      Pairwise fun i j => Disjoint (interior (g i '' P)) (interior (g j '' P)) :=
  Poly.nonagon_twentyfour_admits

example {n k : ℕ} (hn : 3 ≤ n) (hk : 0 < k)
    (h : k ∣ n ∨ (Even n ∧ n ∣ 2*k)) :
    ∃ (P : Set Plane) (g : Fin k → Plane ≃ᵢ Plane),
      Polygonal P ∧ (⋃ i, g i '' P) = polygon n ∧
        (Pairwise fun i j => Disjoint (interior (g i '' P)) (interior (g j '' P))) ∧
        ∀ i, ∃ a b : ℂ, ‖a‖ = 1 ∧ ∀ z, toComplex (g i) z = a * z + b := by
  obtain ⟨P,g,⟨hp,hc,hd⟩,hr⟩ := admitsDirect_of_divisibility hn hk h
  exact ⟨P,g,hp,hc,hd,hr⟩

#print axioms Poly.nonagon_twentyfour_admits
#print axioms Existence.admitsDirect_of_divisibility
#print axioms Existence.even_half_multiple_direct
#print axioms Existence.exact_parent_direct

open Lean

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  for pref in [`Hepta, `Poly, `Rounding, `Existence] do
    let mut mods : Nat := 0
    let mut decls : Nat := 0
    let mut thms : Nat := 0
    let mut publicThms : Nat := 0
    for mod in env.header.moduleNames, md in env.header.moduleData do
      unless pref.isPrefixOf mod do continue
      mods := mods + 1
      for n in md.constNames do
        let some info := env.find? n | throwError "missing declaration {n} from {mod}"
        if let .axiomInfo _ := info then throwError "local axiom {n} from {mod}"
        let deps ← collectAxioms n
        for a in deps do
          unless [`propext, `Classical.choice, `Quot.sound].contains a do
            throwError "{n} from {mod} depends on unexpected axiom {a}"
        decls := decls + 1
        if info.isTheorem then
          thms := thms + 1
          if !isPrivateName n && !n.isInternal then
            publicThms := publicThms + 1
    if mods == 0 || thms == 0 then throwError "empty library {pref}"
    logInfo m!"{pref} {mods} modules, {decls} declarations, {thms} theorems ({publicThms} public, non-internal names)"
