import TrianglePieces

open Poly.Pieces

#print axioms triangle_bounds
#print axioms triangle_attained
#print axioms triangle_minimum
#print axioms triangle_budget_iff

-- The endpoint n = 3 and the two vertex-fan cases.
example : IsLeast {t | HasTriangleCount 3 1 t} 1 :=
  triangle_minimum (by decide) (by decide)
example : IsLeast {t | HasTriangleCount 7 1 t} 5 :=
  triangle_minimum (by decide) (by decide)
example : IsLeast {t | HasTriangleCount 7 2 t} 3 :=
  triangle_minimum (by decide) (by decide)
example : IsLeast {t | HasTriangleCount 8 2 t} 3 :=
  triangle_minimum (by decide) (by decide)

-- Full and halved central blocks, including a one-triangle prototype.
example : IsLeast {t | HasTriangleCount 9 3 t} 3 :=
  triangle_minimum (by decide) (by decide)
example : IsLeast {t | HasTriangleCount 9 6 t} 2 :=
  triangle_minimum (by decide) (by decide)
example : IsLeast {t | HasTriangleCount 5 10 t} 1 :=
  triangle_minimum (by decide) (by decide)

-- kt = n - 1, followed by a case where kt ≥ n but (k - 1)t < n - 3.
example : ¬ HasTriangleCount 7 3 2 := by
  intro h
  have := (triangle_bounds (by decide) h).2.1 (by decide)
  omega
example : ¬ HasTriangleCount 19 4 5 := by
  intro h
  have := (triangle_bounds (by decide) h).2.2 (by decide)
  omega

-- Audit private declarations as well as public theorems, as in formal/Audit.lean.
open Lean

set_option maxHeartbeats 20000000 in
run_cmd do
  let env ← getEnv
  for pref in [`TrianglePieces, `Poly, `Hepta] do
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
