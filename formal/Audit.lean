import Poly

/-!
Check the complete local import closure, including private declarations.
A new trust root in either of the two local libraries is an error.
-/

open Lean

set_option maxHeartbeats 20000000 in
run_cmd do
  let env ← getEnv
  for pref in [`Poly, `Hepta] do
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
