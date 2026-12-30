module
import Lean
import LeanExport.Basic
import Lake.Check.Axioms
import Lake.Check.Compare

/-!
The two operations run in separate processes. Only the exporter loads Solution.
The audit reads plain Lean exports, just like Lake.Check.verifyMatch.
-/

open Lean

private def target := `Hepta.no_five_congruent_polygonal_tiles
private def allowed := #[`propext, `Quot.sound, `Classical.choice]

-- Topological order. A join may only abstract inputs already proved by a
-- leaf or an earlier join. Each result is a theorem with an ordinary proof.
private def joins : Array Name := #[
  `Hepta.Arc.proved3, `Hepta.Arc.proved6,
  `Hepta.Offset.Dual.S15.done, `Hepta.Offset.Dual.S18.done, `Hepta.Offset.Dual.S19.done,
  `Hepta.Mirror.Frame.not_three, `Hepta.Mirror.Hex.offset_real,
  `Hepta.Mirror.Hub.not_AP, `Hepta.Mirror.Hub.forced_mixed,
  `Hepta.Mirror.Hub.positive_center, `Hepta.Mirror.Hub.reduced,
  `Hepta.Mirror.Hub.impossible, `Hepta.Mirror.Frame.only_six,
  `Hepta.Five.only_hex, `Hepta.not_five_of_dual,
  `Hepta.Offset.Dual.all_closed, `Hepta.not_five, target
]

private def joinName (n : Name) := `HeptagonCI ++ n

private def theoremAt (lookup : Name → Option ConstantInfo) (n : Name) : IO TheoremVal := do
  let some (.thmInfo t) := lookup n | throw <| IO.userError s!"Not a theorem: {n}"
  unless t.levelParams.isEmpty do throw <| IO.userError s!"Unexpected universes: {n}"
  return t

private def lines (path : String) : IO (Array Name) := do
  return ((← IO.FS.lines path).filter (!·.isEmpty)).map String.toName

private def exportJoins (roots primitives : Array Name) : IO Unit := do
  initSearchPath (← findSysroot)
  let orig ← importModules #[{module := `Solution}] {} (level := .private)
  let mut env := orig
  let mut ready := roots
  for n in joins do
    let t ← theoremAt orig.find? n
    let used := t.value.getUsedConstantsAsSet
    let args := ready.filter used.contains
    if args.isEmpty || (orig.find? (joinName n)).isSome then
      throw <| IO.userError s!"Invalid join: {n}"
    let xs := args.map fun a => mkFVar ⟨a⟩
    let abstracted := t.value.replace fun e => match e with
      | .const a [] => (args.idxOf? a).map fun i => xs[i]!
      | _ => none
    let mut body := abstracted.abstract xs
    let mut type := t.type
    for a in args.reverse do
      let premise ← theoremAt orig.find? a
      body := mkLambda a .default premise.type body
      type := mkForall a .default premise.type type
    let proof : TheoremVal := {name := joinName n, levelParams := [], type, value := body}
    match env.addDeclCore 0 0 (.thmDecl proof) none with
    | .error ex => throw <| IO.userError s!"{n}: {← ex.toMessageData {} |>.toString}"
    | .ok next => env := next
    ready := ready.push n
  LeanExport.dumpEnv env (some ((joins.map joinName ++ primitives ++ allowed).toList))

private def readExport (path : String) : IO LeanExport.ExportedEnv :=
  IO.FS.withFile path .read fun h => LeanExport.parseStream (.ofHandle h)

-- Check the inverse operation on the *serialized* proofs. Instantiate each
-- binder with the original theorem and recover both its type and proof term.
private def recover (orig glue : LeanExport.ExportedEnv) (roots : Array Name) : IO Unit := do
  let mut ready := roots
  for a in roots do
    discard <| theoremAt orig.constMap.get? a
  for n in joins do
    let t ← theoremAt orig.constMap.get? n
    let imp ← theoremAt glue.constMap.get? (joinName n)
    let mut body := imp.value
    let mut type := imp.type
    -- The exporter shares alpha-equivalent expressions. Binder names may
    -- change, so derive arguments from the original proof, in plan order.
    let used := t.value.getUsedConstantsAsSet
    let supplied := ready.filter used.contains
    for a in supplied do
      let .lam _ ty b _ := body | throw <| IO.userError s!"Cannot recover proof of {n}"
      let .forallE _ ty' r _ := type | throw <| IO.userError s!"Cannot recover type of {n}"
      unless ty == ty' && ty == (← theoremAt orig.constMap.get? a).type do
        throw <| IO.userError s!"Unexpected premise {a} for {n}"
      body := b.instantiate1 (mkConst a)
      type := r.instantiate1 (mkConst a)
    unless !supplied.isEmpty && body == t.value && type == t.type do
      throw <| IO.userError s!"Join did not restore {n}"
    IO.println s!"Restored {n} from {supplied.size} checked premises"
    ready := ready.push n

private def audit (roots primitives : Array Name) (files : List String) : IO Unit := do
  let orig ← readExport "Solution.ndjson"
  let challenge ← readExport "Challenge.ndjson"
  IO.ofExcept <| Lake.Check.compareAt challenge orig (#[target] ++ allowed) #[] primitives
  IO.ofExcept <| Lake.Check.checkAxioms orig #[target] #[] allowed
  IO.println s!"Statement and axiom checks passed for {target}"
  let mut covered : NameHashSet := {}
  for file in files ++ ["joins.ndjson"] do
    let part ← readExport file
    let isJoin := file == "joins.ndjson"
    for (n, ci) in part.constMap do
      if isJoin && (`HeptagonCI).isPrefixOf n then
        unless (joins.map joinName).contains n && !orig.constMap.contains n do
          throw <| IO.userError s!"Unexpected new declaration {n}"
      else
        unless orig.constMap[n]? == some ci && !joins.contains n do
          throw <| IO.userError s!"Unexpected or different declaration {n} in {file}"
        covered := covered.insert n
    if isJoin then
      for a in roots do
        unless covered.contains a && !part.constMap.contains a do
          throw <| IO.userError s!"Missing or unabstracted root {a}"
      recover orig part roots
      for n in joins do covered := covered.insert n
    IO.println s!"Matched {file} ({part.constMap.size} declarations)"
  for n in orig.constOrder do
    unless covered.contains n do throw <| IO.userError s!"Uncovered declaration {n}"
  IO.println s!"Covered the full export of {orig.constMap.size} declarations"

public def main (args : List String) : IO Unit := do
  let roots ← lines "roots.txt"
  let primitives ← lines "primitives.txt"
  match args with
  | ["export-joins"] => exportJoins roots primitives
  | "audit" :: files => audit roots primitives files
  | _ => throw <| IO.userError "Expected export-joins or audit followed by the leaf exports"
