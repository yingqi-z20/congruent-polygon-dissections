/- Read-only navigation from the main theorem through the project constants.
   With no arguments read the names printed by Audit.lean in formal/.
   Otherwise supply fully qualified names to look up.  A recorded path can
   use dependencies in types as well as values. It need not be unique. -/
import Lean
open Lean

def projectModule (env : Environment) (n : Name) : Option Name := do
  let idx ← env.getModuleIdxFor? n
  let m := env.header.moduleNames[idx.toNat]!
  guard ((`Hepta).isPrefixOf m)
  return m

def main (args : List String) : IO Unit := do
  let names ← if args.isEmpty then do
    let a ← IO.FS.readFile "Audit.lean"
    pure ((a.splitOn "\n").filterMap fun s =>
      if s.startsWith "#print axioms " then some ((s.drop 14).toString.trimAscii.toString.toName) else none)
  else pure (args.map String.toName)
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := `Hepta}] {} (level := .private)
  let k := env.toKernelEnv
  let root := `Hepta.not_five
  let mut parent : Std.HashMap Name Name := ({} : Std.HashMap Name Name).insert root root
  let mut work := #[root]
  let mut i := 0
  while i < work.size do
    let n := work[i]!
    i := i+1
    let some ci := k.find? n | throw (IO.userError s!"Missing {n}")
    let mut next := ci.getUsedConstantsAsSet
    if let .inductInfo info := ci then
      for d in info.all do next := next.insert d
    for d in next do
      if !parent.contains d && (projectModule env d).isSome then
        parent := parent.insert d n
        work := work.push d
  IO.println s!"Root {root} project declarations {parent.size}"
  let mut hits := 0
  for name in names do
    let some m := projectModule env name | throw (IO.userError s!"Not a project declaration {name}")
    if !(parent.contains name) then
      IO.println s!"Off {m} {name}"
      continue
    hits := hits+1
    let mut back := name
    let mut route := [name]
    while back != root do
      let some p := parent[back]? | throw (IO.userError "Broken route")
      let some ci := k.find? p | throw (IO.userError s!"Missing predecessor {p}")
      let mutualLink := match ci with
        | .inductInfo info => info.all.contains back
        | _ => false
      unless ci.getUsedConstantsAsSet.contains back || mutualLink do
        throw (IO.userError s!"Missing direct reference from {p} to {back}")
      route := p::route
      back := p
    IO.println s!"On {m} {name} {route.length - 1} {String.intercalate " " (route.map toString)}"
  IO.println s!"Inspected {names.length}, reached {hits}, outside {names.length-hits}"
