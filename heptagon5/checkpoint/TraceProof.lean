/- Optional audit. Run with lake env lean --run ../checkpoint/TraceProof.lean.
   Reads the private kernel declarations directly, without reading the stored
   axiom summary of any imported declaration. This does not re-typecheck proofs. -/
import Lean

open Lean

def runTrace (modName root : Name) (printModules : Bool) : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := modName}] {} (level := .private)
  let kern := env.toKernelEnv
  let mut seen : Std.HashSet Name := {}
  let mut axioms : Array Name := #[]
  let mut counts : Std.HashMap Name Nat := {}
  let mut work := #[root]
  let mut thms := 0
  let mut project := 0
  let mut heptaThms := 0
  while let some n := work.back? do
    work := work.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := kern.find? n | throw (IO.userError s!"Unknown declaration {n}")
    if ci.isUnsafe || ci.isPartial then
      throw (IO.userError s!"Unexpected declaration {n}")
    if let .axiomInfo _ := ci then axioms := axioms.push n
    let isThm := match ci with | .thmInfo _ => true | _ => false
    if isThm then thms := thms + 1
    if let some idx := env.getModuleIdxFor? n then
      let source := env.header.moduleNames[idx.toNat]!
      if (`Hepta).isPrefixOf source then
        project := project + 1
        if isThm then heptaThms := heptaThms + 1
        counts := counts.insert source (counts.getD source 0 + 1)
    for dependency in ci.getUsedConstantsAsSet do
      unless seen.contains dependency do
        work := work.push dependency
    if let .inductInfo info := ci then
      for partner in info.all do
        unless seen.contains partner do work := work.push partner
  let ax := axioms.qsort Name.lt
  IO.println s!"Root {root} in {modName}"
  IO.println s!"Declarations {seen.size} of which theorems {thms}"
  IO.println s!"Hepta declarations {project} of which theorems {heptaThms} in {counts.size} modules"
  IO.println s!"Axioms {ax}"
  for a in ax do
    unless #[`propext, `Quot.sound, `Classical.choice].contains a do
      throw (IO.userError s!"Unexpected axiom {a}")
  if root == `Hepta.not_five then
    for n in #[`Hepta.Five, `Hepta.not_five_of_dual, `Hepta.Offset.Dual.all_closed,
        `Hepta.Layout.not_28, `Hepta.Layout.not_period42, `Hepta.Five.only_hex,
        `Hepta.Offset.Dual.Tree.sound] do
      unless seen.contains n do throw (IO.userError s!"Unreached step {n}")
      IO.println s!"Reached {n}"
    for i in [:22] do
      let n := s!"Hepta.Offset.Dual.S{i}.done".toName
      unless seen.contains n do throw (IO.userError s!"Unreached sector {n}")
    IO.println "Reached the 22 sector theorems"
    for n in #[`Hepta.Offset.Verified, `Hepta.not_five_of_verified,
        `Hepta.Offset.Certificate.check, `Hepta.Offset.Certificate.sound] do
      if seen.contains n then throw (IO.userError s!"Unexpected dependency {n}")
      IO.println s!"Absent {n}"
  if printModules then
    for k in counts.keysArray.qsort Name.lt do
      IO.println s!"{k} {counts.getD k 0}"

def main (args : List String) : IO Unit := do
  let modules := args.contains "--modules"
  match args.filter (· != "--modules") with
  | [] => runTrace `Hepta `Hepta.not_five modules
  | [m,r] => runTrace m.toName r.toName modules
  | _ => throw (IO.userError "Expected [Module root] [--modules]")
