/- Read-only report. Compare the axioms and other basic declarations used in
   Hepta.not_five with a second import of Init from the Lean sysroot alone.
   Also check the project module data (including declarations off the proof
   path) for axiom declarations. --graph prints project-level import edges. -/
import Lean
open Lean
namespace HeptaReview

def standard := #[`propext, `Classical.choice, `Quot.sound]

def check (printGraph : Bool) : IO Unit := do
  let sysroot ← findSysroot
  searchPathRef.set (← getBuiltinSearchPath sysroot)
  let init ← importModules #[{module := `Init}] {} (level := .private)
  initSearchPath sysroot
  let env ← importModules #[{module := `Hepta}] {} (level := .private)
  unless init.header.trustLevel == 0 && env.header.trustLevel == 0 do
    throw (IO.userError "Unexpected import trust level")
  let core := init.toKernelEnv
  let k := env.toKernelEnv
  for n in standard do
    let some (.axiomInfo d) := core.find? n | throw (IO.userError s!"Missing standard axiom {n}")
    unless k.find? n == some (.axiomInfo d) do throw (IO.userError s!"Different signature for {n}")
    let some idx := init.getModuleIdxFor? n | throw (IO.userError s!"No source for {n}")
    IO.println s!"Matched axiom {n} in {init.header.moduleNames[idx.toNat]!} against builtin Init"
  let mut seen : Std.HashSet Name := {}
  let mut axioms : Std.HashSet Name := {}
  let mut matchesInit := 0
  let mut pending := #[`Hepta.not_five]
  while let some n := pending.back? do
    pending := pending.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := k.find? n | throw (IO.userError s!"Unknown constant {n}")
    if ci.isUnsafe || ci.isPartial then throw (IO.userError s!"Unsafe or partial dependency {n}")
    if ci.isAxiom then
      if !standard.contains n then throw (IO.userError s!"Unlisted axiom {n}")
      axioms := axioms.insert n
    if let some old := core.find? n then
      unless old == ci do throw (IO.userError s!"Declaration differs from Init: {n}")
      matchesInit := matchesInit+1
    for d in ci.getUsedConstantsAsSet do
      if !seen.contains d then pending := pending.push d
    if let .inductInfo ind := ci then
      for d in ind.all do
        if !seen.contains d then pending := pending.push d
  unless axioms.size == standard.size do throw (IO.userError "Different axiom count")
  IO.println s!"Dependency closure {seen.size}, matched {matchesInit} declarations present in builtin Init"
  IO.println "No extra axiom, unsafe or partial constant in the proof's dependency closure"
  let mut count := 0
  let mut slots := 0
  let mut used := 0
  let mut edges := 0
  let mut owned := 0
  let mut shared := 0
  let mut usedEntries := 0
  let mut otherBodies := 0
  unless env.header.moduleNames.size == env.header.moduleData.size do
    throw (IO.userError "Module data size mismatch")
  for name in env.header.moduleNames, md in env.header.moduleData do
    if !(`Hepta).isPrefixOf name then continue
    unless md.constNames.size == md.constants.size do throw (IO.userError s!"Invalid data {name}")
    count := count+1
    slots := slots+md.constants.size
    let mut inProof := 0
    for key in md.constNames, entry in md.constants do
      unless entry.name == key do throw (IO.userError s!"Name mismatch {name} {key}")
      if entry.isAxiom then throw (IO.userError s!"Axiom in project module {name}: {key}")
      let some idx := env.getModuleIdxFor? key | throw (IO.userError s!"No origin for {key}")
      let chosen := env.header.moduleNames[idx.toNat]!
      let active := seen.contains key
      if chosen == name then
        owned := owned+1
        if active then
          inProof := inProof+1
          usedEntries := usedEntries+1
      else
        let some main := k.find? key | throw (IO.userError s!"Unresolved duplicate {key}")
        unless main.type == entry.type && main.levelParams == entry.levelParams do
          throw (IO.userError s!"Different types for {key}")
        let same := main == entry
        shared := shared+1
        if !same then otherBodies := otherBodies+1
        if printGraph then
          IO.println s!"Shared {name} {chosen} active={active} identical={same} {key}"
    if inProof > 0 then used := used + 1
    let adjacent := (md.imports.map (·.module)).filter ((`Hepta).isPrefixOf ·)
    edges := edges+adjacent.size
    if printGraph then
      IO.println s!"Module {name} {md.constants.size} {inProof} {String.intercalate " " (adjacent.toList.map toString)}"
  IO.println s!"Project modules {count}, import edges {edges}, constant entries {slots}"
  IO.println s!"Owned entries {owned}, active {usedEntries}, other occurrences {shared}, nonidentical {otherBodies}"
  IO.println s!"Contributing modules {used}, project axiom declarations 0"

end HeptaReview

def main (args : List String) : IO Unit := do
  unless args == [] || args == ["--graph"] do throw (IO.userError "Use [--graph]")
  HeptaReview.check (!args.isEmpty)
