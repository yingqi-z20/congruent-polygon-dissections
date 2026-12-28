/- Run via statement.py.  Load the reference and the proof separately.
   Start a third environment at trust level zero and replay only the
   declarations in the two statements, then check equality by reflexivity.
   No proof of the geometric theorem itself is used in this comparison. -/
import Lean

open Lean

namespace CompareHepta

def claim := `Hepta.not_five
def reference := `HeptagonReference.impossible
def localDefs : Array Name :=
  #[`Hepta.Plane, `Hepta.vertex, `Hepta.vertex._proof_1, `Hepta.polygon, `Hepta.Polygonal, `Hepta.Dissects, `Hepta.Five]
abbrev Decls := Std.HashMap Name ConstantInfo

def collect (env : Environment) (roots : Array Name) (isRef : Bool) : IO Decls := do
  let mut todo := roots
  let mut found : Decls := {}
  let src := env.toKernelEnv
  while let some name := todo.back? do
    todo := todo.pop
    if found.contains name then continue
    let some entry := src.find? name | throw (IO.userError s!"Missing declaration {name}")
    if entry.isPartial || entry.isUnsafe then throw (IO.userError s!"Unsupported {name}")
    if entry.isAxiom && !#[`Classical.choice, `Quot.sound, `propext].contains name then
      throw (IO.userError s!"Unexpected axiom {name}")
    if let some idx := env.getModuleIdxFor? name then
      let modName := env.header.moduleNames[idx.toNat]!
      if (`Hepta).isPrefixOf modName then
        if isRef || modName != `Hepta.Basic || !localDefs.contains name then
          throw (IO.userError s!"Unexpected project dependency {modName} {name}")
      if modName == `AuditStatement && (!isRef || !(#[reference, `HeptagonReference.impossible._proof_1].contains name)) then
        throw (IO.userError s!"Unexpected reference dependency {name}")
    found := found.insert name entry
    for d in entry.getUsedConstantsAsSet do
      if !found.contains d then todo := todo.push d
    if let .inductInfo info := entry then
      for d in info.all do
        if !found.contains d then todo := todo.push d
  return found

def checkType (env : Environment) (actual : Expr) (n k : Nat) (expected : Bool) : IO Unit := do
  let spec := mkApp2 (mkConst reference) (mkNatLit n) (mkNatLit k)
  let .ok q := Kernel.check env {} spec | throw (IO.userError "Invalid reference application")
  unless q.isProp do throw (IO.userError "Expected proposition")
  let .ok same := Kernel.isDefEq env {} actual spec | throw (IO.userError "Kernel exception")
  IO.println s!"Definitionally equal to reference n={n} k={k} ? {same}"
  unless same == expected do throw (IO.userError "Mismatch in type comparison")
  if same then
    let eq := mkApp3 (mkConst ``Eq [.succ .zero]) (mkSort .zero) actual spec
    let pf := mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkSort .zero) actual
    let test := Declaration.thmDecl { name := `HeptagonReference.check, levelParams := [], type := eq, value := pf }
    let .ok _ := env.toKernelEnv.addDeclCore 0 0 test (cancelTk? := none)
      | throw (IO.userError "Kernel rejected type equality by reflexivity")
    IO.println "The kernel accepted Eq.refl for equality of the two propositions"

def run : IO Unit := do
  initSearchPath (← findSysroot)
  let re ← importModules #[{module := `AuditStatement}] {} (level := .private)
  if re.header.moduleNames.any ((`Hepta).isPrefixOf ·) then
    throw (IO.userError "Reference imported project")
  let pe ← importModules #[{module := `Hepta}] {} (level := .private)
  if pe.header.moduleNames.contains `AuditStatement then
    throw (IO.userError "Project imported reference")
  let some (.thmInfo result) := pe.toKernelEnv.find? claim | throw (IO.userError "Missing theorem")
  unless result.levelParams.isEmpty && !result.type.hasFVar && !result.type.hasMVar &&
      !result.type.hasLooseBVars do throw (IO.userError "Expected a closed monomorphic type")
  let p ← collect pe result.type.getUsedConstantsAsSet.toArray false
  let r ← collect re #[reference] true
  for d in localDefs do
    unless p.contains d && !r.contains d do throw (IO.userError s!"Check {d}")
  IO.println s!"Project declarations in type restricted to {localDefs}"
  let mut deps := p
  let mut shared := 0
  for (name, entry) in r do
    if let some prev := deps[name]? then
      unless prev == entry do throw (IO.userError s!"Mismatched common dependency {name}")
      shared := shared+1
    else
      deps := deps.insert name entry
  if deps.contains claim then throw (IO.userError "Theorem leaked into comparison")
  IO.println s!"Type dependencies {p.size}, reference {r.size}, common {shared}, union {deps.size}"
  let empty ← mkEmptyEnvironment 0
  let checked ← empty.toKernelEnv.replay deps
  for (name, entry) in deps do
    unless checked.find? name == some entry do throw (IO.userError s!"Changed declaration {name}")
  if (checked.find? claim).isSome then throw (IO.userError "Unexpected theorem")
  IO.println "Fresh replay of statement dependencies succeeded without the main theorem"
  let env := Environment.ofKernelEnv checked
  let .ok q := Kernel.check env {} result.type | throw (IO.userError "Invalid target type")
  unless q.isProp do throw (IO.userError "Target must be a proposition")
  checkType env result.type 7 5 true
  checkType env result.type 8 5 false
  checkType env result.type 7 4 false

end CompareHepta

def main := CompareHepta.run
