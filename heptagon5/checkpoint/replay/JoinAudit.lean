/- Supplementary audit only. From formal/ run
   lake env lean --run ../checkpoint/replay/JoinAudit.lean
   lake env lean --run ../checkpoint/replay/JoinAudit.lean base
   lake env lean --run ../checkpoint/replay/JoinAudit.lean 0    -- etc., up to 21

The no-argument run abstracts existing closed theorems *as lambda arguments*
in the actual proof term, checks substitution back, and replays the resulting
implication from an empty kernel environment. There are no unchecked axioms
for the branch results. Each argument is already a theorem. For the separate
fresh replays of those theorems see replay_branches.py. The other runs compare
their declarations under the narrower imports and under the full import.
-/
import Lean

open Lean

namespace HeptaAudit

abbrev Decls := Std.HashMap Name ConstantInfo

def root := `Hepta.not_five
def packed := `Hepta.Offset.Dual.all_closed
def args : Array (Name × Name) := Id.run do
  let mut a := #[(`Hepta.OffGoal, `Hepta.not_five_of_dual)]
  for i in [:22] do
    let m := if i < 10 then s!"Hepta.Dual0{i}Join" else s!"Hepta.Dual{i}Join"
    a := a.push (m.toName, s!"Hepta.Offset.Dual.S{i}.done".toName)
  return a

def closedTheorem (env : Kernel.Environment) (n : Name) : IO TheoremVal := do
  let some (.thmInfo decl) := env.find? n | throw (IO.userError s!"No theorem {n}")
  unless decl.levelParams.isEmpty && !decl.type.hasFVar && !decl.value.hasFVar &&
      !decl.type.hasMVar && !decl.value.hasMVar && !decl.type.hasLooseBVars &&
      !decl.value.hasLooseBVars do
    throw (IO.userError s!"Expected closed monomorphic theorem {n}")
  return decl

def closure (env : Kernel.Environment) (names : Array Name) : IO Decls := do
  let mut todo := names
  let mut keep : Decls := {}
  while let some n := todo.back? do
    todo := todo.pop
    if keep.contains n then continue
    let some ci := env.find? n | throw (IO.userError s!"No declaration {n}")
    if ci.isUnsafe || ci.isPartial then throw (IO.userError s!"Unsupported constant {n}")
    if ci.isAxiom && !#[`propext,`Classical.choice,`Quot.sound].contains n then
      throw (IO.userError s!"Extra axiom {n}")
    keep := keep.insert n ci
    for dep in ci.getUsedConstantsAsSet do
      if !keep.contains dep then todo := todo.push dep
    if let .inductInfo block := ci then
      for partner in block.all do
        if !keep.contains partner then todo := todo.push partner
  return keep

def compare (env : Environment) (pair : Name × Name) : IO Unit := do
  let (modName, n) := pair
  let idx := env.getModuleIdxFor? n
  unless idx.any (fun i => env.header.moduleNames[i.toNat]! == modName) do
    throw (IO.userError s!"Unexpected source of {n}")
  let sub ← importModules #[{module := modName}] {} (level := .private)
  let deps ← closure env.toKernelEnv #[n]
  let sk := sub.toKernelEnv
  for (d,ci) in deps do
    unless sk.find? d == some ci do
      throw (IO.userError s!"Mismatched declaration {d} in {modName} for {n}")
  IO.println s!"Matched {n} from {modName} with Hepta including {deps.size} declarations"

def join (env : Kernel.Environment) : IO Unit := do
  let global ← closedTheorem env root
  let pack ← closedTheorem env packed
  let names := args.map Prod.snd
  unless global.value == mkApp (mkConst names[0]!) (mkConst packed) do
    throw (IO.userError "Expected the direct application of the base theorem")
  let expanded := mkApp (mkConst names[0]!) pack.value
  let mut xs := #[]
  let mut ts := #[]
  for n in names do
    let a ← closedTheorem env n
    unless expanded.getUsedConstantsAsSet.contains n do
      throw (IO.userError s!"Missing argument {n}")
    xs := xs.push (mkFVar ⟨n⟩)
    ts := ts.push a.type
  let abstracted := expanded.replace fun e => match e with
    | .const n [] => (names.idxOf? n).map fun i => xs[i]!
    | _ => none
  let mut body := abstracted.abstract xs
  let mut target := global.type
  for i in [:names.size] do
    let j := names.size - 1 - i
    body := mkLambda names[j]! .default ts[j]! body
    target := mkForall names[j]! .default ts[j]! target
  if body.hasFVar || body.hasLooseBVars then throw (IO.userError "Not closed")
  let mut restored := body
  for n in names do
    let .lam _ _ b _ := restored | throw (IO.userError "Expected a lambda")
    restored := b.instantiate1 (mkConst n)
  unless restored == expanded do throw (IO.userError "Substitution did not restore proof term")
  IO.println s!"Recovered {root} after unfolding {packed} and substituting {names.size} arguments"
  let title := `HeptaAudit.implication
  if (env.find? title).isSome then throw (IO.userError "Name clash")
  let proof := ConstantInfo.thmInfo {name := title, levelParams := [], type := target, value := body}
  let deps ← closure env proof.getUsedConstantsAsSet.toArray
  for n in names ++ #[packed, root] do
    if deps.contains n then throw (IO.userError s!"Unexpected dependency {n}")
  IO.println s!"Implication depends on {deps.size} declarations without the argument theorems"
  let axioms := (deps.toArray.filter fun (_,c) => c.isAxiom).map Prod.fst
  IO.println s!"Axioms {axioms.qsort Name.lt}"
  let empty ← mkEmptyEnvironment
  let checked ← empty.toKernelEnv.replay (deps.insert title proof)
  unless checked.find? title == some proof do throw (IO.userError "Missing replayed implication")
  for (n,ci) in deps do
    unless checked.find? n == some ci do
      throw (IO.userError s!"Mismatch for replayed {n}")
  IO.println "Fresh kernel replay of the abstracted implication succeeded"

end HeptaAudit

def main (options : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := `Hepta}] {} (level := .private)
  match options with
  | [] => HeptaAudit.join env.toKernelEnv
  | [s] =>
    let some i := if s == "base" then some 0 else s.toNat?.map Nat.succ
      | throw (IO.userError "Choose base or a sector number 0 to 21")
    let some pair := HeptaAudit.args[i]? | throw (IO.userError s!"Index out of range {s}")
    HeptaAudit.compare env pair
  | _ => throw (IO.userError "Expected at most one argument")
