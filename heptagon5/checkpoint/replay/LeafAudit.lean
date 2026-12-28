/- Read-only structural cross-check for the primary proof. See README.md.
   Reads the proof bodies from the private .olean parts, starting from each
   S<i>.done. Does not read a tree file, a generated source, or a CSV.
   NOT a substitute for Lean typechecking or kernel replay. -/
import Lean

open Lean
namespace LeafAudit

structure Totals where
  b : Nat := 0
  f : Nat := 0
  c : Nat := 0
  r : Nat := 0
  rays : Nat := 0
  reuse : Nat := 0
  terms : Nat := 0
  depth : Nat := 0
  bisections : Nat := 0
  scripts : Std.HashMap Name Nat := {}
  named : Std.HashSet Name := {}
  blocks : Nat := 0

def readNat (e : Expr) : IO Nat := do
  if let some k := e.rawNatLit? then return k
  if e.isAppOfArity `OfNat.ofNat 3 then
    let a := e.getAppArgs
    if a[0]!.isConstOf `Nat then
      if let some k := a[1]!.rawNatLit? then return k
  throw (IO.userError s!"Not a numeral {e.getAppFn.constName?}")

def lastName (e : Expr) : IO Name := do
  let some n := e.constName? | throw (IO.userError "Expected a constant")
  return n

/-- Count the observations from the compact script. Each polygon-inside
    query generates seven inequalities. Every other observation generates one. -/
def observations (v : Nat) : IO Nat := do
  let mut work := [96]
  let mut count := 0
  let mut code := v
  while !work.isEmpty do
    let fuel := work.head!
    if fuel == 0 then throw (IO.userError "Script reaches decoding limit")
    work := work.tail!
    let t := code % 512
    code := code >>> 9
    if t == 0 then continue
    work := (fuel-1)::work
    if t ≤ 15 then work := (fuel-1)::work
    else count := count + (if t < 19 then 7 else 1)
  unless code == 0 do throw (IO.userError "Trailing script data")
  return count

def clauseSize (env : Kernel.Environment) (s : Nat) (script : Expr) (w : Totals) :
    IO (Nat × Totals) := do
  let n ← lastName script
  if let some k := w.scripts[n]? then return (k,w)
  let some (.defnInfo d) := env.find? n | throw (IO.userError s!"Missing script {n}")
  let v := d.value
  unless v.isAppOfArity `Hepta.Offset.Dual.clause 3 do
    throw (IO.userError s!"Unexpected clause at {n}")
  let a := v.getAppArgs
  unless (← readNat a[0]!) == s && a[1]!.isAppOfArity `Hepta.Offset.Dual.script 4 do
    throw (IO.userError s!"Unexpected clause argument at {n}")
  let data := a[1]!.getAppArgs
  let mut code ← readNat data[2]!
  for _ in [:32] do
    if code == 0 then break
    if code % 16 == 0 then throw (IO.userError s!"Malformed path at {n}")
    code := code >>> 4
  if code != 0 then throw (IO.userError s!"Excess path data at {n}")
  let m ← observations (← readNat data[3]!)
  return (m,{ w with scripts := w.scripts.insert n m })

def gate (env : Kernel.Environment) (s : Nat) (e : Expr) (w : Totals) : IO Totals := do
  unless e.isAppOfArity `Hepta.Offset.Dual.Clause.select 3 do
    throw (IO.userError "Expected a selected observation")
  let a := e.getAppArgs
  let (m,w) ← clauseSize env s a[1]! w
  unless (← readNat a[0]!) == s && (← readNat a[2]!) < m do
    throw (IO.userError "Gate out of range")
  return w

def weight (w : Totals) (a flags width : Nat) (shot : Bool) : IO Totals := do
  let k := a%16
  let mut x := a >>> 4
  if k == 0 then
    unless shot && x < width && flags.testBit x do throw (IO.userError "Invalid strict reuse")
    return {w with reuse := w.reuse+1}
  let maxIndex := if shot then width+1 else width
  for _ in [:k] do
    unless (x%256) < maxIndex do throw (IO.userError "Weight index out of range")
    x := x >>> 72
  unless x == 0 do throw (IO.userError "Trailing weight data")
  return {w with rays := w.rays+1, terms := w.terms+k}

/-- Long list literals are elaborated with local let-bindings. -/
def listNode (e : Expr) : IO Expr := do
  let mut y := e.consumeMData
  for _ in [:512] do
    if let .letE _ _ v b _ := y then y := (b.instantiate1 v).consumeMData
    else return y
  throw (IO.userError "Too many nested lets")

/-- Read through the eta-expansion over L, F, ρ, t and x in Closed. -/
def proofBody (e : Expr) : IO Expr := do
  let mut x := e
  for _ in [:5] do
    let .lam _ _ b _ := x | throw (IO.userError "Expected five lambdas")
    x := b
  let a := x.getAppArgs
  if a.size < 5 then throw (IO.userError "Expected eta expansion")
  for i in [:5] do
    unless a[a.size-1-i]! == mkBVar i do throw (IO.userError "Different argument")
  return x

structure Node where
  val : Expr
  reflected : Bool := false
  splits : Nat := 0
  signs : Nat := 0
  flags : Nat := 0
  deriving Inhabited

def read (env : Kernel.Environment) (s : Nat) : IO Totals := do
  let root := s!"Hepta.Offset.Dual.S{s}.done".toName
  let some (.thmInfo t) := env.find? root | throw (IO.userError s!"Missing {root}")
  unless t.type.isAppOfArity `Hepta.Offset.Dual.Closed 3 do
    throw (IO.userError "Expected a Closed statement")
  let args := t.type.getAppArgs
  unless (← readNat args[0]!) == s && args[1]!.isConstOf `Hepta.Arc.Segment.first &&
      args[2]!.isAppOfArity `List.nil 1 do throw (IO.userError s!"Restricted root {root}")
  let mut work : List Node := [{val := t.value}]
  let mut t : Totals := {}
  while !work.isEmpty do
    let node := work.head!
    work := work.tail!
    let v ← if node.reflected then pure node.val else proofBody node.val
    let n ← lastName v.getAppFn
    let a := v.getAppArgs
    if !node.reflected && a.size == 5 then
      if t.named.contains n then throw (IO.userError s!"Reused named branch {n}")
      let some (.thmInfo decl) := env.find? n | throw (IO.userError s!"Not a theorem {n}")
      unless decl.type.isAppOfArity `Hepta.Offset.Dual.Closed 3 do
        throw (IO.userError s!"Unexpected named branch {n}")
      t := {t with named := t.named.insert n}
      work := {node with val := decl.value}::work
      continue
    -- The first generated batch (sector 7) put trees in named definitions.
    if node.reflected && a.isEmpty && s == 7 then
      let some (.defnInfo d) := env.find? n | throw (IO.userError s!"Missing tree {n}")
      unless d.type.isAppOfArity `Hepta.Offset.Dual.Tree 1 && !d.value.isConst do
        throw (IO.userError s!"Unexpected tree declaration {n}")
      work := {node with val := d.value}::work
      continue
    if a.isEmpty then throw (IO.userError s!"Unexpected constant {n}")
    unless (← readNat a[0]!) == s do throw (IO.userError "Wrong sector")
    if !node.reflected && n == `Hepta.Offset.Dual.Tree.sound && a.size == 10 then
      t := {t with blocks := t.blocks+1}
      work := {node with val := a[3]!, reflected := true}::work
    else if (if node.reflected then n == `Hepta.Offset.Dual.Tree.bisect && a.size == 3
             else n == `Hepta.Offset.Dual.Closed.bisect && a.size == 10) then
      let j := if node.reflected then 1 else 3
      t := {t with b := t.b+1}
      let child := {node with splits := node.splits+1}
      work := {child with val := a[j]!}::{child with val := a[j+1]!}::work
    else if (if node.reflected then n == `Hepta.Offset.Dual.Tree.fork && a.size == 4
             else n == `Hepta.Offset.Dual.Closed.fork && a.size == 11) then
      let j := if node.reflected then 1 else 3
      t ← gate env s a[j]! t
      t := {t with f := t.f+1}
      let flags := node.flags*2
      let child := {node with signs := node.signs+1}
      work := {child with val := a[j+1]!, flags := flags}::
              {child with val := a[j+2]!, flags := flags+1}::work
    else
      t := {t with depth := max t.depth (node.signs+node.splits), bisections := max t.bisections node.splits}
      if node.reflected && n == `Hepta.Offset.Dual.stop && a.size == 2 then
        t ← weight t (← readNat a[1]!) node.flags node.signs false
        t := {t with r := t.r+1}
      else if node.reflected && n == `Hepta.Offset.Dual.close && a.size == 3 then
        let (m,t') ← clauseSize env s a[1]! t
        t := {t' with c := t'.c+1}
        let mut ws := a[2]!
        for j in [:m] do
          ws ← listNode ws
          unless ws.isAppOfArity `List.cons 3 do throw (IO.userError s!"Short shot list {a[1]!.constName?} {j}/{m} at {ws.getAppFn.constName?}/{ws.getAppNumArgs}")
          let row := ws.getAppArgs
          t ← weight t (← readNat row[1]!) node.flags node.signs true
          ws := row[2]!
        ws ← listNode ws
        unless ws.isAppOfArity `List.nil 1 do throw (IO.userError s!"Trailing shots {a[1]!.constName?} {m} at {ws.getAppFn.constName?}/{ws.getAppNumArgs}")
      else throw (IO.userError s!"Unexpected {n} applied to {a.size} arguments")
  unless t.c+t.r == t.f+t.b+1 do throw (IO.userError "Tree is not full")
  return t

end LeafAudit

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let (root,sectorList) ← match args with
    | [] => pure (`Hepta,List.range 22)
    | [arg] => do
      let some s := arg.toNat? | throw (IO.userError "Expected a sector number")
      if s > 21 then throw (IO.userError "Bad sector number")
      let m := if s < 10 then s!"Hepta.Dual0{s}Join" else s!"Hepta.Dual{s}Join"
      pure (m.toName,[s])
    | _ => throw (IO.userError "Zero or one argument expected")
  let env ← importModules #[{module := root}] {} (level := .private)
  IO.println "sector,scripts,B,F,C,R,leaves,rays,reuse,terms,depth,bisections,blocks,named"
  for i in sectorList do
    let w ← LeafAudit.read env.toKernelEnv i
    IO.println s!"{i},{w.scripts.size},{w.b},{w.f},{w.c},{w.r},{w.c+w.r},{w.rays},{w.reuse},{w.terms},{w.depth},{w.bisections},{w.blocks},{w.named.size}"
    (← IO.getStdout).flush
