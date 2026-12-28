import Hepta.OffCheck

/- The parser and timetable are outside the soundness theorem.
   Only a raw Offset.Certificate is passed to the proved Boolean function. -/
open Hepta Hepta.Offset Hepta.Arc

namespace Reader

structure Cursor where
  buf : ByteArray
  pos : Nat := 0
  dict : Std.HashMap (Nat × Int × Int) Nat := {}
  refs : Array (Nat × Segment) := #[]
  leaves : Nat := 0
  pairs : Nat := 0

abbrev Parse := StateT Cursor (Except String)

def number : Parse Int := do
  let b := (← get).buf
  let mut i := (← get).pos
  while h : i < b.size do
    if b[i] > 32 then break
    i := i+1
  let neg := b[i]? == some 45
  if neg then i := i+1
  let mut a := 0
  let j := i
  while h : i < b.size do
    let x := b[i].toNat
    if x < 48 || x > 57 then break
    a := 10*a + (x-48)
    i := i+1
  if j=i then throw s!"integer expected at {i}"
  modify fun s => {s with pos := i}
  return if neg then -(a:Int) else a

def nat : Parse Nat := do
  let n ← number
  if n<0 then throw "negative index"
  return n.toNat

def edge : Parse Edge := do
  let k ← nat
  if k≥15 then throw "edge out of range"
  return ⟨if k<6 then .q else if k<12 then .x else .j,k%3,k/3%2==1⟩

def note (k t : Nat) : Parse (Option Note) := do
  if t=8 then return none
  if t<8 then return some (.polygon k t)
  if t<10 || t≥136 then throw "incorrect observation code"
  let v := t-10
  let h := v/7%6
  let neg := h%2==1
  let j := (if neg then (h+3)%6 else h)/2
  return some (.center k j neg ((j+3-v/42)%3) (v%7))

def tree : Nat → Parse Proof
  | 0 => throw "script too deep"
  | depth+1 => do
    let mut obs := []
    let n ← nat
    for _ in [:n] do
      let k ← nat
      let t ← nat
      if let some z ← note k t then obs := z::obs
    let m ← nat
    let mut p := Proof.stop
    for _ in [:m] do
      let e ← edge
      let v ← tree depth
      p := .visit e v p
    return obs.foldl (fun q z => .see z q) p

def script : Parse Script := do
  let i ← nat
  let a ← nat
  let mut p := []
  let n ← nat
  for _ in [:n] do p := (← edge)::p
  return ⟨i,a,p,← tree 64⟩

def intern (i : Nat) (u : Segment) : Parse Nat := do
  let key := (i,u.l,u.r)
  if let some j := (← get).dict[key]? then return j
  let j := (← get).refs.size
  modify fun s => {s with dict := s.dict.insert key j, refs := s.refs.push (i,u)}
  return j

def plan : Nat → Segment → Parse Plan
  | 0,_ => throw "plan too deep"
  | depth+1,u => do
    let v ← number
    if v≥0 then
      modify fun s => {s with leaves := s.leaves+1}
      return .one (← intern v.toNat u)
    if v = -6 then
      modify fun s => {s with leaves := s.leaves+1, pairs := s.pairs+1}
      let i ← intern (← nat) u
      let j ← intern (← nat) u
      return .two i j
    if v = -5 then
      let a ← plan depth u.left
      let b ← plan depth u.right
      return .split a b
    if v < -4 then throw "unrecognized split"
    let d : Dim := if v = -1 then .c else if v = -2 then .x else if v = -3 then .y else .e
    let a ← plan depth u
    let b ← plan depth u
    return .cut d a b

def read (s : Nat) : Parse Certificate := do
  if (← nat) ≠ s then throw "wrong angle"
  if (← nat) ≠ 2 then throw "wrong orientation flag"
  let n ← nat
  let m ← nat
  let p ← nat
  let size ← nat
  let mut scripts := #[]
  for _ in [:n] do scripts := scripts.push (← script)
  let q ← plan 100 Segment.first
  let st ← get
  if m≠st.leaves || p≠st.pairs || size+1≠2*(m+p) then throw "inconsistent counts"
  for i in [st.pos:st.buf.size] do
    if st.buf[i]!>32 then throw "extra data"
  return ⟨scripts,st.refs,q⟩

end Reader

def runOne (s : Nat) (path : String) : IO Bool := do
  let start ← IO.monoMsNow
  let buf ← IO.FS.readBinFile path
  match (Reader.read s).run {buf} with
  | .error err => throw (IO.userError err)
  | .ok (b,st) =>
    let t ← IO.monoMsNow
    IO.println s!"arc {s} leaves {st.leaves} pairs {st.pairs} scripts {b.scripts.size} references {b.refs.size} parse_ms {t-start}"
    (← IO.getStdout).flush
    let ok := b.check s
    let now ← IO.monoMsNow
    IO.println s!"arc {s} verified {ok} check_ms {now-t}"
    (← IO.getStdout).flush
    return ok

def main (args : List String) : IO UInt32 := do
  match args with
  | [phase,path] =>
    let some s := phase.toNat? | throw (IO.userError "need an angle index")
    return if ← runOne s path then 0 else 1
  | [folder] =>
    for s in [:22] do
      if !(← runOne s s!"{folder}/o{s}_2.txt") then return 1
    IO.println "All 22 offset certificates returned true."
    return 0
  | _ =>
    IO.eprintln "Usage: offcheck DIRECTORY | offcheck PHASE FILE"
    return 2

