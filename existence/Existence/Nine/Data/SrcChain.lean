module

public import Existence.Nine.Data.Chunks.src0
public import Existence.Nine.Data.Chunks.src1
public import Existence.Nine.Data.Chunks.src2
public import Existence.Nine.Data.Chunks.src3
public import Existence.Nine.Data.Chunks.src4
public import Existence.Nine.Data.Chunks.src5
public import Existence.Nine.Data.Chunks.src6
public import Existence.Nine.Data.Chunks.src7
public import Existence.Nine.Data.Chunks.src8
public import Existence.Nine.Data.Chunks.src9
public import Existence.Nine.Data.Chunks.src10
public import Existence.Nine.Data.Chunks.src11
public import Existence.Nine.Data.Chunks.src12
public import Existence.Nine.Data.Chunks.src13
public import Existence.Nine.Data.Chunks.src14
public import Existence.Nine.Data.Chunks.src15
public import Existence.Nine.Data.Chunks.src16
public import Existence.Nine.Data.Chunks.src17

@[expose] public section

namespace Existence.Nine.Data
open Existence Existence.Nine Existence.Nine.Table

/-- The 18 checked chunks, each with its output state. -/
def srcSegs : List (List Nat × (Nat × (Bool × Z6) × SZ)) := [
    (Records.unpack 23 8388607 4096 srcIds0, (1071790949942495912832348800, (true, ⟨⟨0, 138⟩, ⟨132, 0⟩, ⟨0, 12⟩, ⟨0, 186⟩, ⟨156, 0⟩, ⟨0, 114⟩⟩), ⟨0, 0⟩)),
    (Records.unpack 23 8388607 4096 srcIds1, (1108002069966509969665810433, (true, ⟨⟨0, 108⟩, ⟨36, 0⟩, ⟨36, 0⟩, ⟨0, 198⟩, ⟨162, 0⟩, ⟨0, 126⟩⟩), ⟨0, 0⟩)),
    (Records.unpack 23 8388607 4096 srcIds2, (1129730884668824747414300225, (true, ⟨⟨0, 90⟩, ⟨0, 18⟩, ⟨126, 0⟩, ⟨0, 324⟩, ⟨306, 0⟩, ⟨0, 216⟩⟩), ⟨0, 0⟩)),
    (Records.unpack 23 8388607 4096 srcIds3, (1144266295868469051462199873, (true, ⟨⟨0, 78⟩, ⟨30, 0⟩, ⟨12, 0⟩, ⟨0, 156⟩, ⟨168, 0⟩, ⟨0, 138⟩⟩), ⟨0, 0⟩)),
    (Records.unpack 23 8388607 4096 srcIds4, (1151565890409881136570427457, (true, ⟨⟨0, 72⟩, ⟨108, 0⟩, ⟨0, 0⟩, ⟨0, 90⟩, ⟨54, 0⟩, ⟨0, 0⟩⟩), ⟨0, 0⟩)),
    (Records.unpack 23 8388607 4096 srcIds5, (1166041108712969213414675968, (true, ⟨⟨0, 60⟩, ⟨54, 0⟩, ⟨0, 54⟩, ⟨0, 48⟩, ⟨72, 0⟩, ⟨0, 72⟩⟩), ⟨0, 0⟩)),
    (Records.unpack 23 8388607 4096 srcIds6, (1180509297054388013385678849, (true, ⟨⟨0, 48⟩, ⟨0, 12⟩, ⟨78, 0⟩, ⟨0, 168⟩, ⟨156, 0⟩, ⟨0, 114⟩⟩), ⟨0, 0⟩)),
    (Records.unpack 23 8388607 4096 srcIds7, (1187787625382191817684541441, (true, ⟨⟨0, 42⟩, ⟨30, 0⟩, ⟨12, 0⟩, ⟨0, 102⟩, ⟨114, 0⟩, ⟨0, 66⟩⟩), ⟨0, 0⟩)),
    (Records.unpack 23 8388607 4096 srcIds8, (1195055333576087973243506880, (true, ⟨⟨0, 36⟩, ⟨54, 0⟩, ⟨0, 36⟩, ⟨0, 18⟩, ⟨54, 0⟩, ⟨0, 36⟩⟩), ⟨0, 0⟩)),
    (Records.unpack 23 8388607 4096 srcIds9, (1209516440097160604106653697, (true, ⟨⟨0, 24⟩, ⟨0, 24⟩, ⟨102, 0⟩, ⟨0, 138⟩, ⟨78, 0⟩, ⟨0, 30⟩⟩), ⟨0, 0⟩)),
    (Records.unpack 23 8388607 4096 srcIds10, (1216784148280928607097793729, (true, ⟨⟨0, 18⟩, ⟨0, 0⟩, ⟨54, 0⟩, ⟨0, 126⟩, ⟨90, 0⟩, ⟨0, 36⟩⟩), ⟨0, 0⟩)),
    (Records.unpack 23 8388607 4096 srcIds11, (1224048307784968505230913025, (true, ⟨⟨0, 12⟩, ⟨18, 0⟩, ⟨0, 18⟩, ⟨0, 24⟩, ⟨54, 0⟩, ⟨0, 54⟩⟩), ⟨0, 0⟩)),
    (Records.unpack 23 8388607 4096 srcIds12, (1238520029259401837860628544, (true, ⟨⟨0, 0⟩, ⟨0, 42⟩, ⟨84, 0⟩, ⟨0, 108⟩, ⟨96, 0⟩, ⟨0, 48⟩⟩), ⟨0, 0⟩)),
    (Records.unpack 23 8388607 4096 srcIds13, (1245791265395633715695150080, (true, ⟨⟨6, 0⟩, ⟨0, 12⟩, ⟨0, 12⟩, ⟨0, 6⟩, ⟨12, 0⟩, ⟨0, 24⟩⟩), ⟨0, 0⟩)),
    (Records.unpack 23 8388607 4096 srcIds14, (1260273601825957314038681281, (true, ⟨⟨18, 0⟩, ⟨0, 54⟩, ⟨54, 0⟩, ⟨0, 36⟩, ⟨18, 0⟩, ⟨0, 18⟩⟩), ⟨0, 0⟩)),
    (Records.unpack 23 8388607 4096 srcIds15, (1274766548013897491132955713, (true, ⟨⟨30, 0⟩, ⟨0, 78⟩, ⟨66, 0⟩, ⟨0, 84⟩, ⟨78, 0⟩, ⟨0, 66⟩⟩), ⟨0, 0⟩)),
    (Records.unpack 23 8388607 4096 srcIds16, (1289302000698453475368413313, (true, ⟨⟨42, 0⟩, ⟨0, 30⟩, ⟨96, 0⟩, ⟨0, 60⟩, ⟨0, 6⟩, ⟨66, 0⟩⟩), ⟨0, 0⟩)),
    (Records.unpack 23 8388607 2846 srcIds17, (1717024538780109163964654720, (false, ⟨⟨396, 0⟩, ⟨0, 432⟩, ⟨432, 0⟩, ⟨0, 0⟩, ⟨0, 144⟩, ⟨288, 0⟩⟩), ⟨0, 0⟩))]

theorem srcChain : Records.Chain keyEq (srcRec 10522 10523 TabV) (0, (false, Z6.zero), ⟨0, 0⟩) srcSegs :=
  And.intro srcOk0 (And.intro srcOk1 (And.intro srcOk2 (And.intro srcOk3 (And.intro srcOk4 (And.intro srcOk5 (And.intro srcOk6 (And.intro srcOk7 (And.intro srcOk8 (And.intro srcOk9 (And.intro srcOk10 (And.intro srcOk11 (And.intro srcOk12 (And.intro srcOk13 (And.intro srcOk14 (And.intro srcOk15 (And.intro srcOk16 (And.intro srcOk17 (trivial))))))))))))))))))

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
/-- Total number of entries. -/
theorem srcCount : (srcSegs.map Prod.fst).flatten.length = 72478 := by
  simp only [srcSegs, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
    List.length_append, Records.unpack_length, List.length_nil]

end Existence.Nine.Data
