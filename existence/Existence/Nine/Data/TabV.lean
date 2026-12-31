module

public import Existence.Nine.Data.TabV0
public import Existence.Nine.Data.TabV1
public import Existence.Nine.Data.TabV2
public import Existence.Nine.Data.TabV3
public import Existence.Nine.Data.TabV4
public import Existence.Nine.Data.TabV5
public import Existence.Nine.Data.TabV6
public import Existence.Nine.Data.TabV7
public import Existence.Nine.Data.TabV8
public import Existence.Nine.Data.TabV9
public import Existence.Nine.Data.TabV10

@[expose] public section

namespace Existence.Nine.Data

def TabV (c : Nat) : Nat :=
  bif Nat.blt c 10524 then (bif Nat.blt c 5120 then (bif Nat.blt c 2048 then (bif Nat.blt c 1024 then TabV_0 c else TabV_1 c) else (bif Nat.blt c 3072 then TabV_2 c else (bif Nat.blt c 4096 then TabV_3 c else TabV_4 c))) else (bif Nat.blt c 8192 then (bif Nat.blt c 6144 then TabV_5 c else (bif Nat.blt c 7168 then TabV_6 c else TabV_7 c)) else (bif Nat.blt c 9216 then TabV_8 c else (bif Nat.blt c 10240 then TabV_9 c else TabV_10 c)))) else 0

end Existence.Nine.Data
