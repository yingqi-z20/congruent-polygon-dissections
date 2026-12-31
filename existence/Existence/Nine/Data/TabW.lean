module

public import Existence.Nine.Data.TabW0
public import Existence.Nine.Data.TabW1
public import Existence.Nine.Data.TabW2
public import Existence.Nine.Data.TabW3
public import Existence.Nine.Data.TabW4
public import Existence.Nine.Data.TabW5
public import Existence.Nine.Data.TabW6
public import Existence.Nine.Data.TabW7
public import Existence.Nine.Data.TabW8
public import Existence.Nine.Data.TabW9
public import Existence.Nine.Data.TabW10

@[expose] public section

namespace Existence.Nine.Data

def TabW (c : Nat) : Nat :=
  bif Nat.blt c 10522 then (bif Nat.blt c 5120 then (bif Nat.blt c 2048 then (bif Nat.blt c 1024 then TabW_0 c else TabW_1 c) else (bif Nat.blt c 3072 then TabW_2 c else (bif Nat.blt c 4096 then TabW_3 c else TabW_4 c))) else (bif Nat.blt c 8192 then (bif Nat.blt c 6144 then TabW_5 c else (bif Nat.blt c 7168 then TabW_6 c else TabW_7 c)) else (bif Nat.blt c 9216 then TabW_8 c else (bif Nat.blt c 10240 then TabW_9 c else TabW_10 c)))) else 0

end Existence.Nine.Data
