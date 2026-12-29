module
public import Hepta.BowJoin
public import Hepta.ArchB2P1_000Node0
public import Hepta.ArchB2P1_000Node1
public import Hepta.ArchB2P1_000Node2
public import Hepta.ArchB2P1_000Node3
public import Hepta.ArchB2P1_000Node4
namespace Hepta.Bow
set_option maxRecDepth 50000
set_option maxHeartbeats 60000000

public theorem ArchB2P1_000 : Sealed ⟨2,4,true⟩ ⟨⟨-312559534080,486203719680,-972407439360⟩,⟨-277830696960,486203719680,0⟩⟩ := (Sealed.fork (w:=⟨⟨-312559534080,486203719680,-972407439360⟩,⟨-277830696960,486203719680,0⟩⟩) 2 ArchB2P1_000Node0 (Sealed.fork (w:=⟨⟨-312559534080,486203719680,-486203719680⟩,⟨-277830696960,486203719680,0⟩⟩) 2 (Sealed.fork (w:=⟨⟨-312559534080,486203719680,-486203719680⟩,⟨-277830696960,486203719680,-243101859840⟩⟩) 2 (Sealed.fork (w:=⟨⟨-312559534080,486203719680,-486203719680⟩,⟨-277830696960,486203719680,-364652789760⟩⟩) 2 ArchB2P1_000Node1 ArchB2P1_000Node2) ArchB2P1_000Node3) ArchB2P1_000Node4))
end Hepta.Bow
