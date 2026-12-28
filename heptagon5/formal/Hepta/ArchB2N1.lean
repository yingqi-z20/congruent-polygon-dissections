module
public import Hepta.BowJoin
public import Hepta.ArchB2N1_000
public import Hepta.ArchB2N1_001
public import Hepta.ArchB2N1_002
public import Hepta.ArchB2N1_003
namespace Hepta.Bow
set_option maxRecDepth 50000
set_option maxHeartbeats 60000000

public theorem ArchB2N1 : Closed ⟨2,-4,true⟩ :=
  (Sealed.fork (w:=⟨⟨-312559534080,486203719680,-972407439360⟩,⟨-277830696960,486203719680,972407439360⟩⟩) 2 ArchB2N1_000 (Sealed.fork (w:=⟨⟨-312559534080,486203719680,0⟩,⟨-277830696960,486203719680,972407439360⟩⟩) 2 (Sealed.fork (w:=⟨⟨-312559534080,486203719680,0⟩,⟨-277830696960,486203719680,486203719680⟩⟩) 2 ArchB2N1_001 ArchB2N1_002) ArchB2N1_003))

end Hepta.Bow
