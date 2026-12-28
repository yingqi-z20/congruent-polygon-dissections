module
public import Hepta.BowJoin
public import Hepta.ArchB2N0_024Node0
public import Hepta.ArchB2N0_024Node1
public import Hepta.ArchB2N0_024Node2
public import Hepta.ArchB2N0_024Node3
namespace Hepta.Bow
set_option maxRecDepth 50000
set_option maxHeartbeats 60000000

public theorem ArchB2N0_024 : Sealed ⟨2,-4,false⟩ ⟨⟨92610232320,-60775464960,92610232320⟩,⟨185220464640,0,185220464640⟩⟩ := (Sealed.fork (w:=⟨⟨92610232320,-60775464960,92610232320⟩,⟨185220464640,0,185220464640⟩⟩) 0 (Sealed.fork (w:=⟨⟨92610232320,-60775464960,92610232320⟩,⟨138915348480,0,185220464640⟩⟩) 2 ArchB2N0_024Node0 (Sealed.fork (w:=⟨⟨92610232320,-60775464960,138915348480⟩,⟨138915348480,0,185220464640⟩⟩) 1 ArchB2N0_024Node1 ArchB2N0_024Node2)) ArchB2N0_024Node3)
end Hepta.Bow
