module
public import Hepta.BowJoin
public import Hepta.ArchB2N0_004Node0
public import Hepta.ArchB2N0_004Node1
public import Hepta.ArchB2N0_004Node2
public import Hepta.ArchB2N0_004Node3
namespace Hepta.Bow
set_option maxRecDepth 50000
set_option maxHeartbeats 60000000

public theorem ArchB2N0_004 : Sealed ⟨2,-4,false⟩ ⟨⟨92610232320,-121550929920,-92610232320⟩,⟨167856046080,-60775464960,0⟩⟩ := (Sealed.fork (w:=⟨⟨92610232320,-121550929920,-92610232320⟩,⟨167856046080,-60775464960,0⟩⟩) 2 (Sealed.fork (w:=⟨⟨92610232320,-121550929920,-92610232320⟩,⟨167856046080,-60775464960,-46305116160⟩⟩) 0 ArchB2N0_004Node0 ArchB2N0_004Node1) (Sealed.fork (w:=⟨⟨92610232320,-121550929920,-46305116160⟩,⟨167856046080,-60775464960,0⟩⟩) 0 ArchB2N0_004Node2 ArchB2N0_004Node3))
end Hepta.Bow
