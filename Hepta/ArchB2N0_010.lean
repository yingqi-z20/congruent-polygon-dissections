module
public import Hepta.BowJoin
public import Hepta.ArchB2N0_010Node0
public import Hepta.ArchB2N0_010Node1
public import Hepta.ArchB2N0_010Node2
public import Hepta.ArchB2N0_010Node3
namespace Hepta.Bow
set_option maxRecDepth 50000
set_option maxHeartbeats 60000000

public theorem ArchB2N0_010 : Sealed ⟨2,-4,false⟩ ⟨⟨167856046080,-60775464960,-46305116160⟩,⟨205478952960,0,0⟩⟩ := (Sealed.fork (w:=⟨⟨167856046080,-60775464960,-46305116160⟩,⟨205478952960,0,0⟩⟩) 1 ArchB2N0_010Node0 (Sealed.fork (w:=⟨⟨167856046080,-30387732480,-46305116160⟩,⟨205478952960,0,0⟩⟩) 2 ArchB2N0_010Node1 (Sealed.fork (w:=⟨⟨167856046080,-30387732480,-23152558080⟩,⟨205478952960,0,0⟩⟩) 0 ArchB2N0_010Node2 ArchB2N0_010Node3)))
end Hepta.Bow
