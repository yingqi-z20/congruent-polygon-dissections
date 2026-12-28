module
public import Hepta.BowJoin
public import Hepta.ArchB1N0_000
public import Hepta.ArchB1N0_001
public import Hepta.ArchB1N0_002
public import Hepta.ArchB1N0_003
public import Hepta.ArchB1N0_004
public import Hepta.ArchB1N0_005
namespace Hepta.Bow
set_option maxRecDepth 50000
set_option maxHeartbeats 60000000

public theorem ArchB1N0 : Closed ⟨1,-2,false⟩ :=
  (Sealed.fork (w:=⟨⟨92610232320,-243101859840,-277830696960⟩,⟨243101859840,243101859840,277830696960⟩⟩) 1 (Sealed.fork (w:=⟨⟨92610232320,-138915348480,-46305116160⟩,⟨138915348480,0,46305116160⟩⟩) 1 ArchB1N0_000 (Sealed.fork (w:=⟨⟨92610232320,-69457674240,-46305116160⟩,⟨138915348480,0,46305116160⟩⟩) 2 ArchB1N0_001 ArchB1N0_002)) (Sealed.fork (w:=⟨⟨92610232320,0,-46305116160⟩,⟨138915348480,138915348480,46305116160⟩⟩) 1 (Sealed.fork (w:=⟨⟨92610232320,0,-46305116160⟩,⟨138915348480,69457674240,46305116160⟩⟩) 2 ArchB1N0_003 ArchB1N0_004) ArchB1N0_005))

end Hepta.Bow
