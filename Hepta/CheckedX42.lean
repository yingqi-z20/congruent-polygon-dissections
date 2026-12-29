module
public import Hepta.TestX42_00
public import Hepta.TestX42_01
public import Hepta.TestX42_02
public import Hepta.TestX42_03
public import Hepta.TestX42_04
public import Hepta.TestX42_05
public import Hepta.TestX42_06
public import Hepta.TestX42_10
public import Hepta.TestX42_11
public import Hepta.TestX42_12
public import Hepta.TestX42_13
public import Hepta.TestX42_14
public import Hepta.TestX42_15
public import Hepta.TestX42_16

@[expose] public section
namespace Hepta.X42

theorem layer0 : all (block 0) = true := by
  apply combine
  · exact segment00
  · exact segment01
  · exact segment02
  · exact segment03
  · exact segment04
  · exact segment05
  · exact segment06

theorem layer1 : all (block 1) = true := by
  apply combine
  · exact segment10
  · exact segment11
  · exact segment12
  · exact segment13
  · exact segment14
  · exact segment15
  · exact segment16

theorem checked : all (block 0) = true ∧ all (block 1) = true := ⟨layer0,layer1⟩

end Hepta.X42
