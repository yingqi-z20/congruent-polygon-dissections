module
public import Hepta.PetalLogic

@[expose] public section
namespace Hepta.Petal


def table (n : ℕ) : List (ℕ × ℕ) :=
  if n=3 then [(0,0),(9,7),(10,7),(12,7),(17,7),(18,7),(20,7),(33,7),(34,7),(36,7)]
  else [(0,0),(65,35),(130,7),(216,63),(260,14),(432,63),(520,28),(585,63),(594,63),(612,63),(801,63),(1040,56),(1161,63),(1170,63),(1188,63),(1539,63),(2080,49),(2124,63),(2313,63),(2322,63),(2340,63),(3078,63)]

private def interval (n i k : ℕ) :=
  (List.range k).all fun j => tableCheck n (i+j) (table n)

private def upto (n k : ℕ) := ∀ q < k, tableCheck n q (table n)

private theorem extend {n i k : ℕ} (ha : upto n i) (hb : interval n i k) : upto n (i+k) := by
  intro q hq
  by_cases h : q<i
  · exact ha q h
  have he := List.all_eq_true.mp hb (q-i) (List.mem_range.mpr (by omega))
  rwa [show i+(q-i)=q by omega] at he

private theorem start (n) : upto n 0 := by intro q h; omega

set_option maxRecDepth 4096
set_option maxHeartbeats 1800000

private theorem check3 : interval 3 0 64 := by decide +kernel
theorem three : Complete 3 (table 3) := by
  have h := extend (start 3) check3
  exact h

private theorem block0 : interval 6 0 256 := by decide +kernel
private theorem block1 : interval 6 256 256 := by decide +kernel
private theorem block2 : interval 6 512 256 := by decide +kernel
private theorem block3 : interval 6 768 256 := by decide +kernel
private theorem block4 : interval 6 1024 256 := by decide +kernel
private theorem block5 : interval 6 1280 256 := by decide +kernel
private theorem block6 : interval 6 1536 256 := by decide +kernel
private theorem block7 : interval 6 1792 256 := by decide +kernel
private theorem block8 : interval 6 2048 256 := by decide +kernel
private theorem block9 : interval 6 2304 256 := by decide +kernel
private theorem block10 : interval 6 2560 256 := by decide +kernel
private theorem block11 : interval 6 2816 256 := by decide +kernel
private theorem block12 : interval 6 3072 256 := by decide +kernel
private theorem block13 : interval 6 3328 256 := by decide +kernel
private theorem block14 : interval 6 3584 256 := by decide +kernel
private theorem block15 : interval 6 3840 256 := by decide +kernel

theorem six : Complete 6 (table 6) := by
  have h := (extend (extend (extend (extend (extend (extend (extend (extend (extend (extend (extend (extend (extend (extend (extend (extend (start 6) block0) block1) block2) block3) block4) block5) block6) block7) block8) block9) block10) block11) block12) block13) block14) block15)
  exact h

end Hepta.Petal

