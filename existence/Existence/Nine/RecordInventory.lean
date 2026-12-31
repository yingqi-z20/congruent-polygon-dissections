module

public import Existence.Nine.RecordSums
public import Existence.Nine.Data.TabV
public import Existence.Nine.Data.TabW

/-! Recompute both required list lengths independently from the vertex and
weight tables. No identifiers from the sorted chunks are used here. -/

@[expose] public section
noncomputable section

namespace Existence.Nine
open Table Record Data Finset
open Existence.Records

/-- Reuse the prefix proof instead of reducing all 10,522 rows at once. -/
private def part (f : Nat → Nat) (i : Nat) : Nat :=
  tally (fun j => f (Nat.add (Nat.mul i 256) j)) 256

private theorem extend {f : Nat → Nat} {n x a : Nat}
    (hp : tally (part f) n = a) (hs : part f n = x) :
    tally (part f) (n+1) = Nat.add a x := by rw [tally, hp, hs]

set_option maxRecDepth 6000
set_option maxHeartbeats 0

private def srcRow (c : Nat) : Nat := simple (TabV c)
private theorem src0 : tally (part srcRow) 0 = 0 := rfl
private theorem src1 : tally (part srcRow) 1 = 1770 :=
  extend (x := 1770) src0 (by decide +kernel)
private theorem src2 : tally (part srcRow) 2 = 3508 :=
  extend (x := 1738) src1 (by decide +kernel)
private theorem src3 : tally (part srcRow) 3 = 5260 :=
  extend (x := 1752) src2 (by decide +kernel)
private theorem src4 : tally (part srcRow) 4 = 7032 :=
  extend (x := 1772) src3 (by decide +kernel)
private theorem src5 : tally (part srcRow) 5 = 8798 :=
  extend (x := 1766) src4 (by decide +kernel)
private theorem src6 : tally (part srcRow) 6 = 10580 :=
  extend (x := 1782) src5 (by decide +kernel)
private theorem src7 : tally (part srcRow) 7 = 12348 :=
  extend (x := 1768) src6 (by decide +kernel)
private theorem src8 : tally (part srcRow) 8 = 14112 :=
  extend (x := 1764) src7 (by decide +kernel)
private theorem src9 : tally (part srcRow) 9 = 15818 :=
  extend (x := 1706) src8 (by decide +kernel)
private theorem src10 : tally (part srcRow) 10 = 17612 :=
  extend (x := 1794) src9 (by decide +kernel)
private theorem src11 : tally (part srcRow) 11 = 19334 :=
  extend (x := 1722) src10 (by decide +kernel)
private theorem src12 : tally (part srcRow) 12 = 21104 :=
  extend (x := 1770) src11 (by decide +kernel)
private theorem src13 : tally (part srcRow) 13 = 22866 :=
  extend (x := 1762) src12 (by decide +kernel)
private theorem src14 : tally (part srcRow) 14 = 24622 :=
  extend (x := 1756) src13 (by decide +kernel)
private theorem src15 : tally (part srcRow) 15 = 26370 :=
  extend (x := 1748) src14 (by decide +kernel)
private theorem src16 : tally (part srcRow) 16 = 28114 :=
  extend (x := 1744) src15 (by decide +kernel)
private theorem src17 : tally (part srcRow) 17 = 29920 :=
  extend (x := 1806) src16 (by decide +kernel)
private theorem src18 : tally (part srcRow) 18 = 31654 :=
  extend (x := 1734) src17 (by decide +kernel)
private theorem src19 : tally (part srcRow) 19 = 33470 :=
  extend (x := 1816) src18 (by decide +kernel)
private theorem src20 : tally (part srcRow) 20 = 35206 :=
  extend (x := 1736) src19 (by decide +kernel)
private theorem src21 : tally (part srcRow) 21 = 36966 :=
  extend (x := 1760) src20 (by decide +kernel)
private theorem src22 : tally (part srcRow) 22 = 38722 :=
  extend (x := 1756) src21 (by decide +kernel)
private theorem src23 : tally (part srcRow) 23 = 40492 :=
  extend (x := 1770) src22 (by decide +kernel)
private theorem src24 : tally (part srcRow) 24 = 42290 :=
  extend (x := 1798) src23 (by decide +kernel)
private theorem src25 : tally (part srcRow) 25 = 44092 :=
  extend (x := 1802) src24 (by decide +kernel)
private theorem src26 : tally (part srcRow) 26 = 45864 :=
  extend (x := 1772) src25 (by decide +kernel)
private theorem src27 : tally (part srcRow) 27 = 47658 :=
  extend (x := 1794) src26 (by decide +kernel)
private theorem src28 : tally (part srcRow) 28 = 49410 :=
  extend (x := 1752) src27 (by decide +kernel)
private theorem src29 : tally (part srcRow) 29 = 51170 :=
  extend (x := 1760) src28 (by decide +kernel)
private theorem src30 : tally (part srcRow) 30 = 52924 :=
  extend (x := 1754) src29 (by decide +kernel)
private theorem src31 : tally (part srcRow) 31 = 54680 :=
  extend (x := 1756) src30 (by decide +kernel)
private theorem src32 : tally (part srcRow) 32 = 56464 :=
  extend (x := 1784) src31 (by decide +kernel)
private theorem src33 : tally (part srcRow) 33 = 58206 :=
  extend (x := 1742) src32 (by decide +kernel)
private theorem src34 : tally (part srcRow) 34 = 59954 :=
  extend (x := 1748) src33 (by decide +kernel)
private theorem src35 : tally (part srcRow) 35 = 61698 :=
  extend (x := 1744) src34 (by decide +kernel)
private theorem src36 : tally (part srcRow) 36 = 63466 :=
  extend (x := 1768) src35 (by decide +kernel)
private theorem src37 : tally (part srcRow) 37 = 65214 :=
  extend (x := 1748) src36 (by decide +kernel)
private theorem src38 : tally (part srcRow) 38 = 66984 :=
  extend (x := 1770) src37 (by decide +kernel)
private theorem src39 : tally (part srcRow) 39 = 68760 :=
  extend (x := 1776) src38 (by decide +kernel)
private theorem src40 : tally (part srcRow) 40 = 70534 :=
  extend (x := 1774) src39 (by decide +kernel)
private theorem src41 : tally (part srcRow) 41 = 72296 :=
  extend (x := 1762) src40 (by decide +kernel)

theorem src_inventory :
    Nat.add (inventory fun c => simple (TabV c)) (simple (TabV 10523)) = 72478 := by
  change Nat.add (Nat.add (tally (part srcRow) 41)
    (tally (fun j => srcRow (Nat.add 10496 j)) 26)) (simple (TabV 10523)) = _
  rw [src41]
  decide +kernel


private def tgtRow (c : Nat) : Nat := weighted (TabV c) (TabW c)
private theorem tgt0 : tally (part tgtRow) 0 = 0 := rfl
private theorem tgt1 : tally (part tgtRow) 1 = 12208 :=
  extend (x := 12208) tgt0 (by decide +kernel)
private theorem tgt2 : tally (part tgtRow) 2 = 25000 :=
  extend (x := 12792) tgt1 (by decide +kernel)
private theorem tgt3 : tally (part tgtRow) 3 = 38918 :=
  extend (x := 13918) tgt2 (by decide +kernel)
private theorem tgt4 : tally (part tgtRow) 4 = 52976 :=
  extend (x := 14058) tgt3 (by decide +kernel)
private theorem tgt5 : tally (part tgtRow) 5 = 66978 :=
  extend (x := 14002) tgt4 (by decide +kernel)
private theorem tgt6 : tally (part tgtRow) 6 = 81308 :=
  extend (x := 14330) tgt5 (by decide +kernel)
private theorem tgt7 : tally (part tgtRow) 7 = 95326 :=
  extend (x := 14018) tgt6 (by decide +kernel)
private theorem tgt8 : tally (part tgtRow) 8 = 109778 :=
  extend (x := 14452) tgt7 (by decide +kernel)
private theorem tgt9 : tally (part tgtRow) 9 = 124272 :=
  extend (x := 14494) tgt8 (by decide +kernel)
private theorem tgt10 : tally (part tgtRow) 10 = 140252 :=
  extend (x := 15980) tgt9 (by decide +kernel)
private theorem tgt11 : tally (part tgtRow) 11 = 155546 :=
  extend (x := 15294) tgt10 (by decide +kernel)
private theorem tgt12 : tally (part tgtRow) 12 = 172084 :=
  extend (x := 16538) tgt11 (by decide +kernel)
private theorem tgt13 : tally (part tgtRow) 13 = 189764 :=
  extend (x := 17680) tgt12 (by decide +kernel)
private theorem tgt14 : tally (part tgtRow) 14 = 208566 :=
  extend (x := 18802) tgt13 (by decide +kernel)
private theorem tgt15 : tally (part tgtRow) 15 = 227072 :=
  extend (x := 18506) tgt14 (by decide +kernel)
private theorem tgt16 : tally (part tgtRow) 16 = 245922 :=
  extend (x := 18850) tgt15 (by decide +kernel)
private theorem tgt17 : tally (part tgtRow) 17 = 265784 :=
  extend (x := 19862) tgt16 (by decide +kernel)
private theorem tgt18 : tally (part tgtRow) 18 = 285184 :=
  extend (x := 19400) tgt17 (by decide +kernel)
private theorem tgt19 : tally (part tgtRow) 19 = 307440 :=
  extend (x := 22256) tgt18 (by decide +kernel)
private theorem tgt20 : tally (part tgtRow) 20 = 327124 :=
  extend (x := 19684) tgt19 (by decide +kernel)
private theorem tgt21 : tally (part tgtRow) 21 = 348360 :=
  extend (x := 21236) tgt20 (by decide +kernel)
private theorem tgt22 : tally (part tgtRow) 22 = 370458 :=
  extend (x := 22098) tgt21 (by decide +kernel)
private theorem tgt23 : tally (part tgtRow) 23 = 392666 :=
  extend (x := 22208) tgt22 (by decide +kernel)
private theorem tgt24 : tally (part tgtRow) 24 = 415646 :=
  extend (x := 22980) tgt23 (by decide +kernel)
private theorem tgt25 : tally (part tgtRow) 25 = 438266 :=
  extend (x := 22620) tgt24 (by decide +kernel)
private theorem tgt26 : tally (part tgtRow) 26 = 460322 :=
  extend (x := 22056) tgt25 (by decide +kernel)
private theorem tgt27 : tally (part tgtRow) 27 = 483274 :=
  extend (x := 22952) tgt26 (by decide +kernel)
private theorem tgt28 : tally (part tgtRow) 28 = 505756 :=
  extend (x := 22482) tgt27 (by decide +kernel)
private theorem tgt29 : tally (part tgtRow) 29 = 528108 :=
  extend (x := 22352) tgt28 (by decide +kernel)
private theorem tgt30 : tally (part tgtRow) 30 = 550808 :=
  extend (x := 22700) tgt29 (by decide +kernel)
private theorem tgt31 : tally (part tgtRow) 31 = 573674 :=
  extend (x := 22866) tgt30 (by decide +kernel)
private theorem tgt32 : tally (part tgtRow) 32 = 597024 :=
  extend (x := 23350) tgt31 (by decide +kernel)
private theorem tgt33 : tally (part tgtRow) 33 = 619976 :=
  extend (x := 22952) tgt32 (by decide +kernel)
private theorem tgt34 : tally (part tgtRow) 34 = 643406 :=
  extend (x := 23430) tgt33 (by decide +kernel)
private theorem tgt35 : tally (part tgtRow) 35 = 667252 :=
  extend (x := 23846) tgt34 (by decide +kernel)
private theorem tgt36 : tally (part tgtRow) 36 = 691710 :=
  extend (x := 24458) tgt35 (by decide +kernel)
private theorem tgt37 : tally (part tgtRow) 37 = 716244 :=
  extend (x := 24534) tgt36 (by decide +kernel)
private theorem tgt38 : tally (part tgtRow) 38 = 742284 :=
  extend (x := 26040) tgt37 (by decide +kernel)
private theorem tgt39 : tally (part tgtRow) 39 = 771888 :=
  extend (x := 29604) tgt38 (by decide +kernel)
private theorem tgt40 : tally (part tgtRow) 40 = 803792 :=
  extend (x := 31904) tgt39 (by decide +kernel)
private theorem tgt41 : tally (part tgtRow) 41 = 835508 :=
  extend (x := 31716) tgt40 (by decide +kernel)

theorem tgt_inventory :
    Nat.add (inventory fun c => weighted (TabV c) (TabW c)) (simple (TabV 10522)) = 838684 := by
  change Nat.add (Nat.add (tally (part tgtRow) 41)
    (tally (fun j => tgtRow (Nat.add 10496 j)) 26)) (simple (TabV 10522)) = _
  rw [tgt41]
  decide +kernel

end Existence.Nine
