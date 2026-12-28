module
public import Hepta.MixRay

@[expose] public section
noncomputable section
namespace Hepta.Mix
open Complex
open scoped ComplexConjugate

open Real (pi)
open Q42 Gap

theorem sn24 : 1119642/10000000 ≤ Real.sin ((1/7-24/224)*pi) ∧ Real.sin ((1/7-24/224)*pi) ≤ 1119646/10000000 := by
  have h := Dial.sin_at (x:=1/7-24/224) 34728837120 1119644 (by norm_num [Dial.scale,Dial.stride]) (by decide +kernel)
  norm_num at h ⊢
  exact h

theorem sd24 : 5320318/10000000 ≤ Real.sin ((2/7-24/224)*pi) ∧ Real.sin ((2/7-24/224)*pi) ≤ 5320322/10000000 := by
  have h := Dial.sin_at (x:=2/7-24/224) 173644185600 5320320 (by norm_num [Dial.scale,Dial.stride]) (by decide +kernel)
  norm_num at h ⊢
  exact h

theorem sn20 : 1675060/10000000 ≤ Real.sin ((1/7-20/224)*pi) ∧ Real.sin ((1/7-20/224)*pi) ≤ 1675064/10000000 := by
  have h := Dial.sin_at (x:=1/7-20/224) 52093255680 1675062 (by norm_num [Dial.scale,Dial.stride]) (by decide +kernel)
  norm_num at h ⊢
  exact h

theorem sd20 : 5786710/10000000 ≤ Real.sin ((2/7-20/224)*pi) ∧ Real.sin ((2/7-20/224)*pi) ≤ 5786714/10000000 := by
  have h := Dial.sin_at (x:=2/7-20/224) 191008604160 5786712 (by norm_num [Dial.scale,Dial.stride]) (by decide +kernel)
  norm_num at h ⊢
  exact h

theorem sn14 : 2497762/10000000 ≤ Real.sin ((1/7-14/224)*pi) ∧ Real.sin ((1/7-14/224)*pi) ≤ 2497766/10000000 := by
  have h := Dial.sin_at (x:=1/7-14/224) 78139883520 2497764 (by norm_num [Dial.scale,Dial.stride]) (by decide +kernel)
  norm_num at h ⊢
  exact h

theorem sd14 : 6451717/10000000 ≤ Real.sin ((2/7-14/224)*pi) ∧ Real.sin ((2/7-14/224)*pi) ≤ 6451721/10000000 := by
  have h := Dial.sin_at (x:=2/7-14/224) 217055232000 6451719 (by norm_num [Dial.scale,Dial.stride]) (by decide +kernel)
  norm_num at h ⊢
  exact h

theorem sn7 : 3434838/10000000 ≤ Real.sin ((1/7-7/224)*pi) ∧ Real.sin ((1/7-7/224)*pi) ≤ 3434842/10000000 := by
  have h := Dial.sin_at (x:=1/7-7/224) 108527616000 3434840 (by norm_num [Dial.scale,Dial.stride]) (by decide +kernel)
  norm_num at h ⊢
  exact h

theorem sd7 : 7169538/10000000 ≤ Real.sin ((2/7-7/224)*pi) ∧ Real.sin ((2/7-7/224)*pi) ≤ 7169542/10000000 := by
  have h := Dial.sin_at (x:=2/7-7/224) 247442964480 7169540 (by norm_num [Dial.scale,Dial.stride]) (by decide +kernel)
  norm_num at h ⊢
  exact h

theorem flat : 9009686/10000000 ≤ Real.cos ((1/7)*pi) ∧ Real.cos ((1/7)*pi) ≤ 9009690/10000000 := by
  have h := Dial.cos_at (x:=1/7) 138915348480 9009688 (by norm_num [Dial.scale,Dial.stride]) (by decide +kernel)
  norm_num at h ⊢
  exact h

theorem rimCos : 6234896/10000000 ≤ Real.cos ((2/7)*pi) ∧ Real.cos ((2/7)*pi) ≤ 6234900/10000000 := by
  have h := Dial.cos_at (x:=2/7) 277830696960 6234898 (by norm_num [Dial.scale,Dial.stride]) (by decide +kernel)
  norm_num at h ⊢
  exact h

theorem rimSin : 7818312/10000000 ≤ Real.sin ((2/7)*pi) ∧ Real.sin ((2/7)*pi) ≤ 7818316/10000000 := by
  have h := Dial.sin_at (x:=2/7) 277830696960 7818314 (by norm_num [Dial.scale,Dial.stride]) (by decide +kernel)
  norm_num at h ⊢
  exact h

theorem secondCos : -2225212/10000000 ≤ Real.cos ((4/7)*pi) ∧ Real.cos ((4/7)*pi) ≤ -2225208/10000000 := by
  have h := Dial.cos_at (x:=4/7) 555661393920 (-2225210) (by norm_num [Dial.scale,Dial.stride]) (by decide +kernel)
  norm_num at h ⊢
  exact h

theorem secondSin : 9749277/10000000 ≤ Real.sin ((4/7)*pi) ∧ Real.sin ((4/7)*pi) ≤ 9749281/10000000 := by
  have h := Dial.sin_at (x:=4/7) 555661393920 9749279 (by norm_num [Dial.scale,Dial.stride]) (by decide +kernel)
  norm_num at h ⊢
  exact h

theorem wallCos : 8314694/10000000 ≤ Real.cos ((3/16)*pi) ∧ Real.cos ((3/16)*pi) ≤ 8314698/10000000 := by
  have h := Dial.cos_at (x:=3/16) 182326394880 8314696 (by norm_num [Dial.scale,Dial.stride]) (by decide +kernel)
  norm_num at h ⊢
  exact h

theorem reach84 : 9527749/10000000 ≤ Real.cos ((11/112)*pi) ∧ Real.cos ((11/112)*pi) ≤ 9527753/10000000 := by
  have h := Dial.cos_at (x:=11/112) 95504302080 9527751 (by norm_num [Dial.scale,Dial.stride]) (by decide +kernel)
  norm_num at h ⊢
  exact h

theorem reach98 : 8884454/10000000 ≤ Real.cos ((17/112)*pi) ∧ Real.cos ((17/112)*pi) ≤ 8884458/10000000 := by
  have h := Dial.cos_at (x:=17/112) 147597557760 8884456 (by norm_num [Dial.scale,Dial.stride]) (by decide +kernel)
  norm_num at h ⊢
  exact h

theorem reach112 : 7818312/10000000 ≤ Real.cos ((3/14)*pi) ∧ Real.cos ((3/14)*pi) ≤ 7818316/10000000 := by
  have h := Dial.cos_at (x:=3/14) 208373022720 7818314 (by norm_num [Dial.scale,Dial.stride]) (by decide +kernel)
  norm_num at h ⊢
  exact h

end Hepta.Mix

