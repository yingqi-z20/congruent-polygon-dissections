/- Adapted from dtq1997/polygon-dissection, RegThree,
   revision cca097a75c1275f8a2d561c9a6cfe4070d8b05ca, Apache-2.0,
   via ../../heptagon5/formal/Hepta/{Owners,Missing}.lean.
   The placement count is variable throughout.
   See ../../heptagon5/formal/NOTICE and ../../heptagon5/formal/LICENSE. -/
module

public import Poly.CommonPartnerMarks
public import Poly.CommonFar

@[expose] public section

/-! Saturation of the directed flags forces unique ownership at every
vertex in a separated layout. To obtain a short edge we use the unit-disk
obstruction from CommonFar in place of the compactness argument. -/

noncomputable section
namespace Poly.Dissection
open Hepta Set Complex
open Hepta.Layout (Corners Flag)

variable {n k : ℕ} {L : Dissection n k} {i j : Fin k} {p x d : ℂ} {b : Bool}

theorem Contact.slot (h : L.Contact i p) (hn : 0 < n) (d : ℂ) (b : Bool) :
    ∃ u : Corners n, Wins b (frame n (L.base i)) (L.radius i p) (u.val*d) := by
  obtain ⟨x,hx⟩ := winner hn (L.base_ne i) d b
  have hu := crown_div (L.base_ne i) h.rad hx.mem
  refine ⟨⟨_,hu⟩,?_⟩
  simpa only [div_mul_cancel₀ _ (crown_ne hx.mem hn (L.base_ne i))] using crown_rotate hn hu hx

def pick (L : Dissection n k) (hn : 0 < n) (f : Flag n) := (L.mark hn f).choose

theorem picked (L : Dissection n k) (hn : 0 < n) (f : Flag n) : L.Mark (L.pick hn f) f :=
  (L.mark hn f).choose_spec

/-- The two signed marks exhaust the slots. In particular every grid extremum is
marked, and at every contact its extremality lifts to the containing frame. -/
theorem saturated (hn : 5 ≤ n) (hs : L.Separate) (hd : d ≠ 0) (b : Bool) :
    (∀ s : Bool, ∃ f, Wins b L.P (L.pull (L.pick (by omega) f) f) d ∧ L.sense (L.pick (by omega) f) f.2 = s) ∧
    (∀ p i, Wins b L.P p d → L.Contact i p → Wins b (frame n (L.base i)) (L.radius i p) d) := by
  classical
  have hpos : 0 < n := by omega
  let : Finite (Corners n) := (crown_finite hpos).to_subtype
  let j := L.pick hpos
  have hj : ∀ f, L.Mark (j f) f := L.picked hpos
  let a (f : Flag n) := L.pull (j f) f
  let s (f : Flag n) := L.sense (j f) f.2
  have key {f g} (he : a f = a g) (he' : s f = s g) : f = g := by
    have h1 : L.Contact (j g) (a f) := he.symm ▸ (show L.Contact (j g) (a g) from (hj g).1)
    have h2 : Ray L.P (a f) (out n (s f) (L.radius (j g) (a f))) := by rw [he,he']; exact (hj g).2
    have hij := mark_unique hn hs (hj f).1 h1 (hj f).2 h2
    unfold a pull at he
    unfold s at he'
    rw [hij] at he he'
    exact Prod.ext (Subtype.ext ((L.f _).symm.injective he)) (L.sense_inj _ he')
  choose u hu using fun f => ((hj f).1.slot hpos d b)
  have win (f) : Wins b L.P (a f) ((u f).val*d) := (hj f).1.restrict (hu f)
  let grid (f : Flag n) : Flag n := (u f,s f)
  have inj : Function.Injective grid := by
    intro f g he
    obtain ⟨he,he'⟩ := Prod.mk.inj he
    apply key _ he'
    have h := win f
    rw [he] at h
    exact h.unique (win g) (mul_ne_zero (crown_ne (u g).property hpos one_ne_zero) hd)
  have fill := Finite.surjective_of_injective inj
  let o : Corners n := ⟨1,rfl⟩
  have get (v : Corners n) (t : Bool) : ∃ f, u f = v ∧ s f = t ∧ Wins b L.P (a f) (v.val*d) := by
    obtain ⟨f,h⟩ := fill (v,t)
    obtain ⟨h,h'⟩ := Prod.mk.inj h
    exact ⟨f,h,h',h ▸ win f⟩
  constructor
  · intro t
    obtain ⟨f,_,ht,hw⟩ := get o t
    exact ⟨f,by simpa [o] using hw,ht⟩
  · intro p i hw hc
    obtain ⟨v,hv⟩ := hc.slot hpos d b
    obtain ⟨f,hf,hf',hwf⟩ := get o true
    obtain ⟨g,hg,hg',hwg⟩ := get v true
    have he := (show Wins b L.P (a f) d by simpa [o] using hwf).unique hw hd
    have he' := hwg.unique (hc.restrict hv) (mul_ne_zero (crown_ne v.property hpos one_ne_zero) hd)
    have hv' := key (he.trans he'.symm) (hf'.trans hg'.symm)
    rw [← hg,← hv',hf] at hv
    simpa [o] using hv

/-! The lifting property applies even to contacts outside the selected marks. -/

theorem Contact.start (hc : L.Contact i p) (hn : 5 ≤ n) : Wins true L.P p (dir n (L.radius i p)) :=
  hc.restrict (side_wins hn (L.base_ne i) hc.rad true)

theorem Contact.align (hc : L.Contact i p) (hn : 5 ≤ n) (hs : L.Separate) (hx : ‖x‖ = 1)
    (hw : Wins b L.P p (dir n x)) (ho : Face L.P p (dir n x)) :
    L.radius i p = endpoint n b x := by
  have hd := dir_ne hn (norm_ne_zero_iff.mp (hx.trans_ne one_ne_zero))
  have hf := (saturated hn hs hd b).2 p i hw hc
  have hm : Face (frame n (L.base i)) (L.radius i p) (dir n x) := by
    obtain ⟨w,hw',hne,he⟩ := ho.other
    exact ⟨hf.mem,hf.low,_,radius_in (L := L) hw' i,mt (sub_left_inj.mp) hne,by simp [radius,he]⟩
  exact hf.unique (side_wins hn (L.base_ne i) (hm.match_unit hn (L.base_norm i) hx) b) hd

theorem contact_winner (hn : 5 ≤ n) (hs : L.Separate) (hd : d ≠ 0) (b : Bool) :
    ∃ p i, Wins b L.P p d ∧ L.Contact i p := by
  obtain ⟨f,hf,_⟩ := (saturated hn hs hd b).1 true
  exact ⟨_,_,hf,(L.picked (by omega) f).1⟩

theorem Contact.unique (hc : L.Contact i p) (hn : 5 ≤ n) (hs : L.Separate) (hj : L.Contact j p) : i = j := by
  have hd := dir_ne hn (crown_ne hc.rad (by omega) (L.base_ne i))
  obtain ⟨f,hw,hf⟩ := (saturated hn hs hd true).1 true
  obtain ⟨hk,hr⟩ := L.picked (by omega : 0 < n) f
  rw [hw.unique (hc.start hn) hd] at hk hr
  rw [hf,out_true] at hr
  have hne := dir_ne hn (crown_ne hk.rad (by omega) (L.base_ne _))
  have hface : Face L.P p (dir n (L.radius _ p)) := ⟨hc.mem,(hk.start hn).low,hr.other hne⟩
  have he := (hc.align hn hs (hk.unit (by omega)) (hk.start hn) hface).trans
    (hj.align hn hs (hk.unit (by omega)) (hk.start hn) hface).symm
  exact hs i j p hc.mem (sub_right_inj.mp he) hc.corner hj.corner

theorem Contact.picked (hc : L.Contact i p) (hn : 5 ≤ n) (hs : L.Separate) (b : Bool) :
    L.pick (by omega) (⟨L.f i p,hc.corner⟩,b) = i := by
  have hd := dir_ne hn (crown_ne hc.rad (by omega) (L.base_ne i))
  obtain ⟨f,hw,hf⟩ := (saturated hn hs hd true).1 (L.sense i b)
  have hp := hw.unique (hc.start hn) hd
  have hk := (L.picked (by omega : 0 < n) f).1
  rw [hp] at hk
  have hi := hk.unique hn hs hc
  rw [hi] at hf hp
  have he : f = (⟨L.f i p,hc.corner⟩,b) := by
    refine Prod.ext (Subtype.ext ?_) (L.sense_inj _ hf)
    change f.1.val = L.f i p
    rw [← hp,pull,IsometryEquiv.apply_symm_apply]
  exact he ▸ hi

theorem Contact.ray (hc : L.Contact i p) (hn : 5 ≤ n) (hs : L.Separate) (b : Bool) :
    Ray L.P p (out n b (L.radius i p)) := by
  obtain ⟨a,ha⟩ := Finite.surjective_of_injective (L.sense_inj i) b
  have h := (L.picked (by omega) (⟨L.f i p,hc.corner⟩,a)).2
  rw [hc.picked hn hs a] at h
  simpa [pull,ha] using h

theorem owner (hn : 5 ≤ n) (hs : L.Separate) (hz : x ∈ crown n 1) (hi : x ∈ L.part i)
    (hj : x ∈ L.part j) : i = j := by
  have h (k) (hk : x ∈ L.part k) : L.pick (by omega) (⟨x,hz⟩,true) = k := by
    obtain ⟨w,hw,rfl⟩ := hk
    exact (show L.Contact k w from ⟨hw,hz⟩).picked hn hs true
  exact (h i hi).symm.trans (h j hj)

/-- If one piece contained every vertex, the relative motion to another
piece would send all of them into the unit disk. Its inverse image of
zero must therefore be zero. All vertices are then sent to vertices,
contradicting unique ownership. -/
theorem missing (hn : 5 ≤ n) (hk : 2 ≤ k) (hs : L.Separate) (i : Fin k) :
    ¬ crown n 1 ⊆ L.part i := by
  intro hall
  have hp : 0 < n := by omega
  obtain ⟨j, hji⟩ : ∃ j : Fin k, j ≠ i := by
    by_cases h : i.val = 0
    · exact ⟨⟨1, hk⟩, fun e => (show 1 ≠ i.val by omega) (congrArg Fin.val e)⟩
    · exact ⟨⟨0, by omega⟩, fun e => h (congrArg Fin.val e.symm)⟩
  let g := L.rel i j
  let c := g.symm 0
  obtain ⟨a, ha⟩ := Common.exists_far hp c
  have hj : g a ∈ L.part j := by
    rw [← L.rel_part i j]
    exact mem_image_of_mem g (hall ha.vertex)
  have hball : crown n 1 ⊆ Metric.closedBall (0 : ℂ) 1 := by
    intro z hz
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (crown_unit hp norm_one hz).le
  have hu : ‖a - c‖ ≤ 1 := by
    rw [← dist_eq_norm, ← g.dist_eq a c, show g c = 0 from g.apply_symm_apply 0]
    exact convexHull_min hball (convex_closedBall _ _) (L.sub j hj)
  have hzero : c = 0 := by
    have hh := pow_le_pow_left₀ (norm_nonneg _) hu 2
    rw [Complex.sq_norm, normSq_sub, ← Complex.sq_norm a, crown_unit hp norm_one ha.vertex] at hh
    exact normSq_eq_zero.mp
      (le_antisymm (by linarith only [ha.nonpos (by omega), hh]) (normSq_nonneg _))
  have ha' : ‖g a‖ = 1 := by
    rw [← dist_zero_right, ← g.apply_symm_apply 0, g.dist_eq,
      show g.symm 0 = 0 from hzero, dist_zero_right]
    exact crown_unit hp norm_one ha.vertex
  have hv := unit_crown hp (L.sub j hj) ha'
  exact hji (owner hn hs hv hj (hall hv))

theorem short_start (hn : 5 ≤ n) (hk : 2 ≤ k) (hs : L.Separate) :
    ∃ i p, L.Contact i p ∧ p + dir n (L.radius i p) ∉ L.P := by
  have hpos : 0 < n := by omega
  let : NeZero n := ⟨hpos.ne'⟩
  obtain ⟨i,hi⟩ := L.covered (subset_convexHull ℝ _ (show (1:ℂ) ∈ crown n 1 from rfl))
  obtain ⟨q,hq,he⟩ := hi
  have hc : L.Contact i q := ⟨hq,by rw [he]; rfl⟩
  by_contra! h
  apply missing hn hk hs i
  intro z hz
  let r := L.radius i ((L.f i).symm z)
  have hr : r ∈ crown n (L.base i) := L.radius_mem i (by rwa [IsometryEquiv.apply_symm_apply])
  obtain ⟨k,_,hk⟩ := (root_primitive hpos).eq_pow_of_pow_eq_one (show (r/L.radius i q)^n = 1 from
    Eq.trans (crown_div (L.base_ne i) hr hc.rad) (one_pow _))
  have ht (m : ℕ) : ∃ w, L.Contact i w ∧ L.radius i w = root n ^ m * L.radius i q := by
    induction m with
    | zero => exact ⟨_,hc,by rw [pow_zero,one_mul]⟩
    | succ m ih =>
      obtain ⟨w,hw,hw'⟩ := ih
      let u := w + dir n (L.radius i w)
      have hu : L.radius i u = L.radius i w * root n := by
        rw [← add_dir]; exact add_sub_right_comm ..
      have hm : L.radius i u ∈ crown n (L.base i) := hu.symm ▸ next_mem hw.rad hpos
      refine ⟨u,⟨h i w hw,?_⟩,by rw [hu,hw',pow_succ]; ring⟩
      have ha := L.radius_pull i (L.f i u)
      rw [IsometryEquiv.symm_apply_apply] at ha
      change (L.radius i u)^n = (L.base i)^n at hm
      rw [ha,mul_pow,mul_eq_left₀ (pow_ne_zero _ (L.base_ne i))] at hm
      change (L.f i u)^n = 1^n
      split at hm
      · simpa using congrArg (fun x => star x) hm
      · simpa using hm
  obtain ⟨w,hw,hw'⟩ := ht k
  have heq : L.radius i w = r := by rw [hw',hk,div_mul_cancel₀ _ (crown_ne hc.rad hpos (L.base_ne i))]
  exact ⟨_,hw.mem,by rw [show w = (L.f i).symm z from sub_left_inj.mp heq,IsometryEquiv.apply_symm_apply]⟩

end Poly.Dissection
