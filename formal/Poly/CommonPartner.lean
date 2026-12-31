/- Adapted from dtq1997/polygon-dissection, RegThree,
   revision cca097a75c1275f8a2d561c9a6cfe4070d8b05ca, Apache-2.0,
   via ../../heptagon5/formal/Hepta/{Additive,Bend,Intercept}.lean.
   The placement count is variable throughout.
   See ../../heptagon5/formal/NOTICE and ../../heptagon5/formal/LICENSE. -/
module

public import Poly.CommonPartnerOwners
public import Poly.CommonCenter
public import Hepta.Intercept

@[expose] public section

/-! Symmetry partners for every number of pieces k ≥ 2 and every
regular n-gon with n ≥ 5. At the shortest positive record a cancellation
forces another record of strictly smaller length. -/

noncomputable section
namespace Poly.Dissection
open Set Hepta Complex Filter
open scoped ComplexConjugate

variable {n k : ℕ} {L : Dissection n k} {i : Fin k} {p d z x q v : ℂ}
  {b c : Bool} {t a : ℝ}

theorem sum_tip_image (L : Dissection n k) (g : Iso) (z : ℂ) {d : ℂ}
    (hd : d ≠ 0) :
    ∑ i, tip (g '' L.part i) z d = tip (g '' frame n 1) z d := by
  apply sum_tip (fun i => g '' L.part i) (fun i => (L.region i).image g) _ _ z hd
  · intro i j h
    rw [← iso_int, ← iso_int, disjoint_image_iff g.injective]
    exact L.apart h
  · rw [← image_iUnion, show (⋃ i, L.part i) = frame n 1 from L.cover]

theorem cancel (hd : d ≠ 0) (hi : tip (L.part i) z d ≠ 0) (ht : tip (frame n 1) z d = 0) :
    ∃ j, j ≠ i ∧ tip (L.part j) z d ≠ 0 := by
  classical
  by_contra! h
  have ha := sum_tip L.part L.region L.apart L.cover z hd
  rw [Finset.sum_eq_single i (fun j _ hji => h j hji) (by simp)] at ha
  exact hi (ha.trans ht)

theorem Contact.tip (hc : L.Contact i p) (hn : 5 ≤ n) (hs : L.Separate) (hd : d ≠ 0) :
    Hepta.tip L.P p d = Hepta.tip (frame n (L.base i)) (L.radius i p) d := by
  have h0 (m) (hm : m ≠ i) : Hepta.tip ((L.f i).symm '' L.part m) p d = 0 := by
    by_contra ht
    obtain ⟨w,hw,he⟩ := tip_mem ((L.region m).image (L.f i).symm).closed ht
    have hw' : L.f i p ∈ L.part m := by rw [← he,IsometryEquiv.apply_symm_apply]; exact hw
    exact hm (owner hn hs hc.corner hw' ⟨_,hc.mem,rfl⟩)
  have he : (L.f i).symm '' L.part i = L.P := by simp [part,image_image]
  have hs' := L.sum_tip_image (L.f i).symm p hd
  rw [Finset.sum_eq_single i (fun m _ hm => h0 m hm) (by simp), he, L.back_frame,
      tip_shift] at hs'
  exact hs'

theorem pull_touch (L : Dissection n k) (i) (z d e : ℂ) :
    Touch (L.part i) z d e ↔ Touch L.P ((L.f i).symm z) (L.pullDir i d) (L.pullDir i e) := by
  have h (x) : x ∈ L.part i ↔ (L.f i).symm x ∈ L.P := by
    constructor
    · rintro ⟨w,hw,rfl⟩; rwa [IsometryEquiv.symm_apply_apply]
    · exact fun hw => ⟨_,hw,IsometryEquiv.apply_symm_apply ..⟩
  simp only [Touch,probe,frequently_bind,frequently_map,h,L.pull_add]

theorem pull_tip (L : Dissection n k) (i) (z d : ℂ) : tip (L.part i) z d ≠ 0 ↔
    tip L.P ((L.f i).symm z) (L.pullDir i d) ≠ 0 := by
  rw [tip,tip,jump,jump,jump,jump]
  simp only [L.pull_touch,pullDir]
  cases (L.stance i).rev <;> simp only [Bool.false_eq_true,ite_false,ite_true,map_neg,map_mul,
    conj_I,mul_neg,neg_mul,neg_neg,mul_assoc]
  omega


/-! Records on a side and the strictly shorter record forced by cancellation. -/

def records (L : Dissection n k) := {t : ℝ | t ∈ Ioo (0:ℝ) 1 ∧
  ∃ i x b, x ∈ crown n 1 ∧ x ∈ L.part i ∧ trail n (L.part i) x x b t}

theorem finite_records (L : Dissection n k) (hn : 5 ≤ n) : L.records.Finite := by
  have hf (i : Fin k) (x) (hx : x ∈ crown n 1) (b : Bool) : {t | trail n (L.part i) x x b t}.Finite := by
    have hd := out_ne hn (crown_ne hx (by omega) one_ne_zero) b
    have h := (L.region i).finite_tip (adj_ne_zero (by omega : 0 < n) hd b)
    exact h.preimage (show InjOn (fun t : ℝ => x+t • out n b x) _ from
      (show Function.Injective (fun t : ℝ => x+t • out n b x) from
        fun _ _ he => smul_left_injective ℝ hd (add_left_cancel he)).injOn)
  apply (finite_iUnion fun i => (crown_finite (by omega : 0 < n)).biUnion fun x hx =>
    finite_iUnion (hf i x hx)).subset
  rintro t ⟨_,i,x,b,hx,_,ht⟩
  exact mem_iUnion.mpr ⟨i,mem_iUnion₂.mpr ⟨x,hx,mem_iUnion.mpr ⟨b,ht⟩⟩⟩

theorem pull_trail (L : Dissection n k) (i x b t) : trail n (L.part i) x x b t ↔
    trail n L.P ((L.f i).symm x) (L.radius i ((L.f i).symm x)) (L.sense i b) t := by
  rw [trail,trail,L.pull_tip,L.pull_ray,L.pull_adj,L.pull_out,L.radius_pull]
  rfl

theorem Contact.record (hc : L.Contact i p) (ht : t ∈ Ioo (0:ℝ) 1)
    (h : trail n L.P p (L.radius i p) b t) : t ∈ L.records := by
  obtain ⟨c,hc'⟩ := Finite.surjective_of_injective (L.sense_inj i) b
  refine ⟨ht,i,_,c,hc.corner,⟨_,hc.mem,rfl⟩,?_⟩
  rwa [L.pull_trail,hc',IsometryEquiv.symm_apply_apply]

theorem Contact.clear (hc : L.Contact i p) (hn : 5 ≤ n) (hs : L.Separate) (hx : ‖x‖ = 1)
    (hw : Wins b L.P p (orient b (out n b x))) :
    Hepta.tip L.P p (adj n b (out n b x)) = 0 := by
  have hp : 0 < n := by omega
  have hv := out_ne hn (norm_ne_zero_iff.mp (hx.trans_ne one_ne_zero)) b
  rw [hc.tip hn hs (adj_ne_zero hp hv b)]
  by_contra h
  obtain ⟨_,c,he⟩ := tip_incident hn (L.base_norm i) (frame_body hp L.full (L.stance i).u)
    ((adj_norm ..).trans (out_norm hp hx b)) h
  exact no_bend hn hv hw (hc.ray hn hs) c he

private theorem coordinate (hn : 5 ≤ n) (hx : L.radius i p ∈ crown n (L.base i))
    (hw : Wins c L.P q (orient b (out n b (L.radius i p)))) (ht : p + t • out n b (L.radius i p) ∈ L.P) :
    ∃ a ∈ Icc (0:ℝ) 1, q = p + a • out n b (L.radius i p) := by
  have hl := along_lane hn (L.base_ne i) hx b
  have h1 := hl.low _ (radius_in (L := L) hw.mem i)
  have h2 := hw.low _ ht
  rw [lane_line] at h2
  have he := h1.eq_of_not_lt (by simp only [radius,map_sub,sub_lt_sub_iff_right]; exact h2.not_gt) |>.symm
  obtain ⟨a,ha,hq⟩ := lane_point hn (L.base_ne i) hx (radius_in (L := L) hw.mem i) he
  exact ⟨a,ha,sub_left_inj.mp (hq.trans (add_sub_right_comm ..).symm)⟩

private theorem face_at (hw : Wins c L.P (p+a • v) (orient b v)) (ht : p+t • v ∈ L.P)
    (hne : p+t • v ≠ p+a • v) : Face L.P (p+a • v) (orient b v) :=
  ⟨hw.mem,hw.low,_,ht,hne,(lane_line ..).trans (lane_line ..).symm⟩

theorem initial (hn : 5 ≤ n) (hk : 2 ≤ k) (hs : L.Separate) : L.records.Nonempty := by
  obtain ⟨i,p,hp,hmiss⟩ := short_start hn hk hs
  have hv := out_ne hn (crown_ne hp.rad (by omega) (L.base_ne i)) true
  obtain ⟨q,j,hw,hq⟩ := contact_winner hn hs (orient_ne hv true) false
  have ht : p + (0:ℝ) • out n true (L.radius i p) ∈ L.P := by simpa using hp.mem
  obtain ⟨a,ha,rfl⟩ := coordinate hn hp.rad hw ht
  have hlt : a < 1 := ha.2.lt_of_ne fun h => hmiss (by simpa [h] using hq.mem)
  have hne : p ≠ p + a • out n true (L.radius i p) := by
    intro he
    have h := hw
    rw [← he] at h
    have h' : Wins false L.P p (orient false (-out n true (L.radius i p))) := by simpa [orient] using h
    exact h'.no_back (neg_ne_zero.mpr hv) (by simpa using hp.ray hn hs true)
  have hf := face_at hw ht (by simpa only [zero_smul,add_zero] using hne)
  have he : L.radius j (p + a • out n true (L.radius i p)) = L.radius i p * root n := by
    rw [(lane (by omega : 0 < n) true _).1] at hw hf
    exact hq.align hn hs (hp.unit (by omega)) hw hf
  have hd := adj_ne_zero (by omega : 0 < n) hv true
  refine ⟨a,hp.record ⟨ha.1.lt_of_ne fun h => hne (by rw [← h,zero_smul,add_zero]),hlt⟩ (b := true) ?_⟩
  rw [trail,hq.tip hn hs hd,adj_out,show adj n true (L.radius i p) = _ from he.symm,out_true n (L.radius j _)]
  exact tip_start hn (L.base_norm j) (frame_body (by omega) L.full (L.stance j).u) hq.rad

theorem restart (hn : 5 ≤ n) (hs : L.Separate) (hx : L.radius i p ∈ crown n (L.base i))
    (hp : p ∉ L.P) (ht : t ∈ Ioo (0:ℝ) 1) (h : trail n L.P p (L.radius i p) b t) :
    ∃ s ∈ L.records, s < t := by
  have hpos : 0 < n := by omega
  have hu := crown_unit hpos (L.base_norm i) hx
  have hv := out_ne hn (crown_ne hx hpos (L.base_ne i)) b
  obtain ⟨q,j,hw,hq⟩ := contact_winner hn hs (orient_ne hv b) b
  have hm := tip_mem L.shape.closed h
  obtain ⟨a,ha,rfl⟩ := coordinate hn hx hw hm
  have h0 : 0 < a := ha.1.lt_of_ne fun e => hp (by simpa [← e] using hq.mem)
  have hne : p+t • out n b (L.radius i p) ≠ p+a • out n b (L.radius i p) := by
    intro he; apply h; rw [he]; exact hq.clear hn hs hu hw
  have hlt := (hw.before hv hm).lt_of_ne (fun e => hne (by rw [e]))
  have hf := face_at hw hm hne
  obtain ⟨h1,h2,_⟩ := lane hpos b (L.radius i p)
  rw [h1] at hw hf
  have he := (hq.align hn hs (crown_unit hpos (L.base_norm i) (foot_mem hpos hx b)) hw hf).trans h2
  refine ⟨t-a,hq.record ⟨sub_pos.mpr hlt,(sub_lt_self _ h0).trans ht.2⟩ (b := b) ?_,sub_lt_self _ h0⟩
  rwa [trail,he,add_assoc,← add_smul,add_sub_cancel]

theorem not_separate (L : Dissection n k) (hn : 5 ≤ n) (hk : 2 ≤ k) : ¬L.Separate := by
  intro hs
  obtain ⟨t,⟨ht,i,x,b,hx,hi,h⟩,hmin⟩ :=
    exists_min_image _ id (L.finite_records hn) (initial hn hk hs)
  have hp : 0 < n := by omega
  have hd := adj_ne_zero hp (out_ne hn (crown_ne hx hp one_ne_zero) b) b
  have hb : Body (frame n 1) := frame_body hp L.full 1
  obtain ⟨j,hj,hj'⟩ := cancel hd h (lane_clear hn (norm_one (α := ℂ)) hb hx b ht)
  have hm : (L.f j).symm x ∉ L.P := by
    intro he
    exact hj (owner hn hs hx ⟨_,he,IsometryEquiv.apply_symm_apply ..⟩ hi)
  have hc := L.radius_mem j (p := (L.f j).symm x) (by rwa [IsometryEquiv.apply_symm_apply])
  obtain ⟨s,hs',hlt⟩ := restart hn hs hc hm ht ((L.pull_trail j x b t).mp hj')
  exact hlt.not_ge (hmin s hs')

/-- A pair of distinct placements share the preimage of the centre and
send a common prototype point to (possibly different) vertices. Their
given relative motion is a symmetry of the mother polygon. -/
theorem vertex_partner (L : Dissection n k) (hn : 5 ≤ n) (hk : 2 ≤ k) :
    ∃ i j, i ≠ j ∧ L.rel i j 0 = 0 ∧ L.rel i j '' frame n 1 = frame n 1 ∧
      ∃ y ∈ L.P, L.f i y ∈ crown n 1 ∧ L.f j y ∈ crown n 1 := by
  have hn' := L.not_separate hn hk
  unfold Separate at hn'
  push Not at hn'
  obtain ⟨i, j, y, hy, h0, hi, hj, hne⟩ := hn'
  have hc : L.rel i j 0 = 0 := by
    change L.f j (L.center i) = 0
    rw [h0, center, IsometryEquiv.apply_symm_apply]
  have hv : L.rel i j (L.f i y) ∈ crown n 1 := by simpa [rel] using hj
  exact ⟨i, j, hne, hc, crown_motion (by omega) _ hc hi hv, y, hy, hi, hj⟩

/-- The symmetry partner theorem of section 5 of oddsmall/orientation.zh.md.
The motion is the relative motion of the actual given placements. -/
theorem symmetry_partner (L : Dissection n k) (hn : 5 ≤ n) (hk : 2 ≤ k) :
    ∃ i j, i ≠ j ∧ L.rel i j '' frame n 1 = frame n 1 := by
  obtain ⟨i, j, hne, _, hg, _⟩ := L.vertex_partner hn hk
  exact ⟨i, j, hne, hg⟩

/-- The same result with an explicit rotation index and orientation. -/
theorem dihedral_partner (L : Dissection n k) (hn : 5 ≤ n) (hk : 2 ≤ k) :
    ∃ i j, i ≠ j ∧ ∃ a : Bool × Fin n, L.rel i j = Common.sym n a := by
  obtain ⟨i, j, hne, hc, _, y, _, hi, hj⟩ := L.vertex_partner hn hk
  have hp : 0 < n := by omega
  have hv : L.rel i j (L.f i y) ∈ crown n 1 := by simpa [rel] using hj
  obtain ⟨u, b, hu, he⟩ := crown_form hp _ hc hi hv
  let : NeZero n := ⟨hp.ne'⟩
  obtain ⟨r, hr, hu'⟩ := (root_primitive hp).eq_pow_of_pow_eq_one
    (show (u : ℂ)^n = 1 from Eq.trans hu (one_pow n))
  refine ⟨i, j, hne, (b, ⟨r, hr⟩), IsometryEquiv.ext fun z => ?_⟩
  rw [he, Common.sym_apply]
  simp only [hu']

end Poly.Dissection
