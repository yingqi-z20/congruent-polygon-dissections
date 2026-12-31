module

public import Poly.Winding
public import Poly.WindingTileFrame

@[expose] public section

/-! Integer indicator functions modulo finitely many affine lines.
The second subgroup argument records the actual allowed differences.
All further equalities are in additive groups, with no cancellation of
a common integer factor in a quotient. -/

noncomputable section
namespace Poly.Signed
open Set Hepta Complex Winding
open scoped Classical

abbrev Fn := ℂ → ℤ

structure Line where
  p : ℂ
  d : ℂ
  ne : d ≠ 0

def Off (P : ℂ → Prop) : Prop :=
  ∃ L : Set Line, L.Finite ∧ ∀ z : ℂ, (∀ l ∈ L, det l.d (z-l.p) ≠ 0) → P z

namespace Off
variable {P Q : ℂ → Prop}

theorem of_all (h : ∀ z, P z) : Off P := ⟨∅,finite_empty,fun z _ => h z⟩

theorem mono (h : Off P) (h' : ∀ z, P z → Q z) : Off Q := by
  obtain ⟨L,hL,hp⟩ := h
  exact ⟨L,hL,fun z hz => h' z (hp z hz)⟩

theorem and (h : Off P) (g : Off Q) : Off (fun z => P z ∧ Q z) := by
  obtain ⟨L,hL,hp⟩ := h
  obtain ⟨M,hM,hq⟩ := g
  exact ⟨L ∪ M,hL.union hM,fun z hz =>
    ⟨hp z (fun l hl => hz l (Or.inl hl)),hq z (fun l hl => hz l (Or.inr hl))⟩⟩

theorem all {ι : Type*} [Finite ι] {P : ι → ℂ → Prop} (h : ∀ i, Off (P i)) :
    Off (fun z => ∀ i, P i z) := by
  choose L hL hp using h
  exact ⟨⋃ i, L i,finite_iUnion hL,fun z hz i => hp i z (fun l hl => hz l (mem_iUnion.mpr ⟨i,hl⟩))⟩

theorem line (a : ℂ) {d : ℂ} (hd : d ≠ 0) : Off (fun z => det d (z-a) ≠ 0) :=
  ⟨{⟨a,d,hd⟩},finite_singleton _,fun _ hz => hz _ (mem_singleton _)⟩

theorem vertical (a : ℂ) : Off (fun z => z.re ≠ a.re) := by
  apply (line a I_ne_zero).mono
  intro z hz h
  simp [det,h] at hz

theorem good {a b c : ℂ} (h : 0 < det (b-a) (c-a)) : Off (fun z => Good z a b c) := by
  have hn {x y w : ℂ} (hx : 0 < det (y-x) (w-x)) : y-x ≠ 0 := by
    intro he
    simp [he,det] at hx
  have h' : 0 < det (c-b) (a-b) := by rwa [det_rotate]
  have h'' : 0 < det (a-c) (b-c) := by rwa [det_rotate]
  exact (vertical a).and ((vertical b).and ((vertical c).and
    ((line a (hn h)).and ((line b (hn h')).and (line c (hn h''))))))

/-- Removing finitely many genuine lines leaves a dense set. -/
theorem dense (h : Off P) : Dense {z | P z} := by
  obtain ⟨L,hL,hp⟩ := h
  let U := fun l : L => {z : ℂ | det l.val.d (z-l.val.p) ≠ 0}
  have ho (l : L) : IsOpen (U l) := isOpen_ne_fun (continuous_det _ _) continuous_const
  have hd (l : L) : Dense (U l) := by
    have hdet : 0 < det ((l.val.p+l.val.d)-l.val.p) ((l.val.p+l.val.d*I)-l.val.p) := by
      rw [add_sub_cancel_left,add_sub_cancel_left]
      have he : det l.val.d (l.val.d*I) = normSq l.val.d := by
        simp [det,normSq_apply]
      rw [he]
      exact normSq_pos.mpr l.val.ne
    apply (dense_good hdet).mono
    intro z hz
    simpa only [U,mem_ofPred_eq,add_sub_cancel_left] using hz.2.2.2.1
  have := hL.to_subtype
  apply (dense_iInter_of_isOpen ho hd).mono
  exact fun z hz => hp z (fun l hl => mem_iInter.mp hz ⟨l,hl⟩)

end Off

/-- Functions supported on a finite union of affine lines. -/
def null : AddSubgroup Fn where
  carrier := {f | Off (fun z => f z = 0)}
  zero_mem' := Off.of_all fun _ => rfl
  add_mem' := by
    intro f g hf hg
    exact (Off.and hf hg).mono (fun z h => by simp [h.1,h.2])
  neg_mem' := by
    intro f hf
    exact Off.mono hf (fun z hz => by simp [hz])

def chi (K : Set ℂ) : Fn := fun z => if z ∈ K then 1 else 0

abbrev Q (R : AddSubgroup Fn) := Fn ⧸ (null ⊔ R)

def project (R : AddSubgroup Fn) : Fn →+ Q R := QuotientAddGroup.mk' (null ⊔ R)

theorem project_eq {R : AddSubgroup Fn} {f g : Fn} :
    project R f = project R g ↔ f-g ∈ null ⊔ R := QuotientAddGroup.eq_iff_sub_mem

theorem project_off (R : AddSubgroup Fn) {f g : Fn} (h : Off (fun z => f z = g z)) :
    project R f = project R g :=
  project_eq.mpr (AddSubgroup.mem_sup_left (h.mono fun _ hz => sub_eq_zero.mpr hz))

def piece (R : AddSubgroup Fn) (K : Set ℂ) : Q R := project R (chi K)

def sign (r : ℝ) : ℤ := if 0 < r then 1 else if r < 0 then -1 else 0

theorem sign_neg (r : ℝ) : sign (-r) = -sign r := by
  rcases lt_trichotomy r 0 with h|h|h
  · simp [sign,h,h.not_gt]
  · simp [sign,h]
  · simp [sign,h,h.not_gt]

/-- The class of the actual signed triangle indicator. Degenerate triples
give zero even before removing lines. -/
def A (R : AddSubgroup Fn) (a b c : ℂ) : Q R :=
  sign (det (b-a) (c-a)) • piece R (tri a b c)

theorem A_pos (R : AddSubgroup Fn) {a b c : ℂ} (h : 0 < det (b-a) (c-a)) :
    A R a b c = piece R (tri a b c) := by simp [A,sign,h]

theorem A_zero (R : AddSubgroup Fn) {a b c : ℂ} (h : det (b-a) (c-a) = 0) :
    A R a b c = 0 := by simp [A,sign,h]

theorem A_rotate (R : AddSubgroup Fn) (a b c : ℂ) : A R b c a = A R a b c := by
  rw [A,A,det_rotate a b c,tri_rotate a b c]

theorem det_swap (x y : ℂ) : det x y = -det y x := by unfold det; ring

theorem A_swap (R : AddSubgroup Fn) (a b c : ℂ) : A R a c b = -A R a b c := by
  have he : tri a c b = tri a b c := by
    unfold tri
    congr 1
    ext z
    simp only [mem_insert_iff,mem_singleton_iff]
    tauto
  rw [A,A,det_swap (c-a) (b-a),he,sign_neg,neg_smul]

end Poly.Signed
