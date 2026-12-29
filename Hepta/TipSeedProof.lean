module
public import Hepta.TipSeed
public import Hepta.SunWorld

@[expose] public section
noncomputable section
namespace Hepta.Tip
open Complex
open scoped ComplexConjugate

open Real (pi)
open Q42 Gap Mix.Play Sun


structure Start (G : Goal) where
  v : Params
  D : Lamps
  bounds : Satisfies v G.rows
  same : ∀ p q k, coord v (Sun.diff p q)=(k:ℤ) →
    ∀ b i, D.q (supply p b i)=D.q (supply q b i)
  hole : ∀ p, D.occ p=1 → ∀ n : ℤ, coord v p=n ∨ 1/7≤|coord v p-n|

namespace Start
variable {G : Goal} (S : Start G) {C : List Col}

theorem collision (h : S.D.picked C) {r s t : ℕ} {k : ℤ} {l m : SumCode}
    (he : Sun.clash C G.rows r s t k l m) : False := by
  unfold Sun.clash at he
  split at he
  next u v hu hv =>
    simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,bne_iff_ne,decide_eq_true_eq] at he
    rcases he with ⟨⟨⟨⟨hb,hs⟩,ht⟩,hn⟩,hh⟩
    have hx := h u (List.mem_of_getElem? hu)
    have hy := h v (List.mem_of_getElem? hv)
    rcases hh with he|⟨he,hf⟩
    · exact S.D.separate u v hx hy s t hs ht hn hb he
    have ha := S.D.cap (u.arm s)
    have hd := S.D.law (u.arm s) (tag u s)
    have h₀ : S.D.q (supply (u.arm s) (tag u s) s)=1 := by rw [home u hs,hx]
    have h₁ : S.D.q (supply (u.arm s) (tag u s) t)=1 := by
      rw [S.same _ _ k (exact_angle S.bounds he hf),hb,home v ht,hy]
    interval_cases s <;> interval_cases t <;> omega
  contradiction

theorem ice {u : Col} (hu : S.D.q u=1) {i : ℕ} (hi : i<3) {n : ℤ} {b : Bool}
    (hc : Satisfies S.v (icy u i n b)) : False := by
  have ht := S.hole _ (S.D.follows u hu i hi) n
  have hl := (hc _ (List.getElem_mem (n:=0) (by simp [icy]))).2 rfl
  have hr := (hc _ (List.getElem_mem (n:=1) (by simp [icy]))).2 rfl
  simp only [coord,le_abs] at ht
  cases b <;> simp [icy,line,Row.eval] at hl hr <;>
    rcases ht with ht|ht|ht <;> linarith

theorem reach_all (h : S.D.picked C) {L : List Site} {ls : List Link}
    (ht : matching G.rows C L ls) : ∀ p∈L, S.D.q ⟨p,false⟩=1 := by
  induction L generalizing ls with
  | nil => simp
  | cons p ps ih =>
    rcases ls with _|⟨⟨i,k,l,r⟩,xs⟩
    · contradiction
    rw [matching] at ht
    cases he : C[i]? with
    | none => simp [he] at ht
    | some u =>
      simp only [he,Bool.and_eq_true] at ht
      intro q hq
      rcases List.mem_cons.mp hq with rfl|hq
      · have hb : u.b=false := by simpa using ht.1.1.1
        have hz := S.same _ _ k (exact_angle S.bounds ht.1.1.2 ht.1.2) true 2
        have hu := h u (List.mem_of_getElem? he)
        change S.D.q ⟨u.pt,false⟩=S.D.q ⟨q,false⟩ at hz
        rw [← hz,← hb];exact hu
      exact ih ht.2 _ hq

theorem check (t : Seed) (h : S.D.picked C) (ht : t.check G C) :
    G.want≠[] ∧ ∀ p∈G.want, S.D.q ⟨p,false⟩=1 := by
  induction t generalizing C with
  | clash r s t k l m => exact (S.collision h ht).elim
  | cold i n b l =>
    cases C with
    | nil => contradiction
    | cons u t =>
      simp only [Seed.check,Bool.and_eq_true,decide_eq_true_eq] at ht
      exact (S.ice (h _ List.mem_cons_self) ht.1 (several S.bounds ht.2)).elim
  | found ls =>
    rw [Seed.check,Bool.and_eq_true] at ht
    exact ⟨fun he => by simp [he] at ht,S.reach_all h ht.2⟩
  | pick r b u v w i j k =>
    simp only [Seed.check,Bool.and_eq_true] at ht
    rcases S.D.split _ (S.D.lit h r) b with he|he|he
    · exact i (h.add he) ht.1.1
    · exact j (h.add he) ht.1.2
    exact k (h.add he) ht.2

theorem sound (hw : Won G) : G.want≠[] ∧ ∀ p∈G.want, S.D.q ⟨p,false⟩=1 := by
  obtain ⟨t,ht⟩ := hw
  exact S.check t (by simp [Lamps.picked]) ht

end Start
end Hepta.Tip

