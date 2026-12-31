module

public import Poly.SignedUniformExtract

@[expose] public section

/-! Uniform control of step counts and geometry. The two entries of a
translation template have fixed words at order m. At order n we reindex
the first word and rotate the second by one additional step. -/

noncomputable section
namespace Poly.Signed.Uniform
open Set Hepta Complex Winding

variable {m n : ℕ} {s x : ℂ} {Γ : AddSubgroup ℂ}

abbrev Word := List (Bool × ℕ)

def unitStep (n : ℕ) (s : ℂ) (u : Bool × ℕ) : ℂ :=
  if u.1 then -(s * root n^u.2) else s * root n^u.2

def value (n : ℕ) (s : ℂ) (w : Word) := (w.map (unitStep n s)).sum

theorem word_exists (h : x ∈ lattice m s) : ∃ w : Word, value m s w = x := by
  rw [lattice_eq] at h
  induction h using AddSubgroup.closure_induction with
  | mem _ hx =>
    obtain ⟨j,rfl⟩ := hx
    exact ⟨[(false,j)],by simp [value,unitStep]⟩
  | zero => exact ⟨[],rfl⟩
  | add _ _ _ _ hx hy =>
    obtain ⟨u,rfl⟩ := hx
    obtain ⟨v,rfl⟩ := hy
    exact ⟨u ++ v,by simp [value]⟩
  | neg _ _ hx =>
    obtain ⟨u,rfl⟩ := hx
    refine ⟨u.map (fun k => (!k.1,k.2)),?_⟩
    have he : (unitStep m s ∘ fun k : Bool × ℕ => (!k.1,k.2)) =
        (fun v => -v) ∘ unitStep m s := by
      funext k
      rcases k with ⟨_|_,j⟩ <;> simp [unitStep]
    rw [value,value,List.sum_neg,List.map_map,List.map_map,he]

def route (m n j : ℕ) (w : Word) : Word :=
  w.map (fun k => (k.1,((n/m)*k.2+j)%n))

theorem route_index (hn : 0 < n) (m j : ℕ) (w : Word) :
    ∀ u ∈ route m n j w, u.2 < n := by
  intro u hu
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp hu
  exact Nat.mod_lt _ hn

theorem route_value (hn : 0 < n) (hd : m ∣ n) (s : ℂ) (j : ℕ) (w : Word) :
    value n s (route m n j w) = root n^j * value m s w := by
  have he : (unitStep n s ∘ fun k : Bool × ℕ => (k.1,((n/m)*k.2+j)%n)) =
      (fun k => root n^j * unitStep m s k) := by
    funext k
    rcases k with ⟨_|_,l⟩ <;>
      simp only [Function.comp_apply,unitStep,Bool.false_eq_true,↓reduceIte,
        Boards.Mesh.power_mod hn,pow_add,pow_mul,root_divides hn hd] <;> ring
  rw [route,value,value,List.map_map,he,List.sum_map_mul_left]

def Reach (n : ℕ) (s : ℂ) (J : ℕ) (d : ℂ) : Prop :=
  ∀ j : ℕ, ∃ w : Word, w.length ≤ J ∧ (∀ u ∈ w, u.2 < n) ∧ value n s w = root n^j*d

theorem Template.steps (u : Template (lattice m s)) :
    ∃ J : ℕ, ∀ i : Order m, Reach i.val s J (u.jump i).t := by
  obtain ⟨v,hv⟩ := word_exists u.mem.1
  obtain ⟨w,hw⟩ := word_exists u.mem.2
  refine ⟨v.length+w.length,fun i j =>
    ⟨route m i.val j v ++ route m i.val (j+1) w,?_,?_,?_⟩⟩
  · simp [route]
  · have hn : 0 < i.val := by have := i.property.1; omega
    intro k hk
    exact (List.mem_append.mp hk).elim (route_index hn m j v k) (route_index hn m (j+1) w k)
  · have hn : 0 < i.val := by have := i.property.1; omega
    rw [value,List.map_append,List.sum_append]
    change value _ _ (route m i.val j v) + value _ _ (route m i.val (j+1) w) =
      root i.val^j * atOrder i.val u.t
    rw [route_value hn i.property.2,route_value hn i.property.2,hv,hw,atOrder_eq,
      pow_succ,mul_add,mul_assoc]

def size (v : Vec) := ‖v.1‖ + ‖v.2‖

theorem size_nonneg (v : Vec) : 0 ≤ size v := add_nonneg (norm_nonneg _) (norm_nonneg _)

theorem size_le (n : ℕ) (v : Vec) : ‖atOrder n v‖ ≤ size v := by
  rw [atOrder_eq,size]
  apply (norm_add_le _ _).trans
  rw [norm_mul,root,cis_norm,one_mul]

def Template.bound (u : Template Γ) : ℝ := size u.a + size u.b + size u.c + size u.t

theorem Template.bound_nonneg (u : Template Γ) : 0 ≤ u.bound := by
  rw [bound]
  exact add_nonneg (add_nonneg (add_nonneg (size_nonneg _) (size_nonneg _)) (size_nonneg _))
    (size_nonneg _)

def support (j : Jump Γ) : Set ℂ :=
  tri j.a j.b j.c ∪ tri (j.a+j.t) (j.b+j.t) (j.c+j.t)

private theorem tri_bound {a b c : ℂ} {M : ℝ} (ha : ‖a‖ ≤ M) (hb : ‖b‖ ≤ M) (hc : ‖c‖ ≤ M) :
    tri a b c ⊆ Metric.closedBall (0:ℂ) M := by
  apply convexHull_min _ (convex_closedBall _ _)
  simp only [insert_subset_iff,singleton_subset_iff,Metric.mem_closedBall,dist_zero_right]
  exact ⟨ha,hb,hc⟩

theorem Template.support_le (u : Template (lattice m s)) (i : Order m) :
    support (u.jump i) ⊆ Metric.closedBall (0:ℂ) u.bound := by
  have ha := size_le i.val u.a
  have hb := size_le i.val u.b
  have hc := size_le i.val u.c
  have ht := size_le i.val u.t
  have h₁ := size_nonneg u.a
  have h₂ := size_nonneg u.b
  have h₃ := size_nonneg u.c
  have h₄ := size_nonneg u.t
  simp only [support,jump,bound]
  apply union_subset
  · apply tri_bound <;> linarith
  · apply tri_bound <;> apply (norm_add_le _ _).trans <;> linarith

end Poly.Signed.Uniform
