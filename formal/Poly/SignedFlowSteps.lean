module

public import Poly.SignedFlowGraph

@[expose] public section

/-! Displacements reached with a bounded number of signed unit steps.
These are auxiliary words, with no legality condition at intermediate points. -/

noncomputable section
namespace Poly.Signed.Flow.Graph
open Set Hepta Complex
open scoped Classical

abbrev Letter (n : ℕ) := Option (Bool × Fin n)

variable {n p q j k : ℕ} {x y : ℂ} (G : Graph n p q)

def offset : Letter n → ℂ
  | none => 0
  | some (false,i) => G.step i
  | some (true,i) => -G.step i

def disk : ℕ → Finset ℂ
  | 0 => {0}
  | k+1 => Finset.univ.biUnion fun a : Letter n => (disk k).image (· + G.offset a)

theorem mem_disk :
    x ∈ G.disk (k+1) ↔ ∃ a, ∃ y ∈ G.disk k, y + G.offset a = x := by
  rw [disk]
  simp only [Finset.mem_biUnion,Finset.mem_univ,true_and,Finset.mem_image]

theorem card_disk (k : ℕ) : (G.disk k).card ≤ (2*n+1)^k := by
  induction k with
  | zero => simp [disk]
  | succ k ih =>
    rw [disk,pow_succ']
    apply Finset.card_biUnion_le.trans
    have hc : (Finset.univ : Finset (Letter n)).card = 2*n+1 := by simp [Letter]
    simpa only [smul_eq_mul,hc] using
      Finset.sum_le_card_nsmul (Finset.univ : Finset (Letter n))
        (fun a => ((G.disk k).image (· + G.offset a)).card) ((2*n+1)^k)
        (fun _ _ => Finset.card_image_le.trans ih)

variable {G}

theorem disk_succ (h : x ∈ G.disk k) (a : Letter n) : x + G.offset a ∈ G.disk (k+1) :=
  G.mem_disk.mpr ⟨a,x,h,rfl⟩

theorem disk_mono (h : x ∈ G.disk j) (hle : j ≤ k) : x ∈ G.disk k := by
  induction hle with
  | refl => exact h
  | step _ ih => simpa only [offset,add_zero] using disk_succ ih none

@[simp] theorem disk_zero (G : Graph n p q) (k : ℕ) : 0 ∈ G.disk k :=
  disk_mono (by simp [disk] : (0:ℂ) ∈ G.disk 0) (Nat.zero_le _)

theorem disk_plus (h : x ∈ G.disk k) (i : Fin n) : x + G.step i ∈ G.disk (k+1) :=
  disk_succ h (some (false,i))

theorem disk_minus (h : x ∈ G.disk k) (i : Fin n) : x - G.step i ∈ G.disk (k+1) := by
  rw [sub_eq_add_neg]
  exact disk_succ h (some (true,i))

theorem disk_neg (h : x ∈ G.disk k) : -x ∈ G.disk k := by
  induction k generalizing x with
  | zero => simpa [disk] using h
  | succ k ih =>
    obtain ⟨a,y,hy,rfl⟩ := G.mem_disk.mp h
    rcases a with _|⟨_|_,i⟩
    · simpa only [offset,add_zero] using disk_succ (ih hy) none
    · convert disk_minus (ih hy) i using 1
      simp only [offset]; abel
    · convert disk_plus (ih hy) i using 1
      simp only [offset]; abel

theorem disk_add (hx : x ∈ G.disk j) (hy : y ∈ G.disk k) : x+y ∈ G.disk (j+k) := by
  induction k generalizing y with
  | zero => simp only [disk,Finset.mem_singleton] at hy; simpa [hy] using hx
  | succ k ih =>
    obtain ⟨a,z,hz,rfl⟩ := G.mem_disk.mp hy
    simpa only [add_assoc] using disk_succ (ih hz) a

theorem disk_rot (r : Fin n) (h : x ∈ G.disk k) : rot r*x ∈ G.disk k := by
  induction k generalizing x with
  | zero => simp only [disk,Finset.mem_singleton] at h; simp [h]
  | succ k ih =>
    obtain ⟨a,y,hy,rfl⟩ := G.mem_disk.mp h
    rcases a with _|⟨_|_,i⟩
    · simpa only [offset,add_zero] using disk_succ (ih hy) none
    · simpa only [offset,mul_add,step_add] using disk_plus (ih hy) (r+i)
    · simpa only [offset,mul_add,mul_neg,step_add,sub_eq_add_neg] using disk_minus (ih hy) (r+i)

theorem disk_word (w : Uniform.Word) (hw : ∀ u ∈ w, u.2 < n) :
    Uniform.value n G.s w ∈ G.disk w.length := by
  induction w with
  | nil => simp [Uniform.value]
  | cons u w ih =>
    have h := ih (fun v hv => hw v (List.mem_cons_of_mem _ hv))
    let i : Fin n := ⟨u.2,hw u (List.mem_cons_self ..)⟩
    have he : Uniform.value n G.s (u::w) = Uniform.value n G.s w + G.offset (some (u.1,i)) := by
      rcases u with ⟨_|_,j⟩ <;> simp [Uniform.value,Uniform.unitStep,offset,i,step,rot,add_comm]
    rw [he,List.length_cons]
    exact disk_succ h _

theorem disk_reach (h : Uniform.Reach n G.s j x) : x ∈ G.disk j := by
  obtain ⟨w,hj,hw,he⟩ := h 0
  simpa only [he,pow_zero,one_mul] using disk_mono (disk_word (G := G) w hw) hj

end Poly.Signed.Flow.Graph
