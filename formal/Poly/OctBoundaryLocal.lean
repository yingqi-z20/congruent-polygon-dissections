module

public import Poly.OctBoundarySteps
public import Poly.OctBoundaryContact

@[expose] public section

/-! A potential on the two long traces and both end sweeps of each row.
In a group satisfying Flat, the last corner reached along the two routes
has the same value. On the interior of a shared sweep we only need the
two adjacent cells to agree. -/

noncomputable section
namespace Poly.HexStrip.Rows.Oct
open Set Hepta
variable {k m : ℕ} {R : Rows 4 k m} {D : R.PerpData} {G : Type} [Group G]
  (O : OddData D) (g : Dir → G)

def level (R : Rows 4 k m) (i : Index k m) (z : ℂ) :=
  (paraMap (R.T.p i) (R.T.hu i) (R.T.hv i)).symm z

def localValue (i : Index k m) (z : ℂ) : G :=
  let p := R.T.p i
  let s := i.1
  let n := i.2.val
  let j := R.A.V i
  let t := level R i z
  if t.1 = 0 then runTo O g s n * travel D g j p z
  else if t.1 = 1 then wide D g s * runTo O g s n * travel D g j (p + R.T.u i) z
  else if t.2 = 0 then runTo O g s n * travel D g (R.axis s) p z
  else runTo O g s (n+1) * travel D g (R.axis s) (p + R.T.v i) z

variable (i : Index k m)

theorem level_at (R : Rows 4 k m) (a b : ℝ) :
    level R i (R.T.p i + a • R.T.u i + b • R.T.v i) = (a,b) :=
  by rw [level,Homeomorph.symm_apply_eq,paraMap_apply]

theorem level_left (R : Rows 4 k m) (b : ℝ) :
    level R i (R.T.p i + b • R.T.v i) = (0,b) := by
  simpa only [zero_smul,add_zero] using level_at i R 0 b

theorem level_right (R : Rows 4 k m) (b : ℝ) :
    level R i (R.T.p i + R.T.u i + b • R.T.v i) = (1,b) := by
  simpa only [one_smul] using level_at i R 1 b

theorem local_left (b : ℝ) :
    localValue O g i (R.T.p i + b • R.T.v i) =
      runTo O g i.1 i.2.val * travel D g (R.A.V i) (R.T.p i) (R.T.p i + b • R.T.v i) := by
  simp only [localValue,level_left,↓reduceIte]

theorem local_right (b : ℝ) :
    localValue O g i (R.T.p i + R.T.u i + b • R.T.v i) =
      wide D g i.1 * runTo O g i.1 i.2.val *
        travel D g (R.A.V i) (R.T.p i + R.T.u i) (R.T.p i + R.T.u i + b • R.T.v i) := by
  simp only [localValue,level_right,one_ne_zero,↓reduceIte]

/-- Exact values at the four corners. -/
theorem cornerA : localValue O g i (R.T.p i) = runTo O g i.1 i.2.val := by
  simpa [travel_self] using local_left O g i 0

theorem cornerB : localValue O g i (R.T.p i + R.T.u i) =
    wide D g i.1 * runTo O g i.1 i.2.val := by
  simpa [travel_self] using local_right O g i 0

theorem cornerC : localValue O g i (R.T.p i + R.T.v i) = runTo O g i.1 (i.2.val+1) := by
  rcases i with ⟨s,l⟩
  have h := local_left O g (s,l) 1
  rw [one_smul] at h
  have ht := step_leg O g s l
  rw [R.vertex_at,R.vertex_next] at ht
  rw [h,ht,run_next]

theorem cornerD : localValue O g i (R.T.p i + R.T.v i + R.T.u i) =
    wide D g i.1 * runTo O g i.1 (i.2.val+1) := by
  rcases i with ⟨s,l⟩
  have h := local_right O g (s,l) 1
  rw [one_smul,add_right_comm] at h
  have ht := step_other O g s l
  rw [R.vertex_at,R.vertex_next,sweep,← R.same s l R.first] at ht
  rw [h,ht,run_next,mul_assoc]

theorem wide_left (D : R.PerpData) :
    travel D g (R.axis i.1) (R.T.p i) (R.T.p i + R.T.u i) = wide D g i.1 := by
  rcases i with ⟨s,l⟩
  have ht := step_wide D g s l.val
  rw [R.vertex_at,sweep,← R.same s l R.first] at ht
  exact ht

theorem wide_right (D : R.PerpData) :
    travel D g (R.axis i.1) (R.T.p i + R.T.v i) (R.T.p i + R.T.v i + R.T.u i) =
      wide D g i.1 := by
  rcases i with ⟨s,l⟩
  have ht := step_wide D g s (l.val+1)
  rw [R.vertex_next,sweep,← R.same s l R.first] at ht
  exact ht

theorem sweep_openA (a : ℝ) (h0 : a ≠ 0) (h1 : a ≠ 1) :
    localValue O g i (R.T.p i + a • R.T.u i) = runTo O g i.1 i.2.val *
      travel D g (R.axis i.1) (R.T.p i) (R.T.p i + a • R.T.u i) := by
  have he := level_at i R a 0
  rw [zero_smul,add_zero] at he
  simp only [localValue,he,h0,h1,↓reduceIte]

theorem sweep_openB (a : ℝ) (h0 : a ≠ 0) (h1 : a ≠ 1) :
    localValue O g i (R.T.p i + R.T.v i + a • R.T.u i) = runTo O g i.1 (i.2.val+1) *
      travel D g (R.axis i.1) (R.T.p i + R.T.v i) (R.T.p i + R.T.v i + a • R.T.u i) := by
  have he := level_at i R a 1
  rw [one_smul,add_right_comm] at he
  simp only [localValue,he,h0,h1,one_ne_zero,↓reduceIte]

theorem local_start (h : i.2 = R.first) (a : ℝ) :
    localValue O g i (R.T.p i + a • R.T.u i) = runTo O g i.1 i.2.val *
      travel D g (R.axis i.1) (R.T.p i) (R.T.p i + a • R.T.u i) := by
  by_cases h0 : a = 0
  · rw [h0,zero_smul,add_zero,cornerA,travel_self,mul_one]
  by_cases h1 : a = 1
  · rw [h1,one_smul,cornerB,wide_left,show i.2.val = 0 by rw [h]; rfl,run_zero,mul_one,one_mul]
  exact sweep_openA O g i a h0 h1

theorem local_finish (hf : Flat O g) (h : i.2 = R.last) (a : ℝ) :
    localValue O g i (R.T.p i + R.T.v i + a • R.T.u i) = runTo O g i.1 (i.2.val+1) *
      travel D g (R.axis i.1) (R.T.p i + R.T.v i) (R.T.p i + R.T.v i + a • R.T.u i) := by
  by_cases h0 : a = 0
  · rw [h0,zero_smul,add_zero,cornerC,travel_self,mul_one]
  by_cases h1 : a = 1
  · have hl : i.2.val + 1 = m := by rw [h]; change m-1+1=m; have := R.hm; omega
    rw [h1,one_smul,cornerD,wide_right,hl,hf]
  exact sweep_openB O g i a h0 h1

theorem joint_eq {i j : Index k m} (h : Next i j) {x : ℂ}
    (hi : x ∈ R.T.tile i) (hj : x ∈ R.T.tile j) :
    localValue O g i x = localValue O g j x := by
  obtain ⟨a,_,rfl⟩ := h.shared hi hj
  obtain ⟨hp,hu,_⟩ := h.join R
  by_cases h0 : a = 0
  · rw [h0,zero_smul,add_zero,cornerA,hp,cornerC,h.1,h.2]
  by_cases h1 : a = 1
  · rw [h1,one_smul,cornerB,hp,hu,cornerD,h.1,h.2]
  rw [sweep_openA O g j a h0 h1,hp,hu,sweep_openB O g i a h0 h1,h.1,h.2]

end Poly.HexStrip.Rows.Oct
