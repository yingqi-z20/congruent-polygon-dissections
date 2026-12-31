module

public import Existence.Nine.DescentData
public import Existence.Nine.Model

/-! Descent to the central disk, following Section 3.1 of the proof of the
nonagon 24-dissection. Closed half-plane tests include all boundaries. -/

@[expose] public section
namespace Existence.Nine

/-- In every layer, outside the central disk there is a word of at most
four edges decreasing the squared norm by at least one thousandth. -/
theorem descent_closed (s : ZMod 3) {x : ℂ} (hp : x ∈ P) (hr : 3/20 < ‖x‖) :
    ∃ t y n, Route s x t y n ∧ n ≤ 2 ∧ ‖y‖^2 + 1/1000 ≤ ‖x‖^2 := by
  obtain ⟨j,hj,_⟩ := Geo.choose_wedge x
  have hp' := (gf_P j x).mpr hp
  have hw : gf j x ∈ Wt := by
    refine Geo.mem_Wt.mpr ⟨hj,?_⟩
    rw [Geo.proj_rot, neg_le]
    exact (mem_P _).mp hp' 4 (by decide)
  obtain ⟨t,y,n,h,hn,hd⟩ := Descent.fundamental mem_P (j • s) hw hp'
    (by rwa [norm_gf])
  have h' := h.map j⁻¹
  rw [inv_smul_smul, gf_inv] at h'
  refine ⟨_,_,_,h',hn,?_⟩
  rw [norm_gf] at hd
  rwa [norm_gf]

theorem descent (s : ZMod 3) {x : ℂ} (_hx : x ∈ D) (hp : x ∈ P) (hr : 3/20 < ‖x‖) :
    ∃ t y n, Route s x t y n ∧ n ≤ 2 ∧ ‖y‖^2 + 1/1000 ≤ ‖x‖^2 :=
  descent_closed s hp hr

end Existence.Nine
