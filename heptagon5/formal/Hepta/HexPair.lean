module
public import Hepta.HexSignal

@[expose] public section
noncomputable section
namespace Hepta.Mirror.Hex
open Complex Jet
open scoped ComplexConjugate

open Gr Finset
variable (M : Hex) {j k : ℕ}


def q := M.F.q
theorem mul : M.m=6*M.q := by rw [m,q,M.F.mul,M.hh]
theorem qpos : 0<M.q := M.F.qpos

def start (i : Fin M.q) := 6*i.val+5
def phaseAt (i : Fin M.q) := (M.u:ℂ)^(M.start i)
theorem start_mod (i) : M.start i%6=5 := by unfold start;omega

theorem distinct : Function.Injective M.phaseAt := by
  have h {i l : Fin M.q} (e : M.phaseAt i=M.phaseAt l) (hle : i≤l) : i=l := by
    let j := 6*(l.val-i.val)
    have he : M.start l=M.start i+j := by unfold start j;omega
    unfold phaseAt at e
    rw [he,pow_add] at e
    have hp : M.m ∣ j := M.periodC.mpr ⟨dvd_mul_right ..,by
      apply mul_left_cancel₀ (pow_ne_zero (M.start i) (Circle.coe_ne_zero M.u))
      rw [mul_one,e.symm]⟩
    by_contra hn
    have ht : 0<j := by unfold j;omega
    have := Nat.le_of_dvd ht hp
    have := M.mul
    unfold j at *
    omega
  intro i l e
  rcases le_total i l with hl|hl
  · exact h e hl
  exact (h e.symm hl).symm

theorem pair_lower (hr : M.rev=true) {ι : Type} [Fintype ι] (idx : ι → ℕ)
    (f : ∀ u w y, M.D.Strand u w y → (∀ i, u (idx i) false=0) →
      ∀ i, u (M.start i) false=0 ∧ u (M.start i+2) false=0) :
    16 ≤ Fintype.card ι := by
  refine le_trans M.F.min_groups (M.D.need_coordinates M.realizes M.sevens idx (fun _ => false) ?_)
  intro u w y hs hz k
  have hv := f u w y hs hz
  by_cases he : k.val%6=1 ∨ k.val%6=5
  · have hu : u k.val false=0 := by
      have hm := M.mul
      have hq := M.qpos
      rcases he with h|h
      · by_cases hk : k.val=1
        · let i : Fin M.q := ⟨M.q-1,by omega⟩
          have ht : M.start i+2=k.val+M.m := by unfold start;dsimp [i];omega
          rw [← hs.periodic k.val,← ht];exact (hv i).2
        let i : Fin M.q := ⟨(k.val-7)/6,by omega⟩
        have ht : M.start i+2=k.val := by unfold start;dsimp [i];omega
        rw [← ht];exact (hv i).2
      · let i : Fin M.q := ⟨k.val/6,by omega⟩
        have ht : M.start i=k.val := by unfold start;dsimp [i];omega
        rw [← ht];exact (hv i).1
    have hu' := M.aligned hr (hs.zero k.val)
    funext b;cases b <;> simp [hu,hu']
  exact M.silent hr (hs.zero _) he

def active : Finset (Fin M.q) := by
  classical
  exact univ.filter fun i => ∃ u w y, M.D.Strand u w y ∧
    ¬(u (M.start i) false=0 ∧ u (M.start i+2) false=0)

theorem active_iff (i) : i∈M.active ↔ ∃ u w y, M.D.Strand u w y ∧
    ¬(u (M.start i) false=0 ∧ u (M.start i+2) false=0) := by
  classical
  simp [active]

theorem eight (hr : M.rev=true) : 8 ≤ M.active.card := by
  classical
  let idx (t : ↥M.active × Bool) := M.start t.1.val + if t.2 then 2 else 0
  have h : 16 ≤ Fintype.card (↥M.active × Bool) := by
    apply M.pair_lower hr idx
    intro u w y hs hz i
    by_cases hi : i ∈ M.active
    · exact ⟨hz (⟨i,hi⟩,false),hz (⟨i,hi⟩,true)⟩
    exact Classical.byContradiction (fun h => hi ((M.active_iff i).mpr ⟨u,w,y,hs,h⟩))
  simp only [Fintype.card_prod,Fintype.card_bool,Fintype.card_coe] at h
  omega

end Hepta.Mirror.Hex

