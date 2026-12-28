module
public import Hepta.Sector
public import Hepta.Pose42

@[expose] public section
namespace Hepta.Q42
open Complex
open scoped ComplexConjugate


def twist (b : Bool) (j : ℕ) := if b then 41*j else j

theorem Compass.twist_re {ρ : ℂ} (h : Compass ρ) (j : ℕ) :
    ρ^(41*j) = conj (ρ^j) := by rw [pow_mul,h.reverse 41 1 rfl,pow_one,map_pow]

theorem Compass.twist_act {ρ : ℂ} (h : Compass ρ) (b : Bool) (j : ℕ) :
    ρ^(twist b j) = swapConj b (ρ^j) := by cases b <;> simp [twist,h.twist_re]

namespace Step
def id : Step := ⟨false,0⟩
def chain (f g : Step) : Step :=
  ⟨f.rev ^^ g.rev,(f.angle+twist f.rev g.angle)%42⟩
def back (f : Step) : Step := ⟨f.rev,(twist (!f.rev) f.angle)%42⟩
def phase (f : Step) (a : ℕ) := twist f.rev (a+f.angle) % 42
def stable (f : Step) : Bool := f.angle % 6 == 0

noncomputable def act (f : Step) (ρ p : ℂ) := ρ^f.angle * swapConj f.rev p
noncomputable def motion (f : Step) {ρ : ℂ} (h : Compass ρ) : Iso :=
  viewIso (f.rev,⟨ρ^f.angle,by
    change ρ^f.angle ∈ Metric.sphere (0:ℂ) 1
    rw [Metric.mem_sphere,dist_zero_right,h.un]⟩)

theorem id_act (ρ p : ℂ) : id.act ρ p = p := by simp [act,id]
theorem motion_apply (f : Step) {ρ : ℂ} (h : Compass ρ) (p : ℂ) :
    f.motion h p = f.act ρ p := by
  rcases f with ⟨_|_,i⟩ <;> rfl

theorem act_line (f : Step) (ρ p q : ℂ) (a b : ℝ) :
    f.act ρ (a*p+b*q) = a*f.act ρ p+b*f.act ρ q := by
  rcases f with ⟨_|_,i⟩ <;> simp [act] <;> ring

variable {ρ : ℂ} (h : Compass ρ)
include h

theorem chain_act (f g : Step) (p : ℂ) :
    (f.chain g).act ρ p = f.act ρ (g.act ρ p) := by
  simp only [act,chain,pow_mod_eq h.prim.pow_eq_one,pow_add,h.twist_act]
  rcases f with ⟨_|_,i⟩ <;> rcases g with ⟨_|_,j⟩ <;> simp [mul_assoc]

theorem back_act (f : Step) (p : ℂ) : f.back.act ρ (f.act ρ p) = p := by
  have hh : ∀ i : ℕ, conj (ρ^i)*ρ^i = 1 := fun i => by
    rw [mul_comm,mul_conj',h.un]; norm_num
  rcases f with ⟨_|_,i⟩ <;>
    simp [act,back,pow_mod_eq h.prim.pow_eq_one,twist,h.twist_re,← mul_assoc,-map_pow,hh]
  rw [mul_comm _ (conj _),hh,one_mul]

theorem phase_act (f : Step) (n : ℕ) (p : ℂ) :
    (ρ^n * f.act ρ p).re = (ρ^(f.phase n)*p).re := by
  rw [phase,pow_mod_eq h.prim.pow_eq_one,h.twist_act,act,← mul_assoc,← pow_add]
  rcases f with ⟨_|_,i⟩
  · rfl
  · simp [mul_re,-map_pow]

theorem preserves (f : Step) (hf : f.stable) (p : ℂ) :
    f.motion h p ∈ frame 7 1 ↔ p ∈ frame 7 1 := by
  have ha : 6 ∣ f.angle := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hf)
  obtain ⟨n,hn⟩ := ha
  rw [motion_apply,act,hn,spin_frame (h.corner n)]
  cases f.rev
  · rfl
  · have he (t : ℂ) (ht : t ∈ frame 7 1) : conj t ∈ frame 7 1 := by
      have he' : conj t ∈ flip (frame 7 1) := ⟨_,ht,rfl⟩
      rwa [flip_frame] at he'
    exact ⟨fun hp => by simpa using he (conj p) hp,he p⟩

end Step
end Hepta.Q42

