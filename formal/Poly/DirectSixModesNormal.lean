module

public import Poly.DirectSixModesOrder

@[expose] public section

/-! Normalization of the primitive character and of the common angular
factor by a permutation and rotation of the prototype. -/

noncomputable section
namespace Poly.DirectSix.Modes
open Hepta Finset

variable {m j : ℕ} {u : Fin 6 → ℂ}

private def decode (n : ℕ) : Fin 6 :=
  if n=6 then 0 else if n=12 then 1 else if n=18 then 2 else if n=24 then 3 else
    if n=5 then 4 else 5

private def rename (a : Fin 30) (i : Fin 6) : Fin 6 := decode (a.val * exponents i % 30)

set_option maxHeartbeats 1000000 in
private theorem rename_data (a : Fin 30) (ha : a.val.Coprime 30) :
    (∀ i, exponents (rename a i) = (a.val * exponents i) % 30) ∧
      ∀ i j, rename a i = rename a j → i = j := by
  revert ha a
  decide +kernel

private theorem rename_root {z : ℂ} (hz : IsPrimitiveRoot z 30) :
    ∃ p : Equiv.Perm (Fin 6), ∀ i, root 30 ^ exponents (p i) = z ^ exponents i := by
  have hr := root_primitive (by decide : 0<30)
  obtain ⟨a,ha,rfl⟩ := hr.eq_pow_of_pow_eq_one hz.pow_eq_one
  obtain ⟨he,hi⟩ := rename_data ⟨a,ha⟩ ((hr.pow_iff_coprime (by decide) a).mp hz)
  have hinj : Function.Injective (rename ⟨a,ha⟩) := fun _ _ => hi _ _
  refine ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hinj),fun i => ?_⟩
  change root 30 ^ exponents (rename ⟨a,ha⟩ i) = _
  rw [he,← pow_mul,reduce_power hr.pow_eq_one (a * exponents i)]

private theorem isolate (hm : 0<m) (h30 : 30∣m) (hu : ∀ i, u i^m=1)
    (hj : IsPrimitiveRoot (root m ^ j) 30)
    (e : Equiv.Perm (Fin 6)) (r : ℂ)
    (he : ∀ i, u (e i) ^ j = r * (root m ^ j) ^ exponents i) :
    ∃ (s : ℂ) (b : Fin 6 → ℕ), ‖s‖=1 ∧ (∀ i, u (e i)=s*root m ^ b i) ∧
      (∀ i, b i < m) ∧ (∀ i, b i % 30 = exponents i) ∧ b 5 = 25 := by
  let : NeZero m := ⟨hm.ne'⟩
  let ζ := root m
  have hζ : IsPrimitiveRoot ζ m := root_primitive hm
  let s := u (e 5) / ζ ^ 25
  have hsm : s ^ m = 1 := by rw [div_pow,hu,root_pow_n hm,div_one]
  have hsj : s ^ j = r := by
    unfold s
    rw [div_pow,he,show exponents 5 = 25 by decide,← pow_mul ζ 25,mul_comm 25,pow_mul]
    exact mul_div_cancel_right₀ _ (pow_ne_zero _ (pow_ne_zero _ (hζ.ne_zero hm.ne')))
  have hs : ‖s‖=1 := Complex.norm_eq_one_of_pow_eq_one hsm hm.ne'
  have hs0 : s ≠ 0 := by intro h; simp [h] at hs
  have hx (i) : (u (e i)/s)^m=1 := by rw [div_pow,hu,hsm,div_one]
  choose b hb hbe using fun i => hζ.eq_pow_of_pow_eq_one (hx i)
  have hex (i) : u (e i) = s * ζ ^ b i := by rw [hbe,mul_div_cancel₀ _ hs0]
  refine ⟨s,b,hs,hex,hb,fun i => ?_,?_⟩
  · have heq := he i
    rw [hex,mul_pow,hsj,← pow_mul ζ (b i),mul_comm (b i),pow_mul] at heq
    have hr : r ≠ 0 := hsj ▸ pow_ne_zero j hs0
    have h := pow_mod hj (by decide) (mul_left_cancel₀ hr heq)
    exact h.trans (Nat.mod_eq_of_lt ((by decide : ∀ i, exponents i < 30) i))
  · have h := hex 5
    have h₅ : s * ζ ^ 25 = u (e 5) := div_mul_cancel₀ _ (pow_ne_zero _ (hζ.ne_zero hm.ne'))
    exact hζ.pow_inj (hb 5) (by have := Nat.le_of_dvd hm h30; omega)
      (mul_left_cancel₀ hs0 (h.symm.trans h₅.symm))

theorem normalize (hm : 0<m) (hu : ∀ i, u i^m=1) (hj : IsPrimitiveRoot (root m ^ j) 30)
    (e : Equiv.Perm (Fin 6)) (r : ℂ)
    (he : ∀ i, u (e i) ^ j = r * root 30 ^ exponents i) :
    30 ∣ m ∧ ∃ (p : Equiv.Perm (Fin 6)) (s : ℂ) (b : Fin 6 → ℕ), ‖s‖=1 ∧
      (∀ i, u (p i)=s*root m ^ b i) ∧ (∀ i, b i < m) ∧
      (∀ i, b i % 30 = exponents i) ∧ b 5 = 25 := by
  have h30 := hj.dvd_of_pow_eq_one m (root_pow_n hm j)
  obtain ⟨d,hd⟩ := rename_root hj
  refine ⟨h30,d.trans e,isolate hm h30 hu hj _ r ?_⟩
  intro i
  rw [Equiv.trans_apply,he,hd]

end Poly.DirectSix.Modes
