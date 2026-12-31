module

public import Poly.Basic
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! The divisibility argument of `hexagon/strips.zh.md`.

The geometric input here consists of the two length identities and the
integrality of S/b. In particular, these statements do not assume that an
arbitrary polygonal dissection admits a parallelogram lift. -/

noncomputable section
namespace Poly.HexStrip

/-- Largest u with u² dividing r, for r > 0. -/
def squarePart (r : ℕ) : ℕ := Nat.findGreatest (fun u => u^2 ∣ r) r

theorem squarePart_dvd {r : ℕ} (hr : 0 < r) : squarePart r ^ 2 ∣ r :=
  Nat.findGreatest_spec (P := fun u => u^2 ∣ r) (show 1 ≤ r from hr) (by simp)

theorem le_squarePart {r u : ℕ} (hr : 0 < r) (hu : u^2 ∣ r) : u ≤ squarePart r :=
  Nat.le_findGreatest (P := fun v => v^2 ∣ r)
    (Nat.le_of_dvd hr (dvd_trans (by rw [pow_two]; exact dvd_mul_right _ _) hu)) hu

theorem squarePart_of_squarefree {r : ℕ} (hr : 0 < r) (hs : Squarefree r) :
    squarePart r = 1 :=
  Nat.isUnit_iff.mp (hs _ (by rw [← pow_two]; exact squarePart_dvd hr))

/-- A gcd-only proof of the valuation estimate. Set g = gcd(r,q²), d = gcd(g,q).
Then g divides d², so (g/d)² divides g, giving g ≤ squarePart(r) * q. -/
theorem gcd_square_le {r q : ℕ} (hr : 0 < r) (hq : 0 < q) :
    Nat.gcd r (q ^ 2) ≤ squarePart r * q := by
  let g := Nat.gcd r (q ^ 2)
  let d := Nat.gcd g q
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hr
  have hd : 0 < d := Nat.gcd_pos_of_pos_left _ hg
  have hdg : d ∣ g := Nat.gcd_dvd_left _ _
  have hdd : g ∣ d * d :=
    Nat.dvd_gcd_mul_gcd_iff_dvd_mul.mpr (by rw [← pow_two]; exact Nat.gcd_dvd_right _ _)
  have hud : g / d ∣ d := (Nat.div_dvd_iff_dvd_mul hdg hd).mpr hdd
  have hsq : (g/d)^2 ∣ r := by
    apply dvd_trans _ (show g ∣ r from Nat.gcd_dvd_left _ _)
    calc
      (g / d)^2 ∣ (g / d) * d := by rw [pow_two]; exact Nat.mul_dvd_mul_left _ hud
      _ = g := Nat.div_mul_cancel hdg
  change g ≤ _
  calc
    g = (g/d) * d := (Nat.div_mul_cancel hdg).symm
    _ ≤ squarePart r * q := Nat.mul_le_mul (le_squarePart hr hsq) (Nat.gcd_le_right _ hq)

/-- The integer constraint obtained after cancelling the positive width. -/
def feasible (n k : ℕ) : Prop :=
  ∃ q N M : ℕ, 0 < q ∧ 0 < N ∧
    n.choose 2 * q ^ 2 * N + k*M = k * (n-1) * q

/-- The input identities use positive real lengths S (side), b (width), L
(total trace length), and the integral ratio q = S/b. -/
def lengths (n k : ℕ) : Prop :=
  ∃ (S b L : ℝ) (q N M : ℕ), 0 < S ∧ 0 < b ∧ 0 < L ∧ 0 < q ∧ 0 < N ∧
    S = q*b ∧ (k:ℝ)*b*L = (n.choose 2:ℝ)*S^2 ∧
    (N:ℝ)*L + (M:ℝ)*b = ((n:ℝ)-1)*S

theorem lengths.feasible {n k : ℕ} (h : lengths n k) (hn : 2 ≤ n) :
    HexStrip.feasible n k := by
  obtain ⟨S,b,L,q,N,M,_,hb,_,hq,hN,rfl,h₁,h₂⟩ := h
  refine ⟨q,N,M,hq,hN,?_⟩
  apply Nat.cast_injective (R := ℝ)
  push_cast [Nat.cast_sub (show 1 ≤ n by omega)]
  apply mul_right_cancel₀ (pow_ne_zero 2 hb.ne')
  linear_combination (k:ℝ) * b * h₂ - (N:ℝ) * h₁

theorem feasible.bound {n k : ℕ} (h : feasible n k) (hn : 2 ≤ n) (hk : 0 < k) :
    n ≤ 2 * Nat.gcd k (n.choose 2) * squarePart (k / Nat.gcd k (n.choose 2)) := by
  obtain ⟨q,N,M,hq,hN,he⟩ := h
  let D := Nat.gcd k (n.choose 2)
  let r := k / D
  have hD : 0 < D := Nat.gcd_pos_of_pos_left _ hk
  have hDk : D ∣ k := Nat.gcd_dvd_left _ _
  have hr : 0 < r := Nat.div_pos (Nat.le_of_dvd hk hDk) hD
  have hkr : D*r = k := Nat.mul_div_cancel' hDk
  have hdiv : k ∣ n.choose 2 * (q ^ 2 * N) := by
    rw [← mul_assoc, Nat.dvd_add_iff_left (dvd_mul_right k M), he, mul_assoc]
    exact dvd_mul_right _ _
  have hrd : r ∣ q ^ 2 * N := by
    apply dvd_trans _ (Nat.gcd_dvd_right k (q ^ 2 * N))
    exact (Nat.div_dvd_iff_dvd_mul hDk hD).mpr
      (Nat.dvd_gcd_mul_gcd_iff_dvd_mul.mpr hdiv)
  have hrle : r ≤ squarePart r * q * N := by
    have hpos : 0 < Nat.gcd r (q^2) * Nat.gcd r N :=
      Nat.mul_pos (Nat.gcd_pos_of_pos_left _ hr) (Nat.gcd_pos_of_pos_left _ hr)
    exact (Nat.le_of_dvd hpos (Nat.dvd_gcd_mul_gcd_iff_dvd_mul.mpr hrd)).trans
      (Nat.mul_le_mul (gcd_square_le hr hq) (Nat.gcd_le_right _ hN))
  have hupper : n*q*N ≤ 2*k := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (show 0 < n - 1 by omega) hq)
    calc
      (n - 1)*q*(n*q*N) = 2 * n.choose 2 * q^2 * N := by
        rw [Nat.two_mul_choose_two]
        ring
      _ = 2 * (n.choose 2 * q^2 * N) := by ring
      _ ≤ 2 * (n.choose 2 * q^2 * N + k*M) := Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
      _ = (n - 1)*q*(2*k) := by rw [he]; ring
  change n ≤ 2 * D * squarePart r
  apply Nat.le_of_mul_le_mul_left _ hr
  calc
    r*n ≤ squarePart r*q*N*n := Nat.mul_le_mul_right _ hrle
    _ = squarePart r*(n*q*N) := by ring
    _ ≤ squarePart r*(2*k) := Nat.mul_le_mul_left _ hupper
    _ = r*(2*D*squarePart r) := by rw [← hkr]; ring

theorem lengths.bound {n k : ℕ} (h : lengths n k) (hn : 2 ≤ n) (hk : 0 < k) :
    n ≤ 2 * Nat.gcd k (n.choose 2) * squarePart (k / Nat.gcd k (n.choose 2)) :=
  (h.feasible hn).bound hn hk

theorem feasible.squarefree_bound {n k : ℕ} (h : feasible n k) (hn : 2 ≤ n)
    (hk : 0 < k) (hs : Squarefree k) : n ≤ 2 * Nat.gcd k (n.choose 2) := by
  have hd := Nat.gcd_dvd_left k (n.choose 2)
  have hr := Nat.div_pos (Nat.le_of_dvd hk hd) (Nat.gcd_pos_of_pos_left _ hk)
  simpa only [squarePart_of_squarefree hr (hs.squarefree_of_dvd (Nat.div_dvd_of_dvd hd)), mul_one]
    using h.bound hn hk

theorem feasible.prime_dvd {n k : ℕ} (h : feasible n k) (hp : Nat.Prime n)
    (hn : 2 < n) (hk : 0 < k) (hs : Squarefree k) : n ∣ k := by
  by_contra hd
  have h1 := hp.coprime_iff_not_dvd.mpr hd
  have h2 := hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) hn)
  have hc := (h2.mul_right (Nat.Coprime.coprime_dvd_right
    (Nat.gcd_dvd_left k (n.choose 2)) h1)).symm
  have hdiv : 2 * Nat.gcd k (n.choose 2) ∣ n - 1 := by
    apply hc.dvd_of_dvd_mul_left
    rw [← Nat.two_mul_choose_two]
    exact Nat.mul_dvd_mul_left _ (Nat.gcd_dvd_right _ _)
  have hu := Nat.le_of_dvd (show 0 < n - 1 by omega) hdiv
  have hl := h.squarefree_bound hp.two_le hk hs
  omega

theorem feasible.hexagon {k : ℕ} (h : feasible 3 k) (hk : 0 < k) :
    3 ∣ k ∨ ∃ s : ℕ, 2 ≤ s ∧ s ^ 2 ∣ k := by
  by_cases hs : Squarefree k
  · exact Or.inl (h.prime_dvd Nat.prime_three (by decide) hk hs)
  · rw [Nat.squarefree_iff_prime_squarefree] at hs
    push Not at hs
    obtain ⟨s,hp,hd⟩ := hs
    exact Or.inr ⟨s,hp.two_le,by rw [pow_two]; exact hd⟩

theorem lengths.hexagon {k : ℕ} (h : lengths 3 k) (hk : 0 < k) :
    3 ∣ k ∨ ∃ s : ℕ, 2 ≤ s ∧ s ^ 2 ∣ k := (h.feasible (by decide)).hexagon hk

/-- Solvability of the two length identities is equivalent to a discrete
Diophantine condition. This is a statement about lengths only. -/
theorem lengths_iff {n k : ℕ} (hn : 2 ≤ n) (hk : 0 < k) :
    lengths n k ↔ feasible n k := by
  refine ⟨fun h => h.feasible hn, ?_⟩
  rintro ⟨q,N,M,hq,hN,he⟩
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hC : (0 : ℝ) < n.choose 2 := by exact_mod_cast Nat.choose_pos hn
  refine ⟨q,1,(n.choose 2 : ℝ) * q^2 / k,q,N,M,hq',one_pos,
    div_pos (mul_pos hC (pow_pos hq' 2)) hk',hq,hN,(mul_one _).symm,?_,?_⟩
  · rw [mul_one, mul_div_cancel₀ _ hk'.ne']
  · have he' := congrArg (Nat.cast (R := ℝ)) he
    push_cast [Nat.cast_sub (show 1 ≤ n by omega)] at he'
    apply mul_left_cancel₀ hk'.ne'
    rw [mul_add, mul_left_comm, mul_div_cancel₀ _ hk'.ne']
    linear_combination he'

/-- For the hexagon the numerical obstruction is sharp at the level of
lengths. The witnesses come from the rhombus family and the bent bands. -/
theorem hexagon_lengths_iff {k : ℕ} (hk : 0 < k) :
    lengths 3 k ↔ 3 ∣ k ∨ ∃ s : ℕ, 2 ≤ s ∧ s ^ 2 ∣ k := by
  refine ⟨fun h => h.hexagon hk, ?_⟩
  rw [lengths_iff (by decide) hk]
  rintro (⟨t,rfl⟩ | ⟨s,hs,t,rfl⟩)
  · have ht : 0 < t := Nat.pos_of_mul_pos_left hk
    refine ⟨1,t,1,by decide,ht,?_⟩
    norm_num [show Nat.choose 3 2 = 3 by decide]
    ring
  · have ht : 0 < t := Nat.pos_of_mul_pos_left hk
    refine ⟨s,t,2*s-3,by omega,ht,?_⟩
    rw [show Nat.choose 3 2 = 3 by decide, show 3 - 1 = 2 by decide]
    calc
      3 * s ^ 2 * t + s ^ 2 * t * (2 * s - 3) = s^2*t*((2*s-3)+3) := by ring
      _ = s ^ 2 * t * 2 * s := by rw [Nat.sub_add_cancel (by omega)]; ring

end Poly.HexStrip
