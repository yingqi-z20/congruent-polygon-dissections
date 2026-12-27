module
public import Hepta.Flag
public import Mathlib.RingTheory.FiniteType

@[expose] public section
noncomputable section
namespace Hepta.Lat
open AddMonoidAlgebra Function

abbrev R (L : AddSubgroup ℂ) := AddMonoidAlgebra ℤ L

variable {L : AddSubgroup ℂ}

def mon (v : L) : R L := single v 1

@[simp] theorem mon_zero : mon (0 : L) = 1 := one_def.symm
theorem mon_mul (v w : L) : mon v * mon w = mon (v+w) := by simp [mon,single_mul_single]

theorem mon_unit (v : L) : IsUnit (mon v) :=
  ⟨⟨mon v, mon (-v),by simp [mon_mul], by simp [mon_mul]⟩,rfl⟩

theorem ext {A : Type*} [Ring A] {f g : R L →+* A} (h : ∀ v, f (mon v) = g (mon v)) :
    f = g := by
  apply AddMonoidAlgebra.ringHom_ext _ h
  have he : f.comp singleZeroRingHom = g.comp singleZeroRingHom := Subsingleton.elim _ _
  exact fun n => DFunLike.congr_fun he n

theorem noetherian (h : L.FG) : IsNoetherianRing (R L) := by
  have hfg : IsAddFG L := h
  exact Algebra.FiniteType.isNoetherianRing ℤ _

variable (P : Ideal (R L))
abbrev Tagged := AddMonoidAlgebra (R L ⧸ P) ℂ

def tagMon (p : ℂ →+ ℂ) : Multiplicative L →* Tagged P where
  toFun v := single (p v.toAdd.val) (Ideal.Quotient.mk P (mon v.toAdd))
  map_one' := by
    change single (p (0:ℂ)) (Ideal.Quotient.mk P (mon 0)) = _
    rw [map_zero,mon_zero,map_one]
    exact one_def.symm
  map_mul' x y := by
    simp [single_mul_single,← map_mul,mon_mul]

def tag (p : ℂ →+ ℂ) : R L →+* Tagged P :=
  liftNCRingHom (Int.castRingHom (Tagged P)) (tagMon P p)
    (fun x y => Int.cast_commute x (tagMon P p y))

@[simp] theorem tag_mon (p) (v : L) :
    tag P p (mon v) = single (p v.val) (Ideal.Quotient.mk P (mon v)) := by
  rw [tag,mon,liftNCRingHom_single,map_one,one_mul]
  rfl

theorem tag_le (p : ℂ →+ ℂ) : RingHom.ker (tag P p) ≤ P := by
  let ε : Tagged P →+* (R L ⧸ P) := liftNCRingHom (RingHom.id _) 1 (fun _ _ => Commute.all ..)
  have he : ε.comp (tag P p) = Ideal.Quotient.mk P := by
    apply ext
    intro v
    rw [RingHom.comp_apply,tag_mon]
    simp [ε,liftNCRingHom_single]
  intro x hx
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  rw [← he,RingHom.comp_apply,RingHom.mem_ker.mp hx,map_zero]

theorem tag_mono {p q : ℂ →+ ℂ} (h : ∀ x, q (p x) = q x) :
    RingHom.ker (tag P p) ≤ RingHom.ker (tag P q) := by
  have he : (mapDomainRingHom _ q).comp (tag P p) = tag P q := by
    refine ext (A := Tagged P) ?_
    intro v
    simp [mapDomainRingHom_apply,mapDomain_single,h]
  intro x hx
  rw [RingHom.mem_ker,← he,RingHom.comp_apply,RingHom.mem_ker.mp hx,map_zero]

theorem tag_rel [P.IsPrime] {p : ℂ →+ ℂ} {v : L} (hv : mon v - 1 ∈ P) :
    mon v - 1 ∈ RingHom.ker (tag P p) ↔ p v.val = 0 := by
  have h : Ideal.Quotient.mk P (mon v) = 1 := by
    rw [← map_one (Ideal.Quotient.mk P),Ideal.Quotient.eq]
    exact hv
  rw [RingHom.mem_ker,map_sub,tag_mon,h,map_one,sub_eq_zero,one_def]
  exact (single_left_injective one_ne_zero).eq_iff

/-- Each independent monomial relation costs one unit of height.
The intermediate primes remember the not-yet-eliminated coordinates. -/
theorem height_rel [P.IsPrime] {n : ℕ} (v : Fin n → L)
    (hi : LinearIndependent ℚ (fun i => (v i).val))
    (hm : ∀ i, mon (v i) - 1 ∈ P) : n ≤ P.height := by
  obtain ⟨p,hp,hq,he⟩ := Height.flag hi
  let Q := fun i => RingHom.ker (tag P (p i))
  have hQ (i) : (Q i).IsPrime := RingHom.ker_isPrime _
  have hlt (a) (ha : a < n) : Q a < Q (a+1) := by
    apply lt_of_le_not_ge (tag_mono P (he a))
    let i : Fin n := ⟨a,ha⟩
    intro h
    have hu : mon (v i) - 1 ∈ Q (a+1) := (tag_rel P (hm i)).mpr (hq i)
    have hz : p a (v i).val = 0 := (tag_rel P (hm i)).mp (h hu)
    exact hi.ne_zero i ((hp i).symm.trans hz)
  exact (Height.chain Q hQ hlt).trans (Ideal.height_mono (tag_le P _))

end Hepta.Lat
