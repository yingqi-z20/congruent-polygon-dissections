module
public import Hepta.PetalFlow
public import Hepta.Germ
public import Hepta.Turns

@[expose] public section
noncomputable section
namespace Hepta.Petal
open Complex
open scoped ComplexConjugate


open scoped Classical

def mirror (b : Bool) : Iso :=
  if b then conjLIE.toIsometryEquiv else IsometryEquiv.refl ℂ

@[simp] theorem mirror_apply (b : Bool) (x : ℂ) : mirror b x = swapConj b x := by
  cases b <;> rfl

theorem mirror_map (b : Bool) (x : ℂ) : mirror b x ∈ frame 7 1 ↔ x ∈ frame 7 1 := by
  have h (t : ℂ) (ht : t ∈ frame 7 1) : conj t ∈ frame 7 1 := by
    have he : conj t ∈ flip (frame 7 1) := ⟨_,ht,rfl⟩
    rwa [flip_frame] at he
  cases b
  · rfl
  · simp only [mirror_apply,swapConj_true]
    exact ⟨fun hh => by simpa using h _ hh,h _⟩

def around (c : ℝ) {u : ℂ} (hu : ‖u‖=1) : Iso :=
  let v : Circle := ⟨u,by change u ∈ Metric.sphere (0:ℂ) 1; simpa [Metric.mem_sphere]⟩
  ((IsometryEquiv.addLeft (-c:ℂ)).trans (rotation v).toIsometryEquiv).trans
    (IsometryEquiv.addLeft (c:ℂ))

theorem around_apply (c : ℝ) {u : ℂ} (hu : ‖u‖=1) (x : ℂ) :
    around c hu x = c + u*(x-c) := by
  change (c:ℂ) + u*(-c+x) = _
  ring

/-- The two isolated copies are the prototype and its reflection.  The
other three are expressed relative to an intermediate isometry g. -/
structure Fan (L : Layout 7) (n : ℕ) where
  pos : 0 < n
  η : ℂ
  unit : ‖η‖ = 1
  cyc : η^n = 1
  c : ℝ
  g : Iso
  rev : Bool
  perm : Fin 5 ≃ Fin 5
  single : ∀ x, L.f (perm 0) x = x
  paired : ∀ x, L.f (perm 1) x = conj x
  before : ∀ x, L.f (perm 2) x = c + η^(n-1)*(g x-c)
  after : ∀ x, L.f (perm 3) x = c + η*(g x-c)
  middle : ∀ x, L.f (perm 4) x = swapConj rev (g x)

namespace Fan

variable {L : Layout 7} {n : ℕ} (F : Fan L n)

def wheel (k : ℕ) : Iso := around F.c (u:=F.η^k) (by rw [norm_pow,F.unit,one_pow])
def site (u : Iso) (k : ℕ) (b : Bool) := (u.trans (F.wheel k)).trans (mirror b)

theorem site_apply (u : Iso) (k : ℕ) (b : Bool) (x : ℂ) :
    F.site u k b x = swapConj b (F.c+F.η^k*(u x-F.c)) := by
  simp only [site,wheel,IsometryEquiv.trans_apply,mirror_apply,around_apply]

@[simp] theorem site_zero (u : Iso) : F.site u 0 false = u := by
  ext x : 1
  rw [site_apply,swapConj_false,pow_zero,one_mul,add_sub_cancel]

theorem invert : ∀ j, conj (F.η^j) * F.η^j = 1 := by
  intro j
  rw [mul_comm,mul_conj',norm_pow,F.unit,one_pow]; norm_num

theorem reverse : conj F.η = F.η^(n-1) := by
  apply mul_right_cancel₀ (show F.η≠0 from norm_ne_zero_iff.mp (by rw [F.unit]; exact one_ne_zero))
  rw [← pow_succ,Nat.sub_add_cancel F.pos,F.cyc]
  simpa using F.invert 1

theorem before_eq (u : Iso) (k : ℕ) (b : Bool) :
    (F.site u k b).trans (L.f (F.perm 2)).symm =
      (F.site u (if b then (k+n-1)%n else (k+1)%n) b).trans F.g.symm := by
  have hh : F.η^(n-1)*F.η=1 := by rw [← pow_succ,Nat.sub_add_cancel F.pos,F.cyc]
  ext x : 1
  rw [IsometryEquiv.trans_apply,IsometryEquiv.trans_apply,eq_comm,IsometryEquiv.eq_symm_apply,
      F.before,IsometryEquiv.apply_symm_apply,site_apply,site_apply]
  cases b <;> simp only [Bool.false_eq_true,ite_true,ite_false,pow_mod_eq F.cyc]
  · simp only [swapConj_false,pow_succ,add_sub_cancel_left]
    linear_combination F.η^k * (u x-F.c) * hh
  · have ha : F.η*F.η^((k+n)-1)=F.η^k := by
      rw [← pow_succ',Nat.sub_add_cancel (by have := F.pos; omega),pow_add,F.cyc,mul_one]
    simp only [swapConj_true,map_add,map_mul,map_sub,conj_ofReal,add_sub_cancel_left]
    rw [← F.reverse,← mul_assoc,← map_mul,ha]

theorem after_eq (u : Iso) (k : ℕ) (b : Bool) :
    (F.site u k b).trans (L.f (F.perm 3)).symm =
      (F.site u (if b then (k+1)%n else (k+n-1)%n) b).trans F.g.symm := by
  ext x : 1
  rw [IsometryEquiv.trans_apply,IsometryEquiv.trans_apply,eq_comm,IsometryEquiv.eq_symm_apply,
      F.after,IsometryEquiv.apply_symm_apply,site_apply,site_apply]
  cases b <;> simp only [Bool.false_eq_true,ite_true,ite_false,pow_mod_eq F.cyc]
  · have ha : F.η*F.η^((k+n)-1)=F.η^k := by
      rw [← pow_succ',Nat.sub_add_cancel (by have := F.pos; omega),pow_add,F.cyc,mul_one]
    simp only [swapConj_false,add_sub_cancel_left,← mul_assoc,ha]
  · have ha : F.η * conj (F.η ^ (k+1)) = conj (F.η^k) := by
      rw [pow_succ,map_mul,← mul_assoc,mul_right_comm,mul_conj',F.unit]; simp
    simp only [swapConj_true,map_add,conj_ofReal,add_sub_cancel_left]
    rw [map_mul,map_mul,← mul_assoc,ha]

end Fan
end Hepta.Petal
