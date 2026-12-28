module
public import Hepta.CheckedX42
public import Hepta.CastX42

@[expose] public section
namespace Hepta.X42

theorem choose {s : Six E} (hs : s.Live) : ∃ p q, good s p q := by
  obtain ⟨k,hk⟩ := Six.project hs
  let u := (s.times k).rep
  change projective u.a u.b u.c u.d u.e u.f = true at hk
  have h : all (block u.a) = true := by
    simp only [projective,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at hk
    rcases hk with h|⟨h,_⟩
    · rw [h]; exact layer1
    · rw [h]; exact layer0
  have h1 := take_all h (show u.b < 7 from (s.times k).b.val_lt)
  have h2 := take_all h1 (show u.c < 7 from (s.times k).c.val_lt)
  have h3 := take_all h2 (show u.d < 7 from (s.times k).d.val_lt)
  have h4 := take_all h3 (show u.e < 7 from (s.times k).e.val_lt)
  have ht := take_all h4 (show u.f < 7 from (s.times k).f.val_lt)
  have done {p q} (he : success u p q = true) : ∃ p q, good s p q := by
    have hv := success_cast he
    rw [show u.reduce = s.times k from Six.rep_reduce _] at hv
    exact ⟨_,_,good_scale s _ _ k hv⟩
  change valid u.a u.b u.c u.d u.e u.f = true at ht
  simp only [valid,hk,Bool.not_true,Bool.false_or,Bool.or_eq_true] at ht
  rcases ht with ((ht|ht)|ht)|ht <;> exact done ht

end Hepta.X42
