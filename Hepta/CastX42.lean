module
public import Hepta.Return42

@[expose] public section
namespace Hepta.X42

def Six.reduce (x : Six Nat) : Six E := ⟨x.a,x.b,x.c,x.d,x.e,x.f⟩
def V4.reduce (x : V4 Nat) : V4 K := ⟨x.x,x.y,x.z,x.t⟩
def V3.reduce (x : V3 Nat) : V3 K := ⟨x.a,x.b,x.c⟩
def Line.reduce (x : Line Nat) : Line K := ⟨x.A,x.B,x.C,x.U,x.D,x.E⟩
def Row.reduce (x : Row Nat) : Row K := ⟨x.p.reduce,x.q.reduce⟩

theorem rootN_cast (n) : (rootN n : K) = rt (n : E) := by
  rw [rootN,ZMod.natCast_mod,Nat.cast_pow,Nat.cast_ofNat,rt,ZMod.val_natCast]

theorem lineN_cast (w h j m n) : (lineN w h j m n).reduce = line w.reduce h j m n := by
  simp only [lineN,Line.reduce,line,proj,Six.reduce,Nat.cast_add,Nat.cast_mul,
    Nat.cast_pow,Nat.cast_ofNat,rootN_cast,show (6:E) = -1 by decide,show (4:E) = -3 by decide,
    one_mul,neg_mul,sub_eq_add_neg]

theorem rowN_cast (w h j m n) : (rowN w h j m n).reduce = row w.reduce h j m n := by
  simp only [rowN,Row.reduce,lineN_cast,row]

theorem scaleN_cast (r) : (scaleN r : K) = scale r.reduce := by
  simp only [scaleN,scale,Row.reduce,Line.reduce,Nat.cast_mul]

theorem stepN_cast (r v) : (stepN r v).reduce = step r.reduce v.reduce := by
  simp only [stepN,V4.reduce,step,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,scaleN_cast,
    Row.reduce,Line.reduce,show (1008:K) = -1 by decide,neg_one_mul,sub_eq_add_neg]

theorem diffN_cast (r v s) : (diffN r v s).reduce = diff r.reduce v.reduce s := by
  simp only [diffN,V4.reduce,V3.reduce,diff,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,
    show (1008:K) = -1 by decide,one_mul,neg_mul,sub_eq_add_neg]

theorem colN_cast (a b c v) : (colN a b c v).reduce = col a.reduce b.reduce c.reduce v.reduce := by
  simp only [colN,diffN_cast,stepN_cast,Nat.cast_mul,scaleN_cast,col]

theorem detN_cast (u v w) : (detN u v w : K) = det u.reduce v.reduce w.reduce := by
  simp only [detN,det,V3.reduce,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,
    show (1008:K) = -1 by decide,one_mul,neg_mul,sub_eq_add_neg]

theorem raw_cast (s p q h) : (raw s p q h : K) =
    minor (row s.reduce h 0 p q) (row s.reduce h 1 p q) (row s.reduce h 2 p q) := by
  simp only [raw,detN_cast,colN_cast,rowN_cast,minor,V4.reduce,Nat.cast_zero,
    Nat.cast_one,Nat.cast_ofNat]

theorem take_all {p : Nat → Bool} (hp : all p = true) {i} (hi : i < 7) : p i = true := by
  simp only [all,Bool.and_eq_true] at hp
  obtain ⟨⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,f⟩,g⟩ := hp
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 by omega) with
    rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption

theorem success_cast {s : Six Nat} {p q} (hs : success s p q = true) :
    good s.reduce p q := by
  intro h he
  have hv := take_all hs h.val_lt
  have hh : (raw s p q h.val : K) = 0 := by rw [raw_cast,ZMod.natCast_zmod_val,he]
  rw [ZMod.natCast_eq_zero_iff,Nat.dvd_iff_mod_eq_zero] at hh
  simp [hh] at hv

def Six.times (s : Six E) (k : E) : Six E :=
  ⟨k*s.a,k*s.b,k*s.c,k*s.d,k*s.e,k*s.f⟩

def Six.rep (s : Six E) : Six Nat :=
  ⟨s.a.val,s.b.val,s.c.val,s.d.val,s.e.val,s.f.val⟩

def Six.Live (s : Six E) := ¬(s.a=0 ∧ s.b=0 ∧ s.c=0 ∧ s.d=0 ∧ s.e=0 ∧ s.f=0)

theorem Six.project {s : Six E} (hs : s.Live) :
    ∃ k, let u := (s.times k).rep; projective u.a u.b u.c u.d u.e u.f = true := by
  have ho : (1:E).val = 1 := by decide
  by_cases ha : s.a = 0
  · by_cases hb : s.b = 0
    · by_cases hc : s.c = 0
      · by_cases hd : s.d = 0
        · by_cases he : s.e = 0
          · have hf : s.f ≠ 0 := fun h => hs ⟨ha,hb,hc,hd,he,h⟩
            exact ⟨s.f⁻¹, by simp [times,rep,projective,ho,ha,hb,hc,hd,he,hf]⟩
          exact ⟨s.e⁻¹, by simp [times,rep,projective,ho,ha,hb,hc,hd,he]⟩
        exact ⟨s.d⁻¹, by simp [times,rep,projective,ho,ha,hb,hc,hd]⟩
      exact ⟨s.c⁻¹, by simp [times,rep,projective,ho,ha,hb,hc]⟩
    exact ⟨s.b⁻¹, by simp [times,rep,projective,ho,ha,hb]⟩
  exact ⟨s.a⁻¹, by simp [times,rep,projective,ho,ha]⟩

theorem Six.rep_reduce (s : Six E) : s.rep.reduce = s := by simp [rep,reduce]

theorem line_scale (s : Six E) (h j p q k) :
    line (s.times k) h j p q = line s h j (p*k) (q*k) := by
  simp only [line,Six.times,proj]
  congr 1 <;> ring_nf

theorem good_scale (s : Six E) (p q k) (h : good (s.times k) p q) : good s (p*k) (q*k) := by
  simpa only [good,row,line_scale] using h

end Hepta.X42
