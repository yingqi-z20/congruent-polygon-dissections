module

public import Poly.SectorFitsSource

@[expose] public section

/-!
# Real probes imply the finite exact-cover constraints

Assignments are shared across all sector pairs in each window. Repeated
occurrences in one equation are retained with their multiplicity.
-/

noncomputable section
namespace Poly.Lift.Restrict
open scoped Classical

namespace Window

private theorem row_count (U : State) (x : Var → Bool) (F : Actor → Option Var)
    (f : Actor → ℕ) (h : ∀ a ∈ U, f a = readOption x (F a)) :
    (U.map f).sum = ((U.filterMap F).filter x).length := by
  induction U with
  | nil => rfl
  | cons a U ih =>
    rw [List.map_cons,List.sum_cons,h a List.mem_cons_self,
      ih (fun b hb => h b (List.mem_cons_of_mem _ hb)),List.filterMap_cons]
    cases F a with
    | none => simp [readOption]
    | some v =>
      cases hv : x v <;> simp [readOption,hv,Nat.add_comm]

variable {S : Table} {d : ℕ} {G : Reading} {K : Kind} {u : ℝ} {c : Bool} {p : ℕ × ℕ}

theorem edge_count (hr : Readings S d c G) (hs : Scale K S.w u)
    (hp : p ∈ probes K.w c) (side f q : Bool) {U : State} (hU : U ∈ states K)
    (hn : (U.map (inflate K S.w u)).Nodup) :
    (∑ a ∈ decode K S.w u U, term G S.w f (atProbe K S.w u c p f) q (twist side a)) =
      ((U.filterMap (source K.w c p side f q)).filter (assign G K S.w u c)).length := by
  rw [decode,List.sum_toFinset _ hn,List.map_map]
  exact row_count U _ _ _ (fun _ ha => source_eq hr hs hp side f q hU ha)

theorem both (hr : Readings S d c G) (hp : ∀ i, S.ray (i+2*d) = S.ray i)
    (j : ℕ) (side f : Bool) (p : Point) (ht : target c f p) :
    (∑ a ∈ S.state d j, term G S.w f p false (twist side a)) +
    (∑ a ∈ S.state d (j+1), term G S.w f p true (twist side a)) = 1 := by
  cases side
  · simpa [edge,twist] using hr.exact j f p ht
  · have he := hr.exact (j+d) f p ht
    rw [edge,show j+d+1 = j+1+d by omega,sum_switch hp,sum_switch hp] at he
    simpa [twist,switch] using he

end Window

theorem fits {d : ℕ} {D : Field} {S : Table} {K : Kind} {u : ℝ}
    (hs : Scale K S.w u) (hh : 2*S.w ≤ 1)
    (hp : ∀ i, S.ray (i+2*d) = S.ray i)
    (hc : ∀ c : Bool, ∃ G, Readings S d c G)
    (hD : ∀ j, D j ∈ states K)
    (he : ∀ j, S.state d j = decode K S.w u (D j))
    (hn : ∀ j, ((D j).map (inflate K S.w u)).Nodup) :
    Fits K D := by
  intro c
  obtain ⟨G,hr⟩ := hc c
  refine ⟨Window.assign G K S.w u c,fun j p hprobe side f => ?_⟩
  have h := Window.both hr hp j side f _ (Window.in_target hs hh hprobe f)
  rw [he,he,Window.edge_count hr hs hprobe side f false (hD j) (hn j),
    Window.edge_count hr hs hprobe side f true (hD (j+1)) (hn (j+1))] at h
  rwa [inputs,List.filter_append,List.length_append]

end Poly.Lift.Restrict
