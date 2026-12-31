module

public import Poly.OctRankProfileBasis
public import Poly.OctRankProfileLow

@[expose] public section

/-! All nonzero-letter words through degree four are handled in increasing
degree and lexicographic order. The empty word and the 32 pivots are fitted
by triangular interpolation. Nine coefficients are fixed by normalization.
Each of the remaining 79 lines applies a single quasi-shuffle identity. -/

namespace Poly.HexStrip.Rows.Oct
namespace ProfileProof

private def tree (P : Word → Prop) : ℕ → Word → Prop
  | 0, p => P p
  | n + 1, p => P p ∧ tree P n (p ++ [1]) ∧ tree P n (p ++ [2]) ∧ tree P n (p ++ [3])

private theorem tree_apply {P : Word → Prop} {n : ℕ} {p : Word} (ht : tree P n p)
    (u : Word) (hu : ∀ c ∈ u, c ≠ 0) (hl : u.length ≤ n) : P (p ++ u) := by
  induction n generalizing p u with
  | zero =>
    have he : u = [] := by simpa using hl
    simpa [he, tree] using ht
  | succ n ih =>
    rw [tree] at ht
    cases u with
    | nil => simpa using ht.1
    | cons d u =>
      rw [List.forall_mem_cons] at hu
      have hd : ∀ x : Dir, x ≠ 0 → x = 1 ∨ x = 2 ∨ x = 3 := by decide
      have ht' : tree P n (p ++ [d]) := by
        rcases hd d hu.1 with rfl | rfl | rfl
        · exact ht.2.1
        · exact ht.2.2.1
        · exact ht.2.2.2
      simpa using ih ht' u hu.2 (by simpa using hl)

set_option maxHeartbeats 4000000 in
theorem complete {w : Word} {a b : Bool} {θ : ℕ → F}
    (hθ : θ 0 = 1) (hp : ∀ i < 33, Fits w a b θ (pivot i)) (hl : Low w a b θ) :
    ∀ u : Word, (∀ c ∈ u, c ≠ 0) → u.length ≤ 4 → Fits w a b θ u := by
  obtain ⟨h1, h2, h3, h11, h12, h13, h22, h23, h33⟩ := hl
  have h0 : Fits w a b θ [] := hp 0 (by decide)
  have h21 := step [2,1] hθ h1 h2 (by decide +kernel) rfl
    ⟨h12, trivial⟩
  have h31 := step [3,1] hθ h1 h3 (by decide +kernel) rfl
    ⟨h13, trivial⟩
  have h32 := step [3,2] hθ h2 h3 (by decide +kernel) rfl
    ⟨h23, trivial⟩
  have h111 := step [1,1,1] hθ h1 h11 (by decide +kernel) rfl
    ⟨h11, h11, trivial⟩
  have h112 : Fits w a b θ [1,1,2] := hp 1 (by decide)
  have h113 : Fits w a b θ [1,1,3] := hp 2 (by decide)
  have h121 := step [1,2,1] hθ h1 h12 (by decide +kernel) rfl
    ⟨h112, h112, h12, trivial⟩
  have h122 : Fits w a b θ [1,2,2] := hp 3 (by decide)
  have h123 : Fits w a b θ [1,2,3] := hp 4 (by decide)
  have h131 := step [1,3,1] hθ h1 h13 (by decide +kernel) rfl
    ⟨h113, h113, h13, trivial⟩
  have h132 : Fits w a b θ [1,3,2] := hp 5 (by decide)
  have h133 : Fits w a b θ [1,3,3] := hp 6 (by decide)
  have h211 := step [2,1,1] hθ h2 h11 (by decide +kernel) rfl
    ⟨h121, h112, trivial⟩
  have h212 := step [2,1,2] hθ h2 h12 (by decide +kernel) rfl
    ⟨h122, h122, h12, trivial⟩
  have h213 := step [2,1,3] hθ h2 h13 (by decide +kernel) rfl
    ⟨h123, h132, trivial⟩
  have h221 := step [2,2,1] hθ h1 h22 (by decide +kernel) rfl
    ⟨h122, h212, trivial⟩
  have h222 := step [2,2,2] hθ h2 h22 (by decide +kernel) rfl
    ⟨h22, h22, trivial⟩
  have h223 : Fits w a b θ [2,2,3] := hp 7 (by decide)
  have h231 := step [2,3,1] hθ h1 h23 (by decide +kernel) rfl
    ⟨h123, h213, trivial⟩
  have h232 := step [2,3,2] hθ h2 h23 (by decide +kernel) rfl
    ⟨h223, h223, h23, trivial⟩
  have h233 : Fits w a b θ [2,3,3] := hp 8 (by decide)
  have h311 := step [3,1,1] hθ h3 h11 (by decide +kernel) rfl
    ⟨h131, h113, trivial⟩
  have h312 := step [3,1,2] hθ h3 h12 (by decide +kernel) rfl
    ⟨h132, h123, trivial⟩
  have h313 := step [3,1,3] hθ h3 h13 (by decide +kernel) rfl
    ⟨h133, h133, h13, trivial⟩
  have h321 := step [3,2,1] hθ h1 h32 (by decide +kernel) rfl
    ⟨h132, h312, trivial⟩
  have h322 := step [3,2,2] hθ h3 h22 (by decide +kernel) rfl
    ⟨h232, h223, trivial⟩
  have h323 := step [3,2,3] hθ h3 h23 (by decide +kernel) rfl
    ⟨h233, h233, h23, trivial⟩
  have h331 := step [3,3,1] hθ h1 h33 (by decide +kernel) rfl
    ⟨h133, h313, trivial⟩
  have h332 := step [3,3,2] hθ h2 h33 (by decide +kernel) rfl
    ⟨h233, h323, trivial⟩
  have h333 := step [3,3,3] hθ h3 h33 (by decide +kernel) rfl
    ⟨h33, h33, trivial⟩
  have h1111 : Fits w a b θ [1,1,1,1] := hp 9 (by decide)
  have h1112 : Fits w a b θ [1,1,1,2] := hp 10 (by decide)
  have h1113 : Fits w a b θ [1,1,1,3] := hp 11 (by decide)
  have h1121 := step [1,1,2,1] hθ h1 h112 (by decide +kernel) rfl
    ⟨h1112, h1112, h1112, h112, h112, trivial⟩
  have h1122 : Fits w a b θ [1,1,2,2] := hp 12 (by decide)
  have h1123 : Fits w a b θ [1,1,2,3] := hp 13 (by decide)
  have h1131 := step [1,1,3,1] hθ h1 h113 (by decide +kernel) rfl
    ⟨h1113, h1113, h1113, h113, h113, trivial⟩
  have h1132 : Fits w a b θ [1,1,3,2] := hp 14 (by decide)
  have h1133 : Fits w a b θ [1,1,3,3] := hp 15 (by decide)
  have h1211 := step [1,2,1,1] hθ h11 h12 (by decide +kernel) rfl
    ⟨h1112, h1112, h1121, h112, h1112, h1121, h112, h121, trivial⟩
  have h1212 : Fits w a b θ [1,2,1,2] := hp 16 (by decide)
  have h1213 : Fits w a b θ [1,2,1,3] := hp 17 (by decide)
  have h1221 := step [1,2,2,1] hθ h1 h122 (by decide +kernel) rfl
    ⟨h1122, h1122, h1212, h122, trivial⟩
  have h1222 : Fits w a b θ [1,2,2,2] := hp 18 (by decide)
  have h1223 : Fits w a b θ [1,2,2,3] := hp 19 (by decide)
  have h1231 := step [1,2,3,1] hθ h1 h123 (by decide +kernel) rfl
    ⟨h1123, h1123, h1213, h123, trivial⟩
  have h1232 : Fits w a b θ [1,2,3,2] := hp 20 (by decide)
  have h1233 : Fits w a b θ [1,2,3,3] := hp 21 (by decide)
  have h1311 := step [1,3,1,1] hθ h11 h13 (by decide +kernel) rfl
    ⟨h1113, h1113, h1131, h113, h1113, h1131, h113, h131, trivial⟩
  have h1312 := step [1,3,1,2] hθ h12 h13 (by decide +kernel) rfl
    ⟨h1213, h1123, h1132, h1123, h1132, h123, h132, trivial⟩
  have h1313 : Fits w a b θ [1,3,1,3] := hp 22 (by decide)
  have h1321 := step [1,3,2,1] hθ h1 h132 (by decide +kernel) rfl
    ⟨h1132, h1132, h1312, h132, trivial⟩
  have h1322 : Fits w a b θ [1,3,2,2] := hp 23 (by decide)
  have h1323 : Fits w a b θ [1,3,2,3] := hp 24 (by decide)
  have h1331 := step [1,3,3,1] hθ h1 h133 (by decide +kernel) rfl
    ⟨h1133, h1133, h1313, h133, trivial⟩
  have h1332 : Fits w a b θ [1,3,3,2] := hp 25 (by decide)
  have h1333 : Fits w a b θ [1,3,3,3] := hp 26 (by decide)
  have h2111 := step [2,1,1,1] hθ h1 h211 (by decide +kernel) rfl
    ⟨h1211, h211, h211, trivial⟩
  have h2112 := step [2,1,1,2] hθ h2 h112 (by decide +kernel) rfl
    ⟨h1212, h1122, h1122, h112, trivial⟩
  have h2113 := step [2,1,1,3] hθ h2 h113 (by decide +kernel) rfl
    ⟨h1213, h1123, h1132, trivial⟩
  have h2121 := step [2,1,2,1] hθ h1 h212 (by decide +kernel) rfl
    ⟨h1212, h2112, h2112, h212, trivial⟩
  have h2122 := step [2,1,2,2] hθ h2 h122 (by decide +kernel) rfl
    ⟨h1222, h1222, h1222, h122, h122, trivial⟩
  have h2123 := step [2,1,2,3] hθ h2 h123 (by decide +kernel) rfl
    ⟨h1223, h1223, h1232, h123, trivial⟩
  have h2131 := step [2,1,3,1] hθ h1 h213 (by decide +kernel) rfl
    ⟨h1213, h2113, h2113, h213, trivial⟩
  have h2132 := step [2,1,3,2] hθ h2 h132 (by decide +kernel) rfl
    ⟨h1232, h1322, h1322, h132, trivial⟩
  have h2133 := step [2,1,3,3] hθ h2 h133 (by decide +kernel) rfl
    ⟨h1233, h1323, h1332, trivial⟩
  have h2211 := step [2,2,1,1] hθ h11 h22 (by decide +kernel) rfl
    ⟨h1122, h1212, h1221, h2112, h2121, trivial⟩
  have h2212 := step [2,2,1,2] hθ h12 h22 (by decide +kernel) rfl
    ⟨h1222, h1222, h1222, h122, h122, h2122, h2122, h212, trivial⟩
  have h2213 := step [2,2,1,3] hθ h13 h22 (by decide +kernel) rfl
    ⟨h1322, h1232, h1223, h2132, h2123, trivial⟩
  have h2221 := step [2,2,2,1] hθ h2 h221 (by decide +kernel) rfl
    ⟨h2212, h221, h221, trivial⟩
  have h2222 : Fits w a b θ [2,2,2,2] := hp 27 (by decide)
  have h2223 : Fits w a b θ [2,2,2,3] := hp 28 (by decide)
  have h2231 := step [2,2,3,1] hθ h1 h223 (by decide +kernel) rfl
    ⟨h1223, h2123, h2213, trivial⟩
  have h2232 := step [2,2,3,2] hθ h2 h223 (by decide +kernel) rfl
    ⟨h2223, h2223, h2223, h223, h223, trivial⟩
  have h2233 : Fits w a b θ [2,2,3,3] := hp 29 (by decide)
  have h2311 := step [2,3,1,1] hθ h11 h23 (by decide +kernel) rfl
    ⟨h1123, h1213, h1231, h2113, h2131, trivial⟩
  have h2312 := step [2,3,1,2] hθ h12 h23 (by decide +kernel) rfl
    ⟨h1223, h1223, h1232, h123, h2123, h2132, trivial⟩
  have h2313 := step [2,3,1,3] hθ h13 h23 (by decide +kernel) rfl
    ⟨h1323, h1233, h1233, h123, h2133, h2133, h213, trivial⟩
  have h2321 := step [2,3,2,1] hθ h2 h231 (by decide +kernel) rfl
    ⟨h2231, h2231, h2312, h231, trivial⟩
  have h2322 := step [2,3,2,2] hθ h22 h23 (by decide +kernel) rfl
    ⟨h2223, h2223, h2232, h223, h2223, h2232, h223, h232, trivial⟩
  have h2323 : Fits w a b θ [2,3,2,3] := hp 30 (by decide)
  have h2331 := step [2,3,3,1] hθ h1 h233 (by decide +kernel) rfl
    ⟨h1233, h2133, h2313, trivial⟩
  have h2332 := step [2,3,3,2] hθ h2 h233 (by decide +kernel) rfl
    ⟨h2233, h2233, h2323, h233, trivial⟩
  have h2333 : Fits w a b θ [2,3,3,3] := hp 31 (by decide)
  have h3111 := step [3,1,1,1] hθ h1 h311 (by decide +kernel) rfl
    ⟨h1311, h311, h311, trivial⟩
  have h3112 := step [3,1,1,2] hθ h3 h112 (by decide +kernel) rfl
    ⟨h1312, h1132, h1123, trivial⟩
  have h3113 := step [3,1,1,3] hθ h3 h113 (by decide +kernel) rfl
    ⟨h1313, h1133, h1133, h113, trivial⟩
  have h3121 := step [3,1,2,1] hθ h1 h312 (by decide +kernel) rfl
    ⟨h1312, h3112, h3112, h312, trivial⟩
  have h3122 := step [3,1,2,2] hθ h3 h122 (by decide +kernel) rfl
    ⟨h1322, h1232, h1223, trivial⟩
  have h3123 := step [3,1,2,3] hθ h3 h123 (by decide +kernel) rfl
    ⟨h1323, h1233, h1233, h123, trivial⟩
  have h3131 := step [3,1,3,1] hθ h1 h313 (by decide +kernel) rfl
    ⟨h1313, h3113, h3113, h313, trivial⟩
  have h3132 := step [3,1,3,2] hθ h3 h132 (by decide +kernel) rfl
    ⟨h1332, h1332, h1323, h132, trivial⟩
  have h3133 := step [3,1,3,3] hθ h3 h133 (by decide +kernel) rfl
    ⟨h1333, h1333, h1333, h133, h133, trivial⟩
  have h3211 := step [3,2,1,1] hθ h2 h311 (by decide +kernel) rfl
    ⟨h2311, h3121, h3112, trivial⟩
  have h3212 := step [3,2,1,2] hθ h2 h312 (by decide +kernel) rfl
    ⟨h2312, h3122, h3122, h312, trivial⟩
  have h3213 := step [3,2,1,3] hθ h3 h213 (by decide +kernel) rfl
    ⟨h2313, h2133, h2133, h213, trivial⟩
  have h3221 := step [3,2,2,1] hθ h1 h322 (by decide +kernel) rfl
    ⟨h1322, h3122, h3212, trivial⟩
  have h3222 := step [3,2,2,2] hθ h2 h322 (by decide +kernel) rfl
    ⟨h2322, h322, h322, trivial⟩
  have h3223 := step [3,2,2,3] hθ h3 h223 (by decide +kernel) rfl
    ⟨h2323, h2233, h2233, h223, trivial⟩
  have h3231 := step [3,2,3,1] hθ h3 h231 (by decide +kernel) rfl
    ⟨h2331, h2331, h2313, h231, trivial⟩
  have h3232 := step [3,2,3,2] hθ h2 h323 (by decide +kernel) rfl
    ⟨h2323, h3223, h3223, h323, trivial⟩
  have h3233 := step [3,2,3,3] hθ h3 h233 (by decide +kernel) rfl
    ⟨h2333, h2333, h2333, h233, h233, trivial⟩
  have h3311 := step [3,3,1,1] hθ h11 h33 (by decide +kernel) rfl
    ⟨h1133, h1313, h1331, h3113, h3131, trivial⟩
  have h3312 := step [3,3,1,2] hθ h12 h33 (by decide +kernel) rfl
    ⟨h1233, h1323, h1332, h3123, h3132, trivial⟩
  have h3313 := step [3,3,1,3] hθ h13 h33 (by decide +kernel) rfl
    ⟨h1333, h1333, h1333, h133, h133, h3133, h3133, h313, trivial⟩
  have h3321 := step [3,3,2,1] hθ h1 h332 (by decide +kernel) rfl
    ⟨h1332, h3132, h3312, trivial⟩
  have h3322 := step [3,3,2,2] hθ h22 h33 (by decide +kernel) rfl
    ⟨h2233, h2323, h2332, h3223, h3232, trivial⟩
  have h3323 := step [3,3,2,3] hθ h23 h33 (by decide +kernel) rfl
    ⟨h2333, h2333, h2333, h233, h233, h3233, h3233, h323, trivial⟩
  have h3331 := step [3,3,3,1] hθ h3 h331 (by decide +kernel) rfl
    ⟨h3313, h331, h331, trivial⟩
  have h3332 := step [3,3,3,2] hθ h3 h332 (by decide +kernel) rfl
    ⟨h3323, h332, h332, trivial⟩
  have h3333 : Fits w a b θ [3,3,3,3] := hp 32 (by decide)
  have ht : tree (Fits w a b θ) 4 [] :=
    ⟨h0,
        ⟨h1,
          ⟨h11,
            ⟨h111, h1111, h1112, h1113⟩,
            ⟨h112, h1121, h1122, h1123⟩,
            ⟨h113, h1131, h1132, h1133⟩⟩,
          ⟨h12,
            ⟨h121, h1211, h1212, h1213⟩,
            ⟨h122, h1221, h1222, h1223⟩,
            ⟨h123, h1231, h1232, h1233⟩⟩,
          ⟨h13,
            ⟨h131, h1311, h1312, h1313⟩,
            ⟨h132, h1321, h1322, h1323⟩,
            ⟨h133, h1331, h1332, h1333⟩⟩⟩,
        ⟨h2,
          ⟨h21,
            ⟨h211, h2111, h2112, h2113⟩,
            ⟨h212, h2121, h2122, h2123⟩,
            ⟨h213, h2131, h2132, h2133⟩⟩,
          ⟨h22,
            ⟨h221, h2211, h2212, h2213⟩,
            ⟨h222, h2221, h2222, h2223⟩,
            ⟨h223, h2231, h2232, h2233⟩⟩,
          ⟨h23,
            ⟨h231, h2311, h2312, h2313⟩,
            ⟨h232, h2321, h2322, h2323⟩,
            ⟨h233, h2331, h2332, h2333⟩⟩⟩,
        ⟨h3,
          ⟨h31,
            ⟨h311, h3111, h3112, h3113⟩,
            ⟨h312, h3121, h3122, h3123⟩,
            ⟨h313, h3131, h3132, h3133⟩⟩,
          ⟨h32,
            ⟨h321, h3211, h3212, h3213⟩,
            ⟨h322, h3221, h3222, h3223⟩,
            ⟨h323, h3231, h3232, h3233⟩⟩,
          ⟨h33,
            ⟨h331, h3311, h3312, h3313⟩,
            ⟨h332, h3321, h3322, h3323⟩,
            ⟨h333, h3331, h3332, h3333⟩⟩⟩⟩
  exact fun u hu hm => tree_apply ht u hu hm

end ProfileProof

open ProfileProof in
theorem normal_exists (w : List Dir) (hw : Profile w) :
    ∃ (f r a b : Bool) (θ : ℕ → F), θ 0 = 1 ∧
      (∀ c ∈ twist w f r, c ≠ 0) ∧
      ∀ u : List Dir, (∀ c ∈ u, c ≠ 0) → u.length ≤ 4 →
        sub (twist w f r) u = ev θ (normal a b u) := by
  obtain ⟨f, r, a, b, hletters, hl⟩ := low_exists w hw
  obtain ⟨θ, hθ, hp⟩ := fit_pivots (twist w f r) a b
  exact ⟨f, r, a, b, θ, hθ, hletters, complete hθ hp (hl θ hθ)⟩

end Poly.HexStrip.Rows.Oct
