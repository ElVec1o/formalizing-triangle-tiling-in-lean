-- Draft/LaczFormalDCG19Ear15.lean -- STEP G2a (exit point): along a segment [p,r] that passes through the open triangle (u,v,w) at parameter s0 and ends outside it,
--   the last point of the closed triangle is a point z on a side line, with the orientation w.r.t. that side positive at p (so the segment leaves through that side).
--   Real-variable core `min_root` (three affine functions) and the Plane statement `exit_pt`.
-- NOTE, UNAUDITED.  Credit: Laczkovich (DCG 19 (1998), Thm 4), Beeson-Zhang.
import Erdos634.Draft.LaczFormalDCG19Ear11

open scoped Classical
open Erdos634.Geometry
open Erdos634.Draft.LaczFormal4

namespace Erdos634.Draft.LaczFormal4E

theorem min_root (P R : Fin 3 → ℝ) (s0 : ℝ) (h0 : 0 ≤ s0) (h1 : s0 ≤ 1)
    (hpos : ∀ k, 0 < (1 - s0) * P k + s0 * R k) (hex : ∃ k, R k < 0) :
    ∃ (s : ℝ) (k : Fin 3), s0 < s ∧ s ≤ 1 ∧ (1 - s) * P k + s * R k = 0 ∧ 0 < P k ∧ ∀ j, 0 ≤ (1 - s) * P j + s * R j := by
  have hne : (Finset.univ.filter (fun k : Fin 3 => R k < 0)).Nonempty := by
    obtain ⟨k, hk⟩ := hex; exact ⟨k, by simp [hk]⟩
  obtain ⟨k, hkm, hmin⟩ := Finset.exists_min_image _ (fun k => P k / (P k - R k)) hne
  have hRk : R k < 0 := by simpa using hkm
  -- P k > R k
  have hs1 : s0 < 1 := by
    rcases lt_or_eq_of_le h1 with h | h
    · exact h
    · have := hpos k; rw [h] at this; simp at this; linarith
  have hPk : 0 < P k := by
    have := hpos k; nlinarith
  have hd : 0 < P k - R k := by linarith
  set s := P k / (P k - R k) with hs
  have hsd : s * (P k - R k) = P k := by rw [hs]; field_simp
  refine ⟨s, k, ?_, ?_, ?_, hPk, ?_⟩
  · -- s0 < s : g_k(s0) > 0 and g_k decreasing with root s
    have := hpos k
    by_contra hc; push Not at hc
    nlinarith
  · have : s ≤ 1 := by rw [hs, div_le_one hd]; linarith
    exact this
  · nlinarith
  · intro j
    by_cases hRj : R j < 0
    · have hjm : j ∈ Finset.univ.filter (fun k : Fin 3 => R k < 0) := by simpa using hRj
      have hle := hmin j hjm
      have hPj : 0 < P j := by have := hpos j; nlinarith
      have hdj : 0 < P j - R j := by linarith
      have : s ≤ P j / (P j - R j) := hle
      rw [le_div_iff₀ hdj] at this
      nlinarith
    · push Not at hRj
      have hss : s0 < s := by
        have := hpos k
        by_contra hc; push Not at hc
        nlinarith
      have hq := hpos j
      by_contra hc; push Not at hc
      have h1s0 : 0 < 1 - s0 := by linarith
      nlinarith [mul_nonneg (sub_nonneg.mpr hss.le) hRj, mul_pos h1s0 (neg_pos.mpr hc)]

end Erdos634.Draft.LaczFormal4E

#print axioms Erdos634.Draft.LaczFormal4E.min_root
