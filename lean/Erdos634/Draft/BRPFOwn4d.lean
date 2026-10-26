import Mathlib
import Erdos634.Draft.BRPFOwn4c
import Erdos634.Draft.BRPFW4S7Wit
import Erdos634.Draft.BRPFCInst

/-!
# BRPFOwn4d: printed Lemma 34 on the BASE `AC` of the isosceles-beta triangle, from the W4 lemma  (NOTE/UNAUDITED)
Credit: Michael Beeson and Rosu (arXiv 2607.23453 v3, Lemma 34 and the proof of Theorem 37), Laczkovich, Bonfioli, Zhang, Paliy, Herdt.
* `side_orient`: a side of a triangle between two vertices is traversed in the direction with the triangle to the left.
* `lemma34_base_printed`: the statement of `BRPFCInst.lemma34_base` (the base has an edge decomposition with at least `k` `c` edges), proved from `printedL34` (counts form `printedL34_counts`): the end hypotheses are vacuous at the two beta corners (`iso_vertex_facts`).
-/

open scoped Classical
open Erdos634.Geometry

namespace Erdos634.Draft.BRPFW4

variable {N : ℕ}

theorem side_orient (T : Erdos634.Geometry.Tri) (a b c : Fin 3) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ u v : Fin 3, ((u = a ∧ v = b) ∨ (u = b ∧ v = a)) ∧ ∃ e : Plane, ‖e‖ = 1 ∧
      T.pts v = T.pts u + (dist (T.pts u) (T.pts v)) • e ∧ ∀ y ∈ T.carrier, 0 ≤ cross e (y - T.pts u) := by
  have hs := Erdos634.Draft.BRPFCInst.tile_cross_ne T hab hac hbc
  have hL : 0 < dist (T.pts a) (T.pts b) := dist_pos.2 (fun h => hab (T.indep.injective h))
  set L := dist (T.pts a) (T.pts b) with hLdef
  have hcr : ∀ (p q : Plane) (r : ℝ), cross (r • p) q = r * cross p q := by
    intro p q r; simp [cross]; ring
  have hcr2 : ∀ (p : Plane), cross p p = 0 := by intro p; simp [cross]; ring
  rcases lt_or_gt_of_ne hs with hneg | hpos
  · -- orientation b -> a
    refine ⟨b, a, Or.inr ⟨rfl, rfl⟩, (1 / L) • (T.pts a - T.pts b), ?_, ?_, ?_⟩
    · rw [norm_smul, ← dist_eq_norm, ← hLdef, Real.norm_of_nonneg (by positivity)]; field_simp
    · rw [dist_comm, ← hLdef, smul_smul]
      rw [show L * (1 / L) = 1 by field_simp, one_smul]; abel
    · apply Erdos634.Draft.BRPFW4S7.side_halfplane
      intro i
      have hcase : i = a ∨ i = b ∨ i = c := Erdos634.MarchInduction.fin3_cover a b c hab hac hbc i
      rcases hcase with rfl | rfl | rfl
      · rw [hcr]; simp [hcr2]
      · simp [cross]
      · rw [hcr]
        have : cross (T.pts a - T.pts b) (T.pts i - T.pts b) = - cross (T.pts b - T.pts a) (T.pts i - T.pts a) := by
          simp [cross]; ring
        rw [this]
        have : 0 < 1 / L := by positivity
        nlinarith
  · refine ⟨a, b, Or.inl ⟨rfl, rfl⟩, (1 / L) • (T.pts b - T.pts a), ?_, ?_, ?_⟩
    · rw [norm_smul, ← dist_eq_norm, dist_comm, ← hLdef, Real.norm_of_nonneg (by positivity)]; field_simp
    · rw [← hLdef, smul_smul, show L * (1 / L) = 1 by field_simp, one_smul]; abel
    · apply Erdos634.Draft.BRPFW4S7.side_halfplane
      intro i
      have hcase : i = a ∨ i = b ∨ i = c := Erdos634.MarchInduction.fin3_cover a b c hab hac hbc i
      rcases hcase with rfl | rfl | rfl
      · simp [cross]
      · rw [hcr, hcr2]; simp
      · rw [hcr]
        have : 0 < 1 / L := by positivity
        nlinarith


/-- **Printed Lemma 34 on the base `AC`** (the statement of `BRPFCInst.lemma34_base`), from `printedL34_counts` -/
theorem lemma34_base_printed (k m : ℕ) (hm : 1 ≤ m) (hmk : m < k) (hco : Nat.Coprime m k) (D₀ : CongruentDissection N)
    (hT : Erdos634.Draft.FDBBaseBetaE1.HasSides D₀.target ((k : ℝ) ^ 3) ((k : ℝ) ^ 3) ((m : ℝ) * (3 * (k : ℝ) ^ 2 - (m : ℝ) ^ 2)))
    (hMod : Erdos634.Draft.FDBBaseBetaE1.HasSides D₀.model ((m : ℝ) * k) ((k : ℝ) ^ 2 - (m : ℝ) ^ 2) ((k : ℝ) ^ 2)) :
    ∃ x y z : ℕ, (x : ℤ) * ((k : ℤ) * m) + y * ((k : ℤ) ^ 2 - (m : ℤ) ^ 2) + z * (k : ℤ) ^ 2 =
        (m : ℤ) * (((k : ℤ) ^ 2 - (m : ℤ) ^ 2) + 2 * (k : ℤ) ^ 2) ∧ k ≤ z := by
  obtain ⟨hng, τ, B0, B1, B2, hnoA0, hnoA1, d1, d2, d3⟩ := iso_vertex_facts D₀ m k hm hmk hMod hT
  have n01 : τ 0 ≠ τ 1 := τ.injective.ne (by decide)
  have n02 : τ 0 ≠ τ 2 := τ.injective.ne (by decide)
  have n12 : τ 1 ≠ τ 2 := τ.injective.ne (by decide)
  obtain ⟨u, v, huv, e, he, hv, hnorth⟩ := side_orient D₀.target (τ 0) (τ 1) (τ 2) n01 n02 n12
  have hY : 0 < (m : ℝ) * (3 * (k : ℝ) ^ 2 - (m : ℝ) ^ 2) := by
    have hk : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    have hmk' : (m : ℝ) < k := by exact_mod_cast hmk
    have : 0 < 3 * (k : ℝ) ^ 2 - (m : ℝ) ^ 2 := by nlinarith
    positivity
  have hL : dist (D₀.target.pts u) (D₀.target.pts v) = (m : ℝ) * (3 * (k : ℝ) ^ 2 - (m : ℝ) ^ 2) := by
    rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact d3
    · rw [dist_comm]; exact d3
  have hnoA : ∀ i, (D₀.tile i).localAngle (D₀.target.pts u) ≠ alphaT m k ∧ (D₀.tile i).localAngle (D₀.target.pts v) ≠ alphaT m k := by
    intro i
    rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hnoA0 i, hnoA1 i⟩
    · exact ⟨hnoA1 i, hnoA0 i⟩
  have hv' : D₀.target.pts u + ((m : ℝ) * (3 * (k : ℝ) ^ 2 - (m : ℝ) ^ 2)) • e = D₀.target.pts v := by rw [← hL]; exact hv.symm
  obtain ⟨x, y, z, hs, hz⟩ := printedL34_counts D₀ k m (D₀.target.pts u) e ((m : ℝ) * (3 * (k : ℝ) ^ 2 - (m : ℝ) ^ 2))
    hm hmk hco hMod (alphaT_irr m k hm hmk) hng he ⟨u, rfl⟩ (by rw [hv']; exact ⟨v, rfl⟩) hY hnorth
    (by
      intro i₀ E W hV hd hE hα
      exact absurd hα (hnoA i₀).1)
    (by
      intro i₀ E W hV hd hE hα
      rw [hv'] at hα
      exact absurd hα (hnoA i₀).2)
  refine ⟨x, y, z, ?_, hz⟩
  have : (((x : ℤ) * ((k : ℤ) * m) + y * ((k : ℤ) ^ 2 - (m : ℤ) ^ 2) + z * (k : ℤ) ^ 2 : ℤ) : ℝ) =
      (((m : ℤ) * (((k : ℤ) ^ 2 - (m : ℤ) ^ 2) + 2 * (k : ℤ) ^ 2) : ℤ) : ℝ) := by
    push_cast
    linarith [hs]
  exact_mod_cast this

end Erdos634.Draft.BRPFW4
#print axioms Erdos634.Draft.BRPFW4.lemma34_base_printed
