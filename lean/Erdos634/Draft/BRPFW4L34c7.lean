import Mathlib
import Erdos634.Draft.BRPFW4L34c6

/-!
Credit: Michael Beeson and Rosu (arXiv 2607.23453 v3, Lemma 34), Laczkovich, Bonfioli, Zhang, Paliy, Herdt.
# BRPF W4, Lemma 34 helper pieces c7: `PrintedL34` from Cases 1 and 3  (NOTE/UNAUDITED)
`printedL34_of_cases : L34Case1 -> L34Case3 -> PrintedL34`.  Proof: normalise the side (`frame34`), take the typed chain of the side (`exists_chainG`) and the block of `c` edges stopped at both ends (`chain_pig`);
if it has `h >= k` letters it is the run asked for (pulled back by `block_run`); otherwise its first tile has `alpha` at the west end (Case 1), or its last tile has `alpha` at the east end (Case 2 = mirror of Case 1, `case2_of_case1`), or both
end tiles have `beta` (Case 3).  The two end hypotheses supply the tile on the ray at a vertex start (inside Cases 1-3).
-/

open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Erdos634.Draft.BRPFW4

open Erdos634.Geometry Erdos634.CertCoord Erdos634.Draft.SideRun Set Erdos634.Draft.SideRunG Erdos634.MarchInduction
  Erdos634.MarchSlots Erdos634.BaseBetaTargetCoord Erdos634.Draft.W2E1 Erdos634.Draft.APrimeSeat1

theorem printedL34_of_cases (H1 : L34Case1) (H3 : L34Case3) : PrintedL34 := by
  have H2 := case2_of_case1 H1
  intro N D₀ k m P0 e L hm1 hmk hco hMod hirr hnoγ he hP0 hP1 hL hnorth hEW hEE
  have hyp : L34Hyp D₀ k m P0 e L := ⟨hMod, hirr, hnoγ, he, hP0, hP1, hL, hnorth⟩
  have hEndW : L34EndW D₀ k m P0 e := hEW
  have hEndE : L34EndE D₀ k m P0 e L := hEE
  obtain ⟨D, g, ax, ay, S, hD, hgl, hgc, hv1, hv2⟩ := frame34 m k hm1 hmk hco D₀ hMod he hL hP0 hP1 hnorth
  have hγeq : gammaT m k = 2 * modelAlpha (m : ℝ) (k : ℝ) + modelBeta (m : ℝ) (k : ℝ) := by
    have := S.hA.hrel; unfold gammaT alphaT betaT; linarith
  have hαeq : alphaT m k = modelAlpha (m : ℝ) (k : ℝ) := rfl
  have hβeq : betaT m k = modelBeta (m : ℝ) (k : ℝ) := rfl
  have hng : ∀ t (i : Fin 3), (D.tile t).pts i ∈ Set.range D.target.pts →
      (D.tile t).localAngle ((D.tile t).pts i) ≠ 2 * modelAlpha (m : ℝ) (k : ℝ) + modelBeta (m : ℝ) (k : ℝ) := by
    intro t i hmem
    have hmem' : (D₀.tile t).pts i ∈ Set.range D₀.target.pts := hv2 _ (by rw [← hD t i]; exact hmem)
    rw [localAngle_transport g hD t i, ← hγeq]; exact hnoγ t i hmem'
  obtain ⟨mm, X, tile, τ, Ch⟩ := S.exists_chainG
  have hfirst : (tyOE (τ 0)).l ≠ Ang.ga := by
    intro hga
    obtain ⟨k0, m0, j0, -, -, -, hk0, -, -, -⟩ := Ch.htile 0 Ch.hm0
    have hmem : (D.tile (tile 0)).pts k0 ∈ Set.range D.target.pts := by
      rw [hk0, Ch.hX0, S.tgt]; exact ⟨0, Tg_pts0 S.hL S.hay⟩
    have h1 := hng _ k0 hmem
    rw [hk0, Ch.hX0] at h1
    apply h1
    have := (baseTile_angles S (Ch.htile 0 Ch.hm0)).1
    rw [Ch.hX0, hga] at this; exact this
  have hlast : (tyOE (τ (mm - 1))).r ≠ Ang.ga := by
    intro hga
    obtain ⟨k0, m0, j0, -, -, -, hk0, hm0, -, -⟩ := Ch.htile (mm - 1) (by have := Ch.hm0; omega)
    have hprev := Ch.prev Ch.hm0 le_rfl
    have hmem : (D.tile (tile (mm - 1))).pts m0 ∈ Set.range D.target.pts := by
      rw [hm0, hprev, Ch.hXm, S.tgt]; exact ⟨1, Tg_pts1 S.hL S.hay⟩
    have h1 := hng _ m0 hmem
    rw [hm0, hprev, Ch.hXm] at h1
    apply h1
    have := (baseTile_angles S (Ch.htile (mm - 1) (by have := Ch.hm0; omega))).2
    rw [hprev, Ch.hXm, hga] at this; exact this
  obtain ⟨a, h, hh, hle, hC, hstart, hend⟩ := chain_pig S Ch hfirst hlast
  have hXle : X (a + h) ≤ L := by
    rcases Nat.lt_or_ge (a + h) mm with h1 | h1
    · exact (Ch.lt_L S h1).le
    · have : a + h = mm := by omega
      rw [this, Ch.hXm]
  have hXa : 0 ≤ X a := Ch.nonneg S (by omega)
  have hXh := block_X Ch hle hC h le_rfl
  have hun : X a + (h : ℝ) * (k : ℝ) ^ 2 ≤ L := by rw [← hXh]; exact hXle
  by_cases hk : k ≤ h
  · exact ⟨X a, h, hXa, hun, hk, (CRun_iff).2 ⟨_, block_run S hD hgl hgc Ch hle hC⟩⟩
  · exfalso
    have hhk : h < k := by omega
    have hrun := block_run S hD hgl hgc Ch hle hC
    have hstS := block_stopStart S hD hgl hgc Ch hle hC hP0 rfl hstart
    have hstE := block_stopEnd S hD hgl hgc Ch hle hC hP1 rfl hend
    rw [← hγeq] at hstS hstE
    have hang1 := block_ang1 S hD hgl hgc Ch hle hC hh
    have hang2 := block_ang2 S hD hgl hgc Ch hle hC hh
    have hCa := hC 0 hh
    have hCz := hC (h - 1) (by omega)
    simp only [add_zero] at hCa
    rcases hCa with ha | ha
    · -- Case 1
      rw [ha] at hang1
      exact H1 N D₀ k m P0 e L hm1 hmk hco hyp hEndW (X a) h (fun i => tile (a + i)) hh hhk hXa hun hrun hstS hstE
        (hang1.trans (by rfl))
    · rcases hCz with hz | hz
      · -- Case 3: first tile beta at the west end, last tile beta at the east end
        rw [ha] at hang1
        rw [hz] at hang2
        exact H3 N D₀ k m P0 e L hm1 hmk hco hyp hEndW hEndE (X a) h (fun i => tile (a + i)) hh hhk hXa hun hrun hstS hstE
          (hang1.trans (by rfl)) (hang2.trans (by rfl))
      · -- Case 2: last tile alpha at the east end
        rw [hz] at hang2
        exact H2 N D₀ k m P0 e L hm1 hmk hco hyp hEndE (X a) h (fun i => tile (a + i)) hh hhk hXa hun hrun hstS hstE
          (hang2.trans (by rfl))

end Erdos634.Draft.BRPFW4

#print axioms Erdos634.Draft.BRPFW4.printedL34_of_cases
