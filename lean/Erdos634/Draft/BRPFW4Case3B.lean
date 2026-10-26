import Mathlib
import Erdos634.Draft.BRPFW4Bridge5
import Erdos634.Draft.BRPFW4L34c3

/-!
Credit: Michael Beeson and Rosu (Lemma 34, Case 3), Laczkovich, Bonfioli, Zhang, Paliy, Herdt.
# BRPF W4 S6: Case 3, printed-level contradictions from an outer `beta` tile  (NOTE/UNAUDITED)
`East3 D k m X0 e`: at the point `X0` of the side, a tile `tE` with its `alpha` angle at `X0`, its `c` edge along `e` and its `b` edge to `W1`, and a tile `G` with a vertex at `X0`, an `a` or `c` edge along the ray
`X0 W1` and its third vertex on the west side of that ray.  `West3`: the same with the tile `tW` having its `alpha` angle at its EAST end `X0` (its `c` edge along `-e`) and `G` on the east side of the ray.
`east3_false`: a run of `n' < k` `c` tiles from `X0` stopped at its far end contradicts `East3` (printed Lemma 33).  `west3_false`: the mirror image (reflection in the line through `X0` perpendicular to `e`).
-/

open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Erdos634.Draft.BRPFW4

open Erdos634.Geometry Erdos634.Draft.SideRun Erdos634.DissectionMap Erdos634.TranslateDissection

variable {N : ℕ}

def East3 (D : CongruentDissection N) (k m : ℕ) (X0 e : Plane) : Prop :=
  ∃ (tE : Fin N) (W1 : Plane), HasV D tE X0 (X0 + ((k : ℝ) ^ 2) • e) W1 ∧
    dist W1 X0 = (k : ℝ) ^ 2 - (m : ℝ) ^ 2 ∧ 0 < cross e (W1 - X0) ∧ (D.tile tE).localAngle X0 = alphaT m k ∧
    ∃ (G : Fin N) (X Y : Plane) (d : ℝ), 0 < d ∧ HasV D G X0 X Y ∧
      X = X0 + d • ((1 / ((k : ℝ) ^ 2 - (m : ℝ) ^ 2)) • (W1 - X0)) ∧
      0 < cross ((1 / ((k : ℝ) ^ 2 - (m : ℝ) ^ 2)) • (W1 - X0)) (Y - X0) ∧
      (dist X X0 = (m : ℝ) * k ∨ dist X X0 = (k : ℝ) ^ 2)

def West3 (D : CongruentDissection N) (k m : ℕ) (X0 e : Plane) : Prop :=
  ∃ (tW : Fin N) (W2 : Plane), HasV D tW X0 (X0 - ((k : ℝ) ^ 2) • e) W2 ∧
    dist W2 X0 = (k : ℝ) ^ 2 - (m : ℝ) ^ 2 ∧ 0 < cross e (W2 - X0) ∧ (D.tile tW).localAngle X0 = alphaT m k ∧
    ∃ (G : Fin N) (X Y : Plane) (d : ℝ), 0 < d ∧ HasV D G X0 X Y ∧
      X = X0 + d • ((1 / ((k : ℝ) ^ 2 - (m : ℝ) ^ 2)) • (W2 - X0)) ∧
      cross ((1 / ((k : ℝ) ^ 2 - (m : ℝ) ^ 2)) • (W2 - X0)) (Y - X0) < 0 ∧
      (dist X X0 = (m : ℝ) * k ∨ dist X X0 = (k : ℝ) ^ 2)

theorem east3_false (D : CongruentDissection N) (k m : ℕ) (X0 e : Plane)
    (hm1 : 1 ≤ m) (hmk : m < k) (hco : Nat.Coprime m k)
    (hMod : Erdos634.Draft.FDBBaseBetaE1.HasSides D.model ((m : ℝ) * k) ((k : ℝ) ^ 2 - (m : ℝ) ^ 2) ((k : ℝ) ^ 2))
    (hirr : ¬ (∃ q : ℚ, alphaT m k = (q : ℝ) * Real.pi))
    (hnoγ : ∀ t (i : Fin 3), (D.tile t).pts i ∈ Set.range D.target.pts → (D.tile t).localAngle ((D.tile t).pts i) ≠ gammaT m k)
    (hev : ‖e‖ = 1) (hside : ∀ y ∈ D.target.carrier, 0 ≤ cross e (y - X0))
    (n : ℕ) (hn1 : 1 ≤ n) (hnk : n < k) (hrun : CRun D ((k : ℝ) ^ 2) X0 e n)
    (hstop : StoppedAt D (gammaT m k) (X0 + ((n : ℝ) * (k : ℝ) ^ 2) • e) e) (hE : East3 D k m X0 e) : False := by
  obtain ⟨tE, W1, hV, hdW, hnW, hang, G, X, Y, d, hd, hVG, hX, hY, hdist⟩ := hE
  have hbpos : (0 : ℝ) < (k : ℝ) ^ 2 - (m : ℝ) ^ 2 := by
    have : (m : ℝ) < k := by exact_mod_cast hmk
    have : (0 : ℝ) < m := by exact_mod_cast hm1
    nlinarith
  have hj0 : ‖(1 / ((k : ℝ) ^ 2 - (m : ℝ) ^ 2)) • (W1 - X0)‖ = 1 := by
    rw [norm_smul, ← dist_eq_norm, hdW, Real.norm_of_nonneg (by positivity)]
    field_simp
  refine printedL33 N D k m X0 e _ n hm1 hmk hco hMod hirr hnoγ hev hj0 hside hn1 hrun hnk hstop ?_ G X Y d hd hVG hX hY hdist
  refine ⟨?_, tE, ?_, hang⟩
  · rw [cross_smul_right]
    have h2 : 0 < 1 / ((k : ℝ) ^ 2 - (m : ℝ) ^ 2) := by positivity
    exact mul_pos h2 hnW
  · have : X0 + ((k : ℝ) ^ 2 - (m : ℝ) ^ 2) • ((1 / ((k : ℝ) ^ 2 - (m : ℝ) ^ 2)) • (W1 - X0)) = W1 := by
      rw [smul_smul, mul_one_div_cancel hbpos.ne', one_smul]; abel
    rw [this]; exact hV

theorem cross_rho_rho {e : Plane} (he : ‖e‖ = 1) (a b : Plane) : cross (rhoLin e a) (rhoLin e b) = -cross a b := by
  have h2 := Erdos634.Geometry.norm_sq_coords e
  rw [he] at h2
  rw [rhoLin_apply he, rhoLin_apply he]
  have hi : ∀ v : Plane, inner ℝ e v = e 0 * v 0 + e 1 * v 1 := fun v => by
    rw [Erdos634.Geometry.inner_coords]
  rw [hi, hi]
  simp only [cross, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  have : e 0 ^ 2 + e 1 ^ 2 = 1 := by linarith
  linear_combination (-2 * (a 0 * b 1 - a 1 * b 0)) * this

theorem west3_false (D : CongruentDissection N) (k m : ℕ) (X0 e : Plane)
    (hm1 : 1 ≤ m) (hmk : m < k) (hco : Nat.Coprime m k)
    (hMod : Erdos634.Draft.FDBBaseBetaE1.HasSides D.model ((m : ℝ) * k) ((k : ℝ) ^ 2 - (m : ℝ) ^ 2) ((k : ℝ) ^ 2))
    (hirr : ¬ (∃ q : ℚ, alphaT m k = (q : ℝ) * Real.pi))
    (hnoγ : ∀ t (i : Fin 3), (D.tile t).pts i ∈ Set.range D.target.pts → (D.tile t).localAngle ((D.tile t).pts i) ≠ gammaT m k)
    (hev : ‖e‖ = 1) (hside : ∀ y ∈ D.target.carrier, 0 ≤ cross e (y - X0))
    (n : ℕ) (hn1 : 1 ≤ n) (hnk : n < k) (t : ℕ → Fin N)
    (hrun : CRunT D ((k : ℝ) ^ 2) (X0 - ((n : ℝ) * (k : ℝ) ^ 2) • e) e n t)
    (hstart : StoppedAtStart D (gammaT m k) (X0 - ((n : ℝ) * (k : ℝ) ^ 2) • e) e) (hW : West3 D k m X0 e) : False := by
  set c : ℝ := (k : ℝ) ^ 2 with hc
  set φ : Plane ≃ᵃⁱ[ℝ] Plane := mirrorIso e X0 with hφdef
  set D' : CongruentDissection N := isoCD φ D with hD'
  have hφ : ∀ v : Plane, φ (X0 + v) = X0 + rhoLin e v := by
    intro v; rw [hφdef, mirrorIso_apply, neg_add_cancel_left]
  have hφ0 : φ X0 = X0 := by have := hφ 0; simpa using this
  have hinv : ∀ x, φ (φ x) = x := fun x => mirror_involutive X0 x hev
  have hsub : ∀ x y, φ x - φ y = rhoLin e (x - y) := fun x y => mirror_sub hev X0 x y
  have hrhoe : ∀ s : ℝ, rhoLin e (s • e) = -(s • e) := by
    intro s; rw [map_smul, rho_e hev]; module
  have hφe : ∀ s : ℝ, φ (X0 + s • e) = X0 - s • e := by
    intro s; rw [hφ, hrhoe]; abel
  have hφe' : ∀ s : ℝ, φ (X0 - s • e) = X0 + s • e := by
    intro s; have h := hφe (-s); rw [neg_smul, ← sub_eq_add_neg, sub_neg_eq_add] at h; exact h
  have hbpos : (0 : ℝ) < c - (m : ℝ) ^ 2 := by
    have : (m : ℝ) < k := by exact_mod_cast hmk
    have : (0 : ℝ) < m := by exact_mod_cast hm1
    rw [hc]; nlinarith
  -- East3 for the image
  have hE : East3 D' k m X0 e := by
    obtain ⟨tW, W2, hV, hdW, hnW, hang, G, X, Y, d, hd, hVG, hX, hY, hdist⟩ := hW
    refine ⟨tW, φ W2, ?_, ?_, ?_, ?_, G, φ X, φ Y, d, hd, ?_, ?_, ?_, ?_⟩
    · have := isoCD_hasV φ hV
      rwa [hφ0, hφe'] at this
    · rw [← hφ0, φ.dist_map]; exact hdW
    · have e1 : φ W2 - X0 = rhoLin e (W2 - X0) := by
        have := hsub W2 X0; rwa [hφ0] at this
      rw [e1, cross_rho hev]; exact hnW
    · have := isoCD_localAngle_hasV φ hV
      rw [hφ0] at this; rw [this]; exact hang
    · have := isoCD_hasV φ hVG
      rwa [hφ0] at this
    · have e1 : φ X - X0 = rhoLin e (X - X0) := by have := hsub X X0; rwa [hφ0] at this
      have e2 : φ W2 - X0 = rhoLin e (W2 - X0) := by have := hsub W2 X0; rwa [hφ0] at this
      have hX' : X - X0 = d • ((1 / (c - (m : ℝ) ^ 2)) • (W2 - X0)) := by rw [hX]; abel
      have e3 : φ X = X0 + (φ X - X0) := by abel
      rw [e3, e1, e2, hX', map_smul, map_smul]
    · have e1 : φ Y - X0 = rhoLin e (Y - X0) := by have := hsub Y X0; rwa [hφ0] at this
      have e2 : φ W2 - X0 = rhoLin e (W2 - X0) := by have := hsub W2 X0; rwa [hφ0] at this
      rw [e1, e2, cross_smul_left, cross_rho_rho hev]
      have hh : 0 < 1 / (c - (m : ℝ) ^ 2) := by positivity
      rw [cross_smul_left] at hY
      nlinarith [mul_neg_of_pos_of_neg hh (show cross (W2 - X0) (Y - X0) < 0 by
        have h2 := hY; by_contra hcon; push_neg at hcon; nlinarith [mul_nonneg hh.le hcon])]
    · have := φ.dist_map X X0
      rw [hφ0] at this; rw [this]; exact hdist
  -- the standing hypotheses of the image
  have hnoγ' : ∀ t (i : Fin 3), (D'.tile t).pts i ∈ Set.range D'.target.pts →
      (D'.tile t).localAngle ((D'.tile t).pts i) ≠ gammaT m k := by
    intro t' i hmem
    obtain ⟨j, hj⟩ := hmem
    have hj' : D.target.pts j = (D.tile t').pts i := φ.injective hj
    have := hnoγ t' i ⟨j, hj'⟩
    rw [isoCD_tile_pts, isoCD_localAngle]
    exact this
  have hside' : ∀ y ∈ D'.target.carrier, 0 ≤ cross e (y - X0) := by
    intro y hy
    have hcar : D'.target.carrier = φ.toAffineEquiv '' D.target.carrier := mapTri_carrier _ _
    rw [hcar] at hy
    obtain ⟨y0, hy0, rfl⟩ := hy
    have h1 : φ.toAffineEquiv y0 - X0 = rhoLin e (y0 - X0) := by
      have := hsub y0 X0; rw [hφ0] at this; exact this
    rw [h1, cross_rho hev]
    exact hside y0 hy0
  -- the reversed run
  have hcast : ∀ i : ℕ, i < n → ((n - 1 - i : ℕ) : ℝ) = (n : ℝ) - 1 - i := by
    intro i hi
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
  have hrun' : CRun D' c X0 e n := by
    refine ⟨fun i => t (n - 1 - i), fun i hi => ?_⟩
    obtain ⟨W, hV, hnW⟩ := hrun (n - 1 - i) (by omega)
    have hc1 := hcast i hi
    refine ⟨φ W, ?_, ?_⟩
    · have hA : φ ((X0 - ((n : ℝ) * c) • e) + (((n - 1 - i : ℕ) : ℝ) * c) • e) = X0 + (((i : ℝ) + 1) * c) • e := by
        have : (X0 - ((n : ℝ) * c) • e) + (((n - 1 - i : ℕ) : ℝ) * c) • e = X0 + (-(((i : ℝ) + 1) * c)) • e := by
          rw [hc1]; module
        rw [this, hφe, neg_smul, sub_neg_eq_add]
      have hB : φ ((X0 - ((n : ℝ) * c) • e) + ((((n - 1 - i : ℕ) : ℝ) + 1) * c) • e) = X0 + ((i : ℝ) * c) • e := by
        have : (X0 - ((n : ℝ) * c) • e) + ((((n - 1 - i : ℕ) : ℝ) + 1) * c) • e = X0 + (-((i : ℝ) * c)) • e := by
          rw [hc1]; module
        rw [this, hφe, neg_smul, sub_neg_eq_add]
      have := (isoCD_hasV φ hV).swap
      rw [hA, hB] at this
      simpa using this
    · have e1 : φ W - X0 = rhoLin e (W - X0) := by have := hsub W X0; rwa [hφ0] at this
      rw [e1, cross_rho hev]
      have e2 : cross e (W - X0) = cross e (W - (X0 - ((n : ℝ) * c) • e)) := by
        simp only [cross, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
      rw [e2]; exact hnW
  have hVn : φ (X0 - ((n : ℝ) * c) • e) = X0 + ((n : ℝ) * c) • e := hφe' _
  have hstop' : StoppedAt D' (gammaT m k) (X0 + ((n : ℝ) * c) • e) e := by
    rw [← hVn]
    rcases hstart with hv | ⟨t1, δ, W, hδ, hV, hγ⟩
    · left
      obtain ⟨j, hj⟩ := hv
      refine ⟨j, ?_⟩
      rw [isoCD_target_pts, hj]
    · right
      refine ⟨t1, δ, φ W, hδ, ?_, ?_⟩
      · have h1 := isoCD_hasV φ hV
        have h2 : φ ((X0 - ((n : ℝ) * c) • e) - δ • e) = φ (X0 - ((n : ℝ) * c) • e) + δ • e := by
          have e1 : φ ((X0 - ((n : ℝ) * c) • e) - δ • e) - φ (X0 - ((n : ℝ) * c) • e) = rhoLin e (-(δ • e)) := by
            rw [hsub]; congr 1; abel
          rw [map_neg, hrhoe] at e1
          have := eq_add_of_sub_eq e1
          rw [this]; simp only [neg_neg]; abel
        rw [h2] at h1
        exact h1
      · have := isoCD_localAngle_hasV φ hV
        rw [this]; exact hγ
  exact east3_false D' k m X0 e hm1 hmk hco hMod hirr hnoγ' hev hside' n hn1 hnk hrun' hstop' hE

end Erdos634.Draft.BRPFW4
