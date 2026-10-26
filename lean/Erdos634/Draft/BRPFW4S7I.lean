import Mathlib
import Erdos634.Draft.BRPFW4S7R
import Erdos634.Draft.BRPFW4S7O
import Erdos634.GammaTrapLt

/-!
# BRPF W4, S7 (module I): more redundant hypotheses of printed Lemmas 32/33

NOTE, UNAUDITED.  Credit: Beeson-Rosu (arXiv 2607.23453 v3, Section 11, Lemmas 32, 33), Beeson, Laczkovich, Bonfioli, Zhang, Paliy, Herdt.  Formalization debt, not progress on the /goal outcomes.
* `cos_alphaT_general`: `cos alpha = 1 - m^2/(2k^2)` for every tile `(km, k^2-m^2, k^2)`.
* `hasSides_of_tile1`: `Tile1` with `||e|| = ||j0|| = 1` implies `HasSides D.model (km, k^2-m^2, k^2)` (law of cosines + congruence): the hypothesis `HasSides` is REDUNDANT; violating it alone is impossible.
  `printedL33_noIrrSides`, `printedL32_noIrrSidesRS1` are the printed lemmas without `HasSides` (and without `alpha` irrational, `r < s`, `1 <= r`).
* `crun_one_of_tile1`: for a run of one edge (`k = 2`) `CRun` is implied by `Tile1`.
* `hnoG_of_corners`: `hnoG` holds whenever every target corner angle is `< gamma`; so violating `hnoG` forces a target corner angle `>= gamma`.
-/

open scoped Classical
namespace Erdos634.Draft.BRPFW4S7I
open Erdos634.Geometry Erdos634.CertCoord Erdos634.Draft.BRPFW4 Erdos634.Draft.SideRun
set_option maxHeartbeats 800000

theorem cos_alphaT_general (m k : ℕ) (hm : 1 ≤ m) (hmk : m < k) :
    Real.cos (alphaT m k) = 1 - (m : ℝ) ^ 2 / (2 * (k : ℝ) ^ 2) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hmk' : (m : ℝ) < k := by exact_mod_cast hmk
  have hk : (0 : ℝ) < k := lt_trans hm' hmk'
  have h : alphaT m k = 2 * Real.arcsin ((m : ℝ) / (2 * (k : ℝ))) :=
    Erdos634.Draft.BRPFW4S7R.modelAlpha_eq (m : ℝ) (k : ℝ) hm' hmk'
  have hs0 : 0 < (m : ℝ) / (2 * (k : ℝ)) := by positivity
  have hs1 : (m : ℝ) / (2 * (k : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  rw [h, Real.cos_two_mul, Real.cos_sq', Real.sin_arcsin (by linarith) hs1]
  field_simp
  ring

theorem exists_perm3 : ∀ k m j : Fin 3, k ≠ m → k ≠ j → m ≠ j → ∃ τ : Equiv.Perm (Fin 3), τ 0 = k ∧ τ 1 = m ∧ τ 2 = j := by decide

/-- **`HasSides` is implied by `Tile1` and the two unit-vector hypotheses**: a tile with vertices `U`, `U + c e`, `U + b j0` and angle `alpha` at `U` has sides `(c, b, a)` (law of cosines with `cos alpha = 1 - m^2/(2k^2)`); the model is congruent to it. -/
theorem hasSides_of_tile1 {N : ℕ} (D : CongruentDissection N) (k m : ℕ) (hm : 1 ≤ m) (hmk : m < k) (U e j0 : Plane)
    (he : ‖e‖ = 1) (hj : ‖j0‖ = 1)
    (h : Tile1 D (alphaT m k) ((k : ℝ) ^ 2) ((k : ℝ) ^ 2 - (m : ℝ) ^ 2) U e j0) :
    Erdos634.Draft.FDBBaseBetaE1.HasSides D.model ((m : ℝ) * k) ((k : ℝ) ^ 2 - (m : ℝ) ^ 2) ((k : ℝ) ^ 2) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hmk' : (m : ℝ) < k := by exact_mod_cast hmk
  have hk : (0 : ℝ) < k := lt_trans hm' hmk'
  obtain ⟨-, t, ⟨k0, m0, j0', hkm, hkj, hmj, hk0, hm0, hj0⟩, hang⟩ := h
  -- the angle at `U` between `U + c e` and `U + b j0`
  have hA : cornerAngle (U + ((k : ℝ) ^ 2) • e) U (U + (((k : ℝ) ^ 2 - (m : ℝ) ^ 2)) • j0) = alphaT m k := by
    rw [← hang, ← hk0, Tri.localAngle_vertex]
    show _ = cornerAngle ((D.tile t).pts (k0 + 1)) ((D.tile t).pts k0) ((D.tile t).pts (k0 + 2))
    rcases Erdos634.Draft.BRPFW4S7O.fin3_cases k0 m0 j0' hkm hkj hmj with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [← h1, ← h2, hm0, hj0, hk0]
    · rw [← h1, ← h2, hm0, hj0, hk0]
      unfold cornerAngle; exact EuclideanGeometry.angle_comm _ _ _
  have hl := EuclideanGeometry.law_cos (U + ((k : ℝ) ^ 2) • e) U (U + (((k : ℝ) ^ 2 - (m : ℝ) ^ 2)) • j0)
  have d1 : dist (U + ((k : ℝ) ^ 2) • e) U = (k : ℝ) ^ 2 := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, he, mul_one, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have d2 : dist (U + (((k : ℝ) ^ 2 - (m : ℝ) ^ 2)) • j0) U = (k : ℝ) ^ 2 - (m : ℝ) ^ 2 := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, hj, mul_one, Real.norm_eq_abs, abs_of_pos (by nlinarith)]
  have hc := cos_alphaT_general m k hm hmk
  unfold cornerAngle at hA
  rw [hA, hc, d1, d2] at hl
  have d3 : dist (U + ((k : ℝ) ^ 2) • e) (U + (((k : ℝ) ^ 2 - (m : ℝ) ^ 2)) • j0) = (m : ℝ) * k := by
    have hsq : dist (U + ((k : ℝ) ^ 2) • e) (U + (((k : ℝ) ^ 2 - (m : ℝ) ^ 2)) • j0) ^ 2 = ((m : ℝ) * k) ^ 2 := by
      rw [pow_two, hl]; field_simp; ring
    exact (pow_left_inj₀ dist_nonneg (by positivity) two_ne_zero).mp hsq
  -- sides of the tile
  obtain ⟨τ, h0, h1, h2⟩ := exists_perm3 k0 m0 j0' hkm hkj hmj
  have hT : Erdos634.Draft.FDBBaseBetaE1.HasSides (D.tile t) ((m : ℝ) * k) ((k : ℝ) ^ 2 - (m : ℝ) ^ 2) ((k : ℝ) ^ 2) := by
    refine ⟨τ, ?_, ?_, ?_⟩
    · rw [h1, h2, hm0, hj0]; exact d3
    · rw [h2, h0, hj0, hk0]; exact d2
    · rw [h0, h1, hk0, hm0]; rw [dist_comm]; exact d1
  obtain ⟨σ, hσ⟩ := (D.tiles_congruent t).dist_eq
  obtain ⟨τ', h1', h2', h3'⟩ := hT
  refine ⟨τ'.trans σ, ?_, ?_, ?_⟩
  · rw [Equiv.trans_apply, Equiv.trans_apply, ← hσ]; exact h1'
  · rw [Equiv.trans_apply, Equiv.trans_apply, ← hσ]; exact h2'
  · rw [Equiv.trans_apply, Equiv.trans_apply, ← hσ]; exact h3'

/-- for a run of ONE edge (`k = 2`), `CRun` is implied by `Tile1` -/
theorem crun_one_of_tile1 {N : ℕ} (D : CongruentDissection N) (α c b : ℝ) (hb : 0 < b) (U e j0 : Plane) (h : Tile1 D α c b U e j0) :
    CRun D c U e 1 := by
  obtain ⟨hcr, t, hV, -⟩ := h
  refine ⟨fun _ => t, fun i hi => ?_⟩
  have : i = 0 := by omega
  subst this
  refine ⟨U + b • j0, ?_, ?_⟩
  · simpa using hV
  · have : U + b • j0 - U = b • j0 := by abel
    rw [this]; unfold cross at hcr ⊢; simp at hcr ⊢; nlinarith

/-- **`hnoG` is implied by the target having all corner angles below `gamma`**: a tile angle at a target vertex is at most the corner angle.  So violating `hnoG` forces a target corner angle `>= gamma`. -/
theorem hnoG_of_corners {N : ℕ} (D : CongruentDissection N) (γ : ℝ) (h : ∀ k : Fin 3, D.target.angleAt k < γ) :
    ∀ (t : Fin N) (i : Fin 3), (D.tile t).pts i ∈ Set.range D.target.pts → (D.tile t).localAngle ((D.tile t).pts i) ≠ γ := by
  intro t i ⟨k, hk⟩
  rw [← hk]
  have := Erdos634.Geometry.Dissection.localAngle_le_corner D.toDissection t k
  have hlt := h k
  intro heq
  have h2 : D.target.angleAt k = cornerAngle (D.target.pts (k + 1)) (D.target.pts k) (D.target.pts (k + 2)) := rfl
  rw [← h2] at this
  rw [heq] at this
  exact absurd (this.trans_lt hlt) (lt_irrefl _)

/-! ## Strengthened printed Lemmas 33 and 32 without the hypothesis `HasSides` (implied by `Tile1` and the unit vectors), nor `alpha` irrational -/

def PrintedL33_noIrrSides : Prop :=
  ∀ (N : ℕ) (D : CongruentDissection N) (k m : ℕ) (U e j0 : Plane) (n : ℕ),
    1 ≤ m → m < k → Nat.Coprime m k →
    (∀ t (i : Fin 3), (D.tile t).pts i ∈ Set.range D.target.pts → (D.tile t).localAngle ((D.tile t).pts i) ≠ gammaT m k) →
    ‖e‖ = 1 → ‖j0‖ = 1 →
    (∀ y ∈ D.target.carrier, 0 ≤ cross e (y - U)) → 1 ≤ n →
    CRun D ((k : ℝ) ^ 2) U e n → n < k →
    StoppedAt D (gammaT m k) (U + ((n : ℝ) * (k : ℝ) ^ 2) • e) e →
    Tile1 D (alphaT m k) ((k : ℝ) ^ 2) ((k : ℝ) ^ 2 - (m : ℝ) ^ 2) U e j0 →
    ∀ (t0 : Fin N) (X Y : Plane) (d : ℝ), 0 < d →
      HasV D t0 U X Y → X = U + d • j0 → 0 < cross j0 (Y - U) →
      (dist X U = (m : ℝ) * k ∨ dist X U = (k : ℝ) ^ 2) → False

theorem printedL33_noIrrSides : PrintedL33_noIrrSides := by
  intro N D k m U e j0 n hm1 hmk hco hnoG he hj hside hn1 hrun hnk hstop ht1
  exact Erdos634.Draft.BRPFW4S7R.printedL33_noIrr N D k m U e j0 n hm1 hmk hco
    (hasSides_of_tile1 D k m hm1 hmk U e j0 he hj ht1) hnoG he hj hside hn1 hrun hnk hstop ht1

def PrintedL32_noIrrSidesRS1 : Prop :=
  ∀ (N : ℕ) (D : CongruentDissection N) (k m : ℕ) (U e j0 : Plane) (n s r : ℕ),
    1 ≤ m → m < k → Nat.Coprime m k →
    (∀ t (i : Fin 3), (D.tile t).pts i ∈ Set.range D.target.pts → (D.tile t).localAngle ((D.tile t).pts i) ≠ gammaT m k) →
    ‖e‖ = 1 → ‖j0‖ = 1 →
    (∀ y ∈ D.target.carrier, 0 ≤ cross e (y - U)) → 1 ≤ n →
    CRun D ((k : ℝ) ^ 2) U e n → n < k →
    StoppedAt D (gammaT m k) (U + ((n : ℝ) * (k : ℝ) ^ 2) • e) e →
    Tile1 D (alphaT m k) ((k : ℝ) ^ 2) ((k : ℝ) ^ 2 - (m : ℝ) ^ 2) U e j0 →
    s ≤ n →
    ¬ (Trap D U e j0 ((k : ℝ) ^ 2) ((k : ℝ) ^ 2 - (m : ℝ) ^ 2) s r ∧
       ∃ i0 : ℕ, i0 < s - r ∧ EastB D U e j0 ((k : ℝ) ^ 2) ((k : ℝ) ^ 2 - (m : ℝ) ^ 2) r i0)

theorem printedL32_noIrrSidesRS1 : PrintedL32_noIrrSidesRS1 := by
  intro N D k m U e j0 n s r hm1 hmk hco hnoG he hj hside hn1 hrun hnk hstop ht1 hsn
  exact Erdos634.Draft.BRPFW4S7O.printedL32_noIrrRS1 N D k m U e j0 n s r hm1 hmk hco
    (hasSides_of_tile1 D k m hm1 hmk U e j0 he hj ht1) hnoG he hj hside hn1 hrun hnk hstop ht1 hsn

end Erdos634.Draft.BRPFW4S7I

#print axioms Erdos634.Draft.BRPFW4S7I.hasSides_of_tile1
#print axioms Erdos634.Draft.BRPFW4S7I.printedL33_noIrrSides
#print axioms Erdos634.Draft.BRPFW4S7I.printedL32_noIrrSidesRS1
#print axioms Erdos634.Draft.BRPFW4S7I.crun_one_of_tile1
#print axioms Erdos634.Draft.BRPFW4S7I.hnoG_of_corners
