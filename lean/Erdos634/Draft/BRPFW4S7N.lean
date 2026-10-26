import Mathlib
import Erdos634.Draft.BRPFW4S7I
import Erdos634.Draft.BRPFW4S7R
import Erdos634.Draft.BRPFW4S7O

/-!
# BRPF W4, S7 (module N): the unit-vector hypotheses of printed Lemmas 32/33 are redundant (one at a time)

NOTE, UNAUDITED.  Credit: Beeson-Rosu (arXiv 2607.23453 v3, Section 11, Lemmas 32, 33), Beeson, Laczkovich, Bonfioli, Zhang, Paliy, Herdt.  Formalization debt, not progress on the /goal outcomes.
`Tile1` fixes a tile with vertices `U`, `U + c e`, `U + b j0` and angle `alpha` at `U`; its three pair-distances are `c||e||`, `b||j0||` and a third side given by the law of cosines (`cos alpha = 1 - m^2/(2k^2)`),
and by `HasSides` they are a permutation of `(a,b,c)` (`tile_sides_perm`, six assignments).  `norm_e_of_tile1`: `||j0|| = 1` implies `||e|| = 1`; `norm_j_of_tile1`: `||e|| = 1` implies `||j0|| = 1` (uses
`nat_golden`: `m^2 + mk <> k^2` for coprime `1 <= m < k`).  `printedL33_noNormE/J`, `printedL32_noNormE/J` are the printed lemmas without one of the two norm hypotheses and without `alpha` irrational.
BOTH cannot be dropped by this argument: the mirror assignment `(c||e||, b||j0||) = (b, c)` satisfies the law of cosines (`mirror_assignment_law`): `||e|| = b/c`, `||j0|| = c/b` is the SAME lemma with the roles of
the `b` and `c` edges exchanged, a different statement.
-/

open scoped Classical
namespace Erdos634.Draft.BRPFW4S7N
theorem case5_false (K M : ℝ) (h0 : 0 < M) (h1 : M < K) :
    (K ^ 2) ^ 2 ≠ (K ^ 2 - M ^ 2) ^ 2 + (K ^ 2 - M ^ 2) ^ 2 - 2 * (K ^ 2 - M ^ 2) * (K ^ 2 - M ^ 2) * (1 - M ^ 2 / (2 * K ^ 2)) := by
  intro h
  have hK : 0 < K := lt_trans h0 h1
  have : (K ^ 2) ^ 2 * K ^ 2 = (K ^ 2 - M ^ 2) ^ 2 * M ^ 2 := by
    field_simp at h; nlinarith [h]
  have hB : M ^ 2 < K ^ 2 := by nlinarith
  have hA : (K ^ 2 - M ^ 2) ^ 2 < (K ^ 2) ^ 2 := by
    have := mul_pos (pow_pos h0 2) (show 0 < 2 * K ^ 2 - M ^ 2 by nlinarith)
    nlinarith
  have := mul_lt_mul'' hA hB (sq_nonneg _) (sq_nonneg _)
  nlinarith [this]

theorem case6_false (K M : ℝ) (h0 : 0 < M) (h1 : M < K) :
    (K ^ 2) ^ 2 ≠ (K * M) ^ 2 + (K ^ 2 - M ^ 2) ^ 2 - 2 * (K * M) * (K ^ 2 - M ^ 2) * (1 - M ^ 2 / (2 * K ^ 2)) := by
  intro h
  have hK : 0 < K := lt_trans h0 h1
  have h2 : 0 < 2 * (K * M) * (K ^ 2 - M ^ 2) * (1 - M ^ 2 / (2 * K ^ 2)) := by
    have : M ^ 2 / (2 * K ^ 2) < 1 := by rw [div_lt_one (by positivity)]; nlinarith
    have : 0 < K ^ 2 - M ^ 2 := by nlinarith
    positivity
  have h3 : M ^ 2 * M ^ 2 < K ^ 2 * M ^ 2 := by
    have := mul_pos (show 0 < K ^ 2 - M ^ 2 by nlinarith) (pow_pos h0 2)
    nlinarith
  nlinarith [h, h2, h3]

theorem case3j_false (K M : ℝ) (h0 : 0 < M) (h1 : M < K) (hg : M * M + M * K ≠ K * K) :
    (K ^ 2 - M ^ 2) ^ 2 ≠ (K ^ 2) ^ 2 + (K * M) ^ 2 - 2 * (K ^ 2) * (K * M) * (1 - M ^ 2 / (2 * K ^ 2)) := by
  intro h
  have hK : 0 < K := lt_trans h0 h1
  have h' : (K ^ 2 - M ^ 2) ^ 2 = (K ^ 2) ^ 2 + (K * M) ^ 2 - K * M * (2 * K ^ 2 - M ^ 2) := by
    rw [h]; field_simp
  have : M * ((M - 2 * K) * (M * M + M * K - K * K)) = 0 := by nlinarith [h']
  rcases mul_eq_zero.mp this with hM | hr
  · exact absurd hM h0.ne'
  · rcases mul_eq_zero.mp hr with hs | hq
    · linarith
    · exact hg (by linarith)
open Erdos634.Geometry Erdos634.CertCoord Erdos634.Draft.BRPFW4 Erdos634.Draft.SideRun Erdos634.Draft.BRPFW4S7I
set_option maxHeartbeats 1600000

theorem perm3 : ∀ i j l : Fin 3, i ≠ j → i ≠ l → j ≠ l →
    (i = 0 ∧ j = 1 ∧ l = 2) ∨ (i = 0 ∧ j = 2 ∧ l = 1) ∨ (i = 1 ∧ j = 0 ∧ l = 2) ∨
    (i = 1 ∧ j = 2 ∧ l = 0) ∨ (i = 2 ∧ j = 0 ∧ l = 1) ∨ (i = 2 ∧ j = 1 ∧ l = 0) := by decide

/-- the six assignments of the model sides `(a,b,c)` to the three pair-distances of a tile -/
theorem tile_sides_perm {N : ℕ} (D : CongruentDissection N) (t : Fin N) (a b c : ℝ)
    (hS : Erdos634.Draft.FDBBaseBetaE1.HasSides D.model a b c) (k0 m0 j0 : Fin 3) (h1 : k0 ≠ m0) (h2 : k0 ≠ j0) (h3 : m0 ≠ j0)
    (d1 d2 d3 : ℝ) (hd1 : d1 = dist ((D.tile t).pts k0) ((D.tile t).pts m0))
    (hd2 : d2 = dist ((D.tile t).pts k0) ((D.tile t).pts j0)) (hd3 : d3 = dist ((D.tile t).pts m0) ((D.tile t).pts j0)) :
    (d1 = c ∧ d2 = b ∧ d3 = a) ∨ (d1 = b ∧ d2 = c ∧ d3 = a) ∨ (d1 = c ∧ d2 = a ∧ d3 = b) ∨
    (d1 = a ∧ d2 = c ∧ d3 = b) ∨ (d1 = b ∧ d2 = a ∧ d3 = c) ∨ (d1 = a ∧ d2 = b ∧ d3 = c) := by
  obtain ⟨τ, hA, hB, hC⟩ := hS
  obtain ⟨σ, hσ⟩ := (D.tiles_congruent t).dist_eq
  have e1 : d1 = dist (D.model.pts (σ k0)) (D.model.pts (σ m0)) := by rw [hd1]; exact hσ _ _
  have e2 : d2 = dist (D.model.pts (σ k0)) (D.model.pts (σ j0)) := by rw [hd2]; exact hσ _ _
  have e3 : d3 = dist (D.model.pts (σ m0)) (D.model.pts (σ j0)) := by rw [hd3]; exact hσ _ _
  obtain ⟨i, hi⟩ : ∃ i, σ k0 = τ i := ⟨τ.symm (σ k0), by simp⟩
  obtain ⟨j, hj⟩ : ∃ j, σ m0 = τ j := ⟨τ.symm (σ m0), by simp⟩
  obtain ⟨l, hl⟩ : ∃ l, σ j0 = τ l := ⟨τ.symm (σ j0), by simp⟩
  rw [hi, hj] at e1; rw [hi, hl] at e2; rw [hj, hl] at e3
  have hij : i ≠ j := fun h => h1 (σ.injective (by rw [hi, hj, h]))
  have hil : i ≠ l := fun h => h2 (σ.injective (by rw [hi, hl, h]))
  have hjl : j ≠ l := fun h => h3 (σ.injective (by rw [hj, hl, h]))
  have c21 : dist (D.model.pts (τ 2)) (D.model.pts (τ 1)) = a := by rw [dist_comm]; exact hA
  have c02 : dist (D.model.pts (τ 0)) (D.model.pts (τ 2)) = b := by rw [dist_comm]; exact hB
  have c10 : dist (D.model.pts (τ 1)) (D.model.pts (τ 0)) = c := by rw [dist_comm]; exact hC
  rcases perm3 i j l hij hil hjl with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · left; exact ⟨e1.trans hC, e2.trans c02, e3.trans hA⟩
  · right; left; exact ⟨e1.trans c02, e2.trans hC, e3.trans c21⟩
  · right; right; left; exact ⟨e1.trans c10, e2.trans hA, e3.trans c02⟩
  · right; right; right; left; exact ⟨e1.trans hA, e2.trans c10, e3.trans hB⟩
  · right; right; right; right; left; exact ⟨e1.trans hB, e2.trans c21, e3.trans hC⟩
  · right; right; right; right; right; exact ⟨e1.trans c21, e2.trans hB, e3.trans c10⟩

theorem tile1_corner {N : ℕ} (D : CongruentDissection N) (α c b : ℝ) (U e j0 : Plane) (h : Tile1 D α c b U e j0) :
    ∃ (t : Fin N) (k0 m0 j0' : Fin 3), k0 ≠ m0 ∧ k0 ≠ j0' ∧ m0 ≠ j0' ∧ (D.tile t).pts k0 = U ∧
      (D.tile t).pts m0 = U + c • e ∧ (D.tile t).pts j0' = U + b • j0 ∧ cornerAngle (U + c • e) U (U + b • j0) = α := by
  obtain ⟨-, t, ⟨k0, m0, j0', hkm, hkj, hmj, hk0, hm0, hj0⟩, hang⟩ := h
  refine ⟨t, k0, m0, j0', hkm, hkj, hmj, hk0, hm0, hj0, ?_⟩
  rw [← hang, ← hk0, Tri.localAngle_vertex]
  show _ = cornerAngle ((D.tile t).pts (k0 + 1)) ((D.tile t).pts k0) ((D.tile t).pts (k0 + 2))
  rcases Erdos634.Draft.BRPFW4S7O.fin3_cases k0 m0 j0' hkm hkj hmj with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [← h1, ← h2, hm0, hj0, hk0]
  · rw [← h1, ← h2, hm0, hj0, hk0]
    unfold cornerAngle; exact EuclideanGeometry.angle_comm _ _ _

theorem nat_golden (m k : ℕ) (hco : Nat.Coprime m k) (hm : 1 ≤ m) (hmk : m < k) : m * m + m * k ≠ k * k := by
  intro h
  have hd : m ∣ k * k := ⟨m + k, by nlinarith⟩
  have hm1 : m = 1 := Nat.Coprime.eq_one_of_dvd (Nat.Coprime.mul_right hco hco) hd
  subst hm1
  nlinarith

/-- the data of `Tile1`: distances `d1 = c ||e||`, `d2 = b ||j0||` and the law of cosines for the third side -/
theorem tile1_law (k m : ℕ) (hm : 1 ≤ m) (hmk : m < k) (U e j0 : Plane)
    (hang : cornerAngle (U + ((k : ℝ) ^ 2) • e) U (U + (((k : ℝ) ^ 2 - (m : ℝ) ^ 2)) • j0) = alphaT m k) :
    dist (U + ((k : ℝ) ^ 2) • e) (U + (((k : ℝ) ^ 2 - (m : ℝ) ^ 2)) • j0) ^ 2 =
      ((k : ℝ) ^ 2 * ‖e‖) ^ 2 + (((k : ℝ) ^ 2 - (m : ℝ) ^ 2) * ‖j0‖) ^ 2 -
        2 * ((k : ℝ) ^ 2 * ‖e‖) * (((k : ℝ) ^ 2 - (m : ℝ) ^ 2) * ‖j0‖) * (1 - (m : ℝ) ^ 2 / (2 * (k : ℝ) ^ 2)) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hmk' : (m : ℝ) < k := by exact_mod_cast hmk
  have hk : (0 : ℝ) < k := lt_trans hm' hmk'
  have hl := EuclideanGeometry.law_cos (U + ((k : ℝ) ^ 2) • e) U (U + (((k : ℝ) ^ 2 - (m : ℝ) ^ 2)) • j0)
  unfold cornerAngle at hang
  rw [hang, cos_alphaT_general m k hm hmk] at hl
  have d1 : dist (U + ((k : ℝ) ^ 2) • e) U = (k : ℝ) ^ 2 * ‖e‖ := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have d2 : dist (U + (((k : ℝ) ^ 2 - (m : ℝ) ^ 2)) • j0) U = ((k : ℝ) ^ 2 - (m : ℝ) ^ 2) * ‖j0‖ := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (by nlinarith)]
  rw [d1, d2] at hl
  rw [pow_two]; linarith [hl]

theorem dists_tile1 (k m : ℕ) (U e j0 : Plane) (hm : 1 ≤ m) (hmk : m < k) :
    dist U (U + ((k : ℝ) ^ 2) • e) = (k : ℝ) ^ 2 * ‖e‖ ∧ dist U (U + (((k : ℝ) ^ 2 - (m : ℝ) ^ 2)) • j0) = ((k : ℝ) ^ 2 - (m : ℝ) ^ 2) * ‖j0‖ := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hmk' : (m : ℝ) < k := by exact_mod_cast hmk
  have hk : (0 : ℝ) < k := lt_trans hm' hmk'
  constructor
  · rw [dist_comm, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
  · rw [dist_comm, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (by nlinarith)]


theorem norm_e_of_tile1 {N : ℕ} (D : CongruentDissection N) (k m : ℕ) (hm : 1 ≤ m) (hmk : m < k) (U e j0 : Plane)
    (hS : Erdos634.Draft.FDBBaseBetaE1.HasSides D.model ((m : ℝ) * k) ((k : ℝ) ^ 2 - (m : ℝ) ^ 2) ((k : ℝ) ^ 2))
    (hj : ‖j0‖ = 1) (h : Tile1 D (alphaT m k) ((k : ℝ) ^ 2) ((k : ℝ) ^ 2 - (m : ℝ) ^ 2) U e j0) : ‖e‖ = 1 := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hmk' : (m : ℝ) < k := by exact_mod_cast hmk
  have hk : (0 : ℝ) < k := lt_trans hm' hmk'
  obtain ⟨t, k0, m0, j0', h1, h2, h3, hk0, hm0, hj0, hang⟩ := tile1_corner D _ _ _ U e j0 h
  have hlaw := tile1_law k m hm hmk U e j0 hang
  obtain ⟨D1, D2⟩ := dists_tile1 k m U e j0 hm hmk
  rw [hj, mul_one] at D2 hlaw
  have hperm := tile_sides_perm D t _ _ _ hS k0 m0 j0' h1 h2 h3 ((k : ℝ) ^ 2 * ‖e‖) ((k : ℝ) ^ 2 - (m : ℝ) ^ 2)
    (dist (U + ((k : ℝ) ^ 2) • e) (U + (((k : ℝ) ^ 2 - (m : ℝ) ^ 2)) • j0))
    (by rw [hk0, hm0]; exact D1.symm) (by rw [hk0, hj0]; exact D2.symm) (by rw [hm0, hj0])
  have hc0 : (k : ℝ) ^ 2 ≠ 0 := by positivity
  have key : ∀ x : ℝ, (k : ℝ) ^ 2 * ‖e‖ = (k : ℝ) ^ 2 → ‖e‖ = 1 := fun x hx => by
    have := mul_left_cancel₀ hc0 (hx.trans (mul_one _).symm); exact this
  have hbc : (k : ℝ) ^ 2 - (m : ℝ) ^ 2 ≠ (k : ℝ) ^ 2 := by nlinarith
  rcases hperm with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩
  · exact key 0 e1
  · exact absurd e2 hbc
  · exact key 0 e1
  · exact absurd e2 hbc
  · exfalso
    rw [e3] at hlaw; rw [e1] at hlaw
    exact case5_false (k : ℝ) (m : ℝ) hm' hmk' (by nlinarith [hlaw])
  · exfalso
    rw [e3] at hlaw; rw [e1] at hlaw
    exact case6_false (k : ℝ) (m : ℝ) hm' hmk' (by nlinarith [hlaw])

theorem norm_j_of_tile1 {N : ℕ} (D : CongruentDissection N) (k m : ℕ) (hco : Nat.Coprime m k) (hm : 1 ≤ m) (hmk : m < k) (U e j0 : Plane)
    (hS : Erdos634.Draft.FDBBaseBetaE1.HasSides D.model ((m : ℝ) * k) ((k : ℝ) ^ 2 - (m : ℝ) ^ 2) ((k : ℝ) ^ 2))
    (he : ‖e‖ = 1) (h : Tile1 D (alphaT m k) ((k : ℝ) ^ 2) ((k : ℝ) ^ 2 - (m : ℝ) ^ 2) U e j0) : ‖j0‖ = 1 := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hmk' : (m : ℝ) < k := by exact_mod_cast hmk
  have hk : (0 : ℝ) < k := lt_trans hm' hmk'
  obtain ⟨t, k0, m0, j0', h1, h2, h3, hk0, hm0, hj0, hang⟩ := tile1_corner D _ _ _ U e j0 h
  have hlaw := tile1_law k m hm hmk U e j0 hang
  obtain ⟨D1, D2⟩ := dists_tile1 k m U e j0 hm hmk
  rw [he, mul_one] at D1 hlaw
  have hperm := tile_sides_perm D t _ _ _ hS k0 m0 j0' h1 h2 h3 ((k : ℝ) ^ 2)
    (((k : ℝ) ^ 2 - (m : ℝ) ^ 2) * ‖j0‖)
    (dist (U + ((k : ℝ) ^ 2) • e) (U + (((k : ℝ) ^ 2 - (m : ℝ) ^ 2)) • j0))
    (by rw [hk0, hm0]; exact D1.symm) (by rw [hk0, hj0]; exact D2.symm) (by rw [hm0, hj0])
  have hb0 : (k : ℝ) ^ 2 - (m : ℝ) ^ 2 ≠ 0 := by nlinarith
  have key : ((k : ℝ) ^ 2 - (m : ℝ) ^ 2) * ‖j0‖ = (k : ℝ) ^ 2 - (m : ℝ) ^ 2 → ‖j0‖ = 1 := fun hx =>
    mul_left_cancel₀ hb0 (hx.trans (mul_one _).symm)
  have hbc : (k : ℝ) ^ 2 - (m : ℝ) ^ 2 ≠ (k : ℝ) ^ 2 := by nlinarith
  have hac : (m : ℝ) * k ≠ (k : ℝ) ^ 2 := by nlinarith
  have hg := nat_golden m k hco hm hmk
  have hgR : (m : ℝ) * m + m * k ≠ k * k := by exact_mod_cast hg
  rcases hperm with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩
  · exact key e2
  · exact absurd e1.symm hbc
  · exfalso
    rw [e3] at hlaw; rw [e2] at hlaw
    exact case3j_false (k : ℝ) (m : ℝ) hm' hmk' hgR (by nlinarith [hlaw])
  · exact absurd e1.symm hac
  · exact absurd e1.symm hbc
  · exact absurd e1.symm hac

/-- the mirror assignment `(d1, d2, d3) = (b, c, a)` satisfies the law of cosines with `cos alpha`: `Tile1` alone does NOT pin the norms (`||e|| = b/c`, `||j0|| = c/b` is numerically consistent) -/
theorem mirror_assignment_law (K M : ℝ) (hK : 0 < K) :
    (K * M) ^ 2 = (K ^ 2 - M ^ 2) ^ 2 + (K ^ 2) ^ 2 - 2 * (K ^ 2 - M ^ 2) * K ^ 2 * (1 - M ^ 2 / (2 * K ^ 2)) := by
  field_simp; ring

def PrintedL33_noNormE : Prop :=
  ∀ (N : ℕ) (D : CongruentDissection N) (k m : ℕ) (U e j0 : Plane) (n : ℕ),
    1 ≤ m → m < k → Nat.Coprime m k →
    Erdos634.Draft.FDBBaseBetaE1.HasSides D.model ((m : ℝ) * k) ((k : ℝ) ^ 2 - (m : ℝ) ^ 2) ((k : ℝ) ^ 2) →
    (∀ t (i : Fin 3), (D.tile t).pts i ∈ Set.range D.target.pts → (D.tile t).localAngle ((D.tile t).pts i) ≠ gammaT m k) →
    ‖j0‖ = 1 →
    (∀ y ∈ D.target.carrier, 0 ≤ cross e (y - U)) → 1 ≤ n →
    CRun D ((k : ℝ) ^ 2) U e n → n < k →
    StoppedAt D (gammaT m k) (U + ((n : ℝ) * (k : ℝ) ^ 2) • e) e →
    Tile1 D (alphaT m k) ((k : ℝ) ^ 2) ((k : ℝ) ^ 2 - (m : ℝ) ^ 2) U e j0 →
    ∀ (t0 : Fin N) (X Y : Plane) (d : ℝ), 0 < d →
      HasV D t0 U X Y → X = U + d • j0 → 0 < cross j0 (Y - U) →
      (dist X U = (m : ℝ) * k ∨ dist X U = (k : ℝ) ^ 2) → False

/-- **Printed Lemma 33 without `||e|| = 1` and without `alpha` irrational** (`||e|| = 1` follows from `Tile1`, `HasSides` and `||j0|| = 1`). -/
theorem printedL33_noNormE : PrintedL33_noNormE := by
  intro N D k m U e j0 n hm1 hmk hco hS hnoG hj hside hn1 hrun hnk hstop ht1
  exact Erdos634.Draft.BRPFW4S7R.printedL33_noIrr N D k m U e j0 n hm1 hmk hco hS hnoG (norm_e_of_tile1 D k m hm1 hmk U e j0 hS hj ht1) hj hside hn1 hrun hnk hstop ht1

def PrintedL33_noNormJ : Prop :=
  ∀ (N : ℕ) (D : CongruentDissection N) (k m : ℕ) (U e j0 : Plane) (n : ℕ),
    1 ≤ m → m < k → Nat.Coprime m k →
    Erdos634.Draft.FDBBaseBetaE1.HasSides D.model ((m : ℝ) * k) ((k : ℝ) ^ 2 - (m : ℝ) ^ 2) ((k : ℝ) ^ 2) →
    (∀ t (i : Fin 3), (D.tile t).pts i ∈ Set.range D.target.pts → (D.tile t).localAngle ((D.tile t).pts i) ≠ gammaT m k) →
    ‖e‖ = 1 →
    (∀ y ∈ D.target.carrier, 0 ≤ cross e (y - U)) → 1 ≤ n →
    CRun D ((k : ℝ) ^ 2) U e n → n < k →
    StoppedAt D (gammaT m k) (U + ((n : ℝ) * (k : ℝ) ^ 2) • e) e →
    Tile1 D (alphaT m k) ((k : ℝ) ^ 2) ((k : ℝ) ^ 2 - (m : ℝ) ^ 2) U e j0 →
    ∀ (t0 : Fin N) (X Y : Plane) (d : ℝ), 0 < d →
      HasV D t0 U X Y → X = U + d • j0 → 0 < cross j0 (Y - U) →
      (dist X U = (m : ℝ) * k ∨ dist X U = (k : ℝ) ^ 2) → False

theorem printedL33_noNormJ : PrintedL33_noNormJ := by
  intro N D k m U e j0 n hm1 hmk hco hS hnoG he hside hn1 hrun hnk hstop ht1
  exact Erdos634.Draft.BRPFW4S7R.printedL33_noIrr N D k m U e j0 n hm1 hmk hco hS hnoG he (norm_j_of_tile1 D k m hco hm1 hmk U e j0 hS he ht1) hside hn1 hrun hnk hstop ht1

def PrintedL32_noNormE : Prop :=
  ∀ (N : ℕ) (D : CongruentDissection N) (k m : ℕ) (U e j0 : Plane) (n s r : ℕ),
    1 ≤ m → m < k → Nat.Coprime m k →
    Erdos634.Draft.FDBBaseBetaE1.HasSides D.model ((m : ℝ) * k) ((k : ℝ) ^ 2 - (m : ℝ) ^ 2) ((k : ℝ) ^ 2) →
    (∀ t (i : Fin 3), (D.tile t).pts i ∈ Set.range D.target.pts → (D.tile t).localAngle ((D.tile t).pts i) ≠ gammaT m k) →
    ‖j0‖ = 1 →
    (∀ y ∈ D.target.carrier, 0 ≤ cross e (y - U)) → 1 ≤ n →
    CRun D ((k : ℝ) ^ 2) U e n → n < k →
    StoppedAt D (gammaT m k) (U + ((n : ℝ) * (k : ℝ) ^ 2) • e) e →
    Tile1 D (alphaT m k) ((k : ℝ) ^ 2) ((k : ℝ) ^ 2 - (m : ℝ) ^ 2) U e j0 →
    s ≤ n →
    ¬ (Trap D U e j0 ((k : ℝ) ^ 2) ((k : ℝ) ^ 2 - (m : ℝ) ^ 2) s r ∧
       ∃ i0 : ℕ, i0 < s - r ∧ EastB D U e j0 ((k : ℝ) ^ 2) ((k : ℝ) ^ 2 - (m : ℝ) ^ 2) r i0)

theorem printedL32_noNormE : PrintedL32_noNormE := by
  intro N D k m U e j0 n s r hm1 hmk hco hS hnoG hj hside hn1 hrun hnk hstop ht1 hsn
  exact Erdos634.Draft.BRPFW4S7O.printedL32_noIrrRS1 N D k m U e j0 n s r hm1 hmk hco hS hnoG
    (norm_e_of_tile1 D k m hm1 hmk U e j0 hS hj ht1) hj hside hn1 hrun hnk hstop ht1 hsn

def PrintedL32_noNormJ : Prop :=
  ∀ (N : ℕ) (D : CongruentDissection N) (k m : ℕ) (U e j0 : Plane) (n s r : ℕ),
    1 ≤ m → m < k → Nat.Coprime m k →
    Erdos634.Draft.FDBBaseBetaE1.HasSides D.model ((m : ℝ) * k) ((k : ℝ) ^ 2 - (m : ℝ) ^ 2) ((k : ℝ) ^ 2) →
    (∀ t (i : Fin 3), (D.tile t).pts i ∈ Set.range D.target.pts → (D.tile t).localAngle ((D.tile t).pts i) ≠ gammaT m k) →
    ‖e‖ = 1 →
    (∀ y ∈ D.target.carrier, 0 ≤ cross e (y - U)) → 1 ≤ n →
    CRun D ((k : ℝ) ^ 2) U e n → n < k →
    StoppedAt D (gammaT m k) (U + ((n : ℝ) * (k : ℝ) ^ 2) • e) e →
    Tile1 D (alphaT m k) ((k : ℝ) ^ 2) ((k : ℝ) ^ 2 - (m : ℝ) ^ 2) U e j0 →
    s ≤ n →
    ¬ (Trap D U e j0 ((k : ℝ) ^ 2) ((k : ℝ) ^ 2 - (m : ℝ) ^ 2) s r ∧
       ∃ i0 : ℕ, i0 < s - r ∧ EastB D U e j0 ((k : ℝ) ^ 2) ((k : ℝ) ^ 2 - (m : ℝ) ^ 2) r i0)

theorem printedL32_noNormJ : PrintedL32_noNormJ := by
  intro N D k m U e j0 n s r hm1 hmk hco hS hnoG he hside hn1 hrun hnk hstop ht1 hsn
  exact Erdos634.Draft.BRPFW4S7O.printedL32_noIrrRS1 N D k m U e j0 n s r hm1 hmk hco hS hnoG he
    (norm_j_of_tile1 D k m hco hm1 hmk U e j0 hS he ht1) hside hn1 hrun hnk hstop ht1 hsn

end Erdos634.Draft.BRPFW4S7N

#print axioms Erdos634.Draft.BRPFW4S7N.norm_e_of_tile1
#print axioms Erdos634.Draft.BRPFW4S7N.norm_j_of_tile1
#print axioms Erdos634.Draft.BRPFW4S7N.printedL33_noNormE
#print axioms Erdos634.Draft.BRPFW4S7N.printedL33_noNormJ
#print axioms Erdos634.Draft.BRPFW4S7N.printedL32_noNormE
#print axioms Erdos634.Draft.BRPFW4S7N.printedL32_noNormJ
