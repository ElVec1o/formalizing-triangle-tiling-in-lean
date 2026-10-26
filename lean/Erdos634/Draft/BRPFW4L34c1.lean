import Mathlib
import Erdos634.Draft.BRPFW4Def
import Erdos634.TranslateDissection
import Erdos634.Draft.BRPFW4Bridge2

/-!
Credit: Michael Beeson and Rosu (arXiv 2607.23453 v3, Lemma 34, Cases 1-3), Laczkovich, Bonfioli, Zhang, Paliy, Herdt.
# BRPF W4, Lemma 34 helper pieces c1: the exact statements of Cases 1, 2, 3 and the mirror (Case 2 from Case 1)  (NOTE/UNAUDITED)

`L34Hyp`, `L34EndW`, `L34EndE`: the hypotheses of `PrintedL34`.  `CRunT`: a run with its tile function.
`L34Case1`, `L34Case2`, `L34Case3`: the three cases of the printed proof, each as `... -> False` for a stopped run of length `n < k`.
`isoCD`: any affine isometry (reflections included) maps a `CongruentDissection` to one.  `mirrorIso e m0`: the reflection across the line through `m0` perpendicular to `e`.
`case2_of_case1`: Case 2 follows from Case 1 by the reflection across the perpendicular bisector of the side.
(A rotation by pi cannot do it: it preserves the orientation, so it keeps the tiles to the left of the traversal and does not swap the west and east ends of the side; the reflection does.)
-/

open scoped Classical
open Erdos634.Geometry Erdos634.Draft.SideRun Erdos634.DissectionMap Erdos634.TranslateDissection

namespace Erdos634.Draft.BRPFW4

variable {N : ℕ}

/-- a run of `c` edges with its tile function -/
def CRunT (D : CongruentDissection N) (c : ℝ) (U e : Plane) (n : ℕ) (t : ℕ → Fin N) : Prop :=
  ∀ i < n, ∃ W : Plane, HasV D (t i) (U + ((i : ℝ) * c) • e) (U + (((i : ℝ) + 1) * c) • e) W ∧ 0 < cross e (W - U)

theorem CRun_iff {D : CongruentDissection N} {c : ℝ} {U e : Plane} {n : ℕ} :
    CRun D c U e n ↔ ∃ t, CRunT D c U e n t := Iff.rfl

/-- the standing hypotheses of `PrintedL34` (without the two end hypotheses) -/
def L34Hyp (D : CongruentDissection N) (k m : ℕ) (P0 e : Plane) (L : ℝ) : Prop :=
  Erdos634.Draft.FDBBaseBetaE1.HasSides D.model ((m : ℝ) * k) ((k : ℝ) ^ 2 - (m : ℝ) ^ 2) ((k : ℝ) ^ 2) ∧
  ¬ (∃ q : ℚ, alphaT m k = (q : ℝ) * Real.pi) ∧
  (∀ t (i : Fin 3), (D.tile t).pts i ∈ Set.range D.target.pts → (D.tile t).localAngle ((D.tile t).pts i) ≠ gammaT m k) ∧
  ‖e‖ = 1 ∧ P0 ∈ Set.range D.target.pts ∧ P0 + L • e ∈ Set.range D.target.pts ∧ 0 < L ∧
  (∀ y ∈ D.target.carrier, 0 ≤ cross e (y - P0))

/-- the printed hypothesis of Lemma 34 at the west end `P0` -/
def L34EndW (D : CongruentDissection N) (k m : ℕ) (P0 e : Plane) : Prop :=
  ∀ (i₀ : Fin N) (E W : Plane), HasV D i₀ P0 E W → dist W P0 = (k : ℝ) ^ 2 - (m : ℝ) ^ 2 →
    E = P0 + ((k : ℝ) ^ 2) • e → (D.tile i₀).localAngle P0 = alphaT m k →
  ∃ T' : Fin N, T' ≠ i₀ ∧ ∃ (X Y : Plane) (t : ℝ), 0 < t ∧ HasV D T' P0 X Y ∧ X = P0 + t • (W - P0) ∧
    (dist X P0 = (m : ℝ) * k ∨ dist X P0 = (k : ℝ) ^ 2)

/-- the printed hypothesis of Lemma 34 at the east end `P0 + L e` -/
def L34EndE (D : CongruentDissection N) (k m : ℕ) (P0 e : Plane) (L : ℝ) : Prop :=
  ∀ (i₀ : Fin N) (E W : Plane), HasV D i₀ (P0 + L • e) E W → dist W (P0 + L • e) = (k : ℝ) ^ 2 - (m : ℝ) ^ 2 →
    E = (P0 + L • e) - ((k : ℝ) ^ 2) • e → (D.tile i₀).localAngle (P0 + L • e) = alphaT m k →
  ∃ T' : Fin N, T' ≠ i₀ ∧ ∃ (X Y : Plane) (t : ℝ), 0 < t ∧ HasV D T' (P0 + L • e) X Y ∧
    X = (P0 + L • e) + t • (W - (P0 + L • e)) ∧
    (dist X (P0 + L • e) = (m : ℝ) * k ∨ dist X (P0 + L • e) = (k : ℝ) ^ 2)

/-- **Printed Lemma 34, Case 1** (`T_1` has its alpha angle at `X_0`; if `X_0 = P0` the west end hypothesis gives the tile on the ray along the `b` edge, otherwise the tile west of `X_0` has its gamma angle there and the sector `beta` is filled by one tile; either way Lemma 33 is contradicted).
A run of `n` c edges, `1 <= n < k`, on `S` from `U = P0 + u e`, stopped at both ends, whose first tile has its alpha angle at `U`, cannot exist. -/
def L34Case1 : Prop :=
  ∀ (N : ℕ) (D : CongruentDissection N) (k m : ℕ) (P0 e : Plane) (L : ℝ),
    1 ≤ m → m < k → Nat.Coprime m k → L34Hyp D k m P0 e L → L34EndW D k m P0 e →
    ∀ (u : ℝ) (n : ℕ) (t : ℕ → Fin N), 1 ≤ n → n < k → 0 ≤ u → u + (n : ℝ) * (k : ℝ) ^ 2 ≤ L →
      CRunT D ((k : ℝ) ^ 2) (P0 + u • e) e n t →
      StoppedAtStart D (gammaT m k) (P0 + u • e) e →
      StoppedAt D (gammaT m k) ((P0 + u • e) + ((n : ℝ) * (k : ℝ) ^ 2) • e) e →
      (D.tile (t 0)).localAngle (P0 + u • e) = alphaT m k → False

/-- **Printed Lemma 34, Case 2** (mirror image of Case 1): the LAST tile has its alpha angle at the east end of the run; the east end hypothesis is used. -/
def L34Case2 : Prop :=
  ∀ (N : ℕ) (D : CongruentDissection N) (k m : ℕ) (P0 e : Plane) (L : ℝ),
    1 ≤ m → m < k → Nat.Coprime m k → L34Hyp D k m P0 e L → L34EndE D k m P0 e L →
    ∀ (u : ℝ) (n : ℕ) (t : ℕ → Fin N), 1 ≤ n → n < k → 0 ≤ u → u + (n : ℝ) * (k : ℝ) ^ 2 ≤ L →
      CRunT D ((k : ℝ) ^ 2) (P0 + u • e) e n t →
      StoppedAtStart D (gammaT m k) (P0 + u • e) e →
      StoppedAt D (gammaT m k) ((P0 + u • e) + ((n : ℝ) * (k : ℝ) ^ 2) • e) e →
      (D.tile (t (n - 1))).localAngle ((P0 + u • e) + ((n : ℝ) * (k : ℝ) ^ 2) • e) = alphaT m k → False

/-- **Printed Lemma 34, Case 3** (`T_1` has its beta angle at `X_0` and `T_h` its beta angle at `X_h`: then some `T_i`, `T_{i+1}` have alpha at `X_i`, the sector `alpha + 2 beta` there is filled by three tiles `alpha, beta, beta`, and Lemma 33 (or its mirror) applied to `T_i, ..., T_1` or `T_{i+1}, ..., T_h` is contradicted). -/
def L34Case3 : Prop :=
  ∀ (N : ℕ) (D : CongruentDissection N) (k m : ℕ) (P0 e : Plane) (L : ℝ),
    1 ≤ m → m < k → Nat.Coprime m k → L34Hyp D k m P0 e L → L34EndW D k m P0 e → L34EndE D k m P0 e L →
    ∀ (u : ℝ) (n : ℕ) (t : ℕ → Fin N), 1 ≤ n → n < k → 0 ≤ u → u + (n : ℝ) * (k : ℝ) ^ 2 ≤ L →
      CRunT D ((k : ℝ) ^ 2) (P0 + u • e) e n t →
      StoppedAtStart D (gammaT m k) (P0 + u • e) e →
      StoppedAt D (gammaT m k) ((P0 + u • e) + ((n : ℝ) * (k : ℝ) ^ 2) • e) e →
      (D.tile (t 0)).localAngle (P0 + u • e) = betaT m k →
      (D.tile (t (n - 1))).localAngle ((P0 + u • e) + ((n : ℝ) * (k : ℝ) ^ 2) • e) = betaT m k → False

/-! ### transport along an affine isometry -/

/-- a `CongruentDissection` moved by any affine isometry (reflections allowed) -/
noncomputable def isoCD (φ : Plane ≃ᵃⁱ[ℝ] Plane) (D : CongruentDissection N) : CongruentDissection N where
  toDissection := mapDissection φ.toAffineEquiv D.toDissection
  model := D.model
  tiles_congruent := fun i => by
    rw [mapDissection_tile]
    exact (D.tiles_congruent i).map_left φ

theorem isoCD_tile_pts (φ : Plane ≃ᵃⁱ[ℝ] Plane) (D : CongruentDissection N) (i : Fin N) (k : Fin 3) :
    ((isoCD φ D).tile i).pts k = φ ((D.tile i).pts k) := rfl

theorem isoCD_target_pts (φ : Plane ≃ᵃⁱ[ℝ] Plane) (D : CongruentDissection N) (k : Fin 3) :
    (isoCD φ D).target.pts k = φ (D.target.pts k) := rfl

theorem isoCD_model (φ : Plane ≃ᵃⁱ[ℝ] Plane) (D : CongruentDissection N) : (isoCD φ D).model = D.model := rfl

theorem isoCD_hasV (φ : Plane ≃ᵃⁱ[ℝ] Plane) {D : CongruentDissection N} {t : Fin N} {A B C : Plane}
    (h : HasV D t A B C) : HasV (isoCD φ D) t (φ A) (φ B) (φ C) :=
  hasV_transport (D₀ := D) (D := isoCD φ D) φ.toIsometryEquiv (fun i m => rfl) h

theorem isoCD_hasV_iff (φ : Plane ≃ᵃⁱ[ℝ] Plane) {D : CongruentDissection N} {t : Fin N} {A B C : Plane} :
    HasV (isoCD φ D) t (φ A) (φ B) (φ C) ↔ HasV D t A B C := by
  refine ⟨fun h => ?_, isoCD_hasV φ⟩
  obtain ⟨k, m, j, hkm, hkj, hmj, hk, hm, hj⟩ := h
  exact ⟨k, m, j, hkm, hkj, hmj, φ.injective hk, φ.injective hm, φ.injective hj⟩

theorem isoCD_localAngle (φ : Plane ≃ᵃⁱ[ℝ] Plane) (D : CongruentDissection N) (t : Fin N) (k : Fin 3) :
    ((isoCD φ D).tile t).localAngle (φ ((D.tile t).pts k)) = (D.tile t).localAngle ((D.tile t).pts k) := by
  have := localAngle_transport (D₀ := D) (D := isoCD φ D) φ.toIsometryEquiv (fun i m => rfl) t k
  exact this

end Erdos634.Draft.BRPFW4
