import Mathlib
import Erdos634.Draft.SideRunTools
import Erdos634.BaseBetaTargetCoord
import Erdos634.Draft.FDBBaseBetaE1

/-!
# BRPF W4, session S1 (module C0): the PRINTED statements of Beeson-Rosu Definition 11.1 and Lemmas 32, 33, 34 for the paper's own tile

NOTE, UNAUDITED.  Credit: Michael Beeson and Rosu (arXiv 2607.23453 v3, Section 11: Definition 11.1, Lemmas 30, 32, 33, 34), Laczkovich, Bonfioli, Zhang, Paliy, Herdt.
Formalization debt, not progress on the /goal outcomes.  STATEMENTS ONLY in this module (the proofs are sessions S2-S7 of `internal working notes`).

Tile: `(a, b, c) = (k m, k^2 - m^2, k^2)`, `0 < m < k`, `gcd (m, k) = 1`, angles `alpha, beta, gamma` opposite `a, b, c`, `3 alpha + 2 beta = pi`, `gamma = 2 alpha + beta > pi/2`
(`alpha := modelAlpha m k`, `beta := modelBeta m k`).  NOT the `gamma = 2 alpha` tile of `ThmDL32`/`ThmDStep33`.

Statement-match table (printed phrase -> Lean):
* "a run of c edges of length n on S": `CRun D c U e n`: tiles `t i` (`i < n`), the `c` edge of the `i`-th tile joins `X i = U + i c e` and `X (i+1)`, third vertex north of `S` (`0 < cross e (W - U)`).  NOT assumed one orientation.
* "stopped at V": `StoppedAt`: `V` is a vertex of `T`, or the tile on `S` beyond `V` (an edge from `V` along `e`) has its `gamma` angle at `V`.  Same at `U` (`StoppedAtStart`, edge ending at `U`).
* "T_1 has its alpha angle at U, b side on UW": `Tile1 D c b U e j0`: first tile has vertices `U`, `U + c e`, `U + b j0` (`j0` the unit vector of `UW`, north: `0 < cross e j0`) and `localAngle U = alpha`.
* Lemma 33 "on the opposite side of the line UW from T_1": `0 < cross j0 (Y - U)` for the third vertex `Y` of `T_0` (T_1's third vertex has `cross j0 (c e) < 0`).
* `x(i,j) = U + i c e + j b j0`, `Delta_{i,j}` = tile with vertices `x(i,j), x(i+1,j), x(i,j+1)`; `nabla_{i,j}` = tile with vertices `x(i+1,j), x(i,j+1), x(i+1,j+1)`; `Trap s r` = `T(s,r) occurs`.
* "(ii) a tile north of `l_r` has a vertex at `x(i0,r)` and its `b` edge on `l_r` running east": `EastB`.
* standing assumption: `hnoG` no tile has its `gamma` angle at a vertex of `T`; `alpha/pi` irrational (v3).
-/

open scoped Classical
open Erdos634.Geometry Erdos634.Draft.SideRun Erdos634.BaseBetaTargetCoord

namespace Erdos634.Draft.BRPFW4

variable {N : ℕ}

/-- tile angles of the paper's tile -/
noncomputable def alphaT (m k : ℕ) : ℝ := modelAlpha (m : ℝ) (k : ℝ)
noncomputable def betaT (m k : ℕ) : ℝ := modelBeta (m : ℝ) (k : ℝ)
noncomputable def gammaT (m k : ℕ) : ℝ := Real.pi - alphaT m k - betaT m k

/-- the unit-direction lattice point `x(i,j) = U + i c e + j b j0` -/
def xl (U e j0 : Plane) (c b : ℝ) (i j : ℝ) : Plane := U + (i * c) • e + (j * b) • j0

/-- a run of `n` `c` edges on a side through `U` with unit direction `e`, tiles north of the side, orientations arbitrary -/
def CRun (D : CongruentDissection N) (c : ℝ) (U e : Plane) (n : ℕ) : Prop :=
  ∃ t : ℕ → Fin N, ∀ i < n, ∃ W : Plane,
    HasV D (t i) (U + ((i : ℝ) * c) • e) (U + (((i : ℝ) + 1) * c) • e) W ∧ 0 < cross e (W - U)

/-- `V` is a stop of the run at the far end: a vertex of `T`, or the tile on the side beyond `V` has its `gamma` angle at `V` -/
def StoppedAt (D : CongruentDissection N) (γ : ℝ) (V e : Plane) : Prop :=
  V ∈ Set.range D.target.pts ∨ ∃ (t' : Fin N) (δ : ℝ) (W : Plane), 0 < δ ∧ HasV D t' V (V + δ • e) W ∧
    (D.tile t').localAngle V = γ

/-- the same at the near end `U` (the tile on the side before `U` has an edge ending at `U`) -/
def StoppedAtStart (D : CongruentDissection N) (γ : ℝ) (U e : Plane) : Prop :=
  U ∈ Set.range D.target.pts ∨ ∃ (t' : Fin N) (δ : ℝ) (W : Plane), 0 < δ ∧ HasV D t' U (U - δ • e) W ∧
    (D.tile t').localAngle U = γ

/-- the first tile of the run has alpha at `U`, `c` edge along `e`, `b` edge along `j0` -/
def Tile1 (D : CongruentDissection N) (α c b : ℝ) (U e j0 : Plane) : Prop :=
  0 < cross e j0 ∧ ∃ t : Fin N, HasV D t U (U + c • e) (U + b • j0) ∧ (D.tile t).localAngle U = α

/-- `Delta_{i,j}` is a tile -/
def DeltaT (D : CongruentDissection N) (U e j0 : Plane) (c b : ℝ) (i j : ℕ) : Prop :=
  ∃ t : Fin N, HasV D t (xl U e j0 c b i j) (xl U e j0 c b (i + 1) j) (xl U e j0 c b i (j + 1))

/-- `nabla_{i,j}` is a tile -/
def NablaT (D : CongruentDissection N) (U e j0 : Plane) (c b : ℝ) (i j : ℕ) : Prop :=
  ∃ t : Fin N, HasV D t (xl U e j0 c b (i + 1) j) (xl U e j0 c b i (j + 1)) (xl U e j0 c b (i + 1) (j + 1))

/-- `T(s,r) occurs` (printed Definition 11.1) -/
def Trap (D : CongruentDissection N) (U e j0 : Plane) (c b : ℝ) (s r : ℕ) : Prop :=
  (∀ i j : ℕ, j < r → i + j + 1 ≤ s → DeltaT D U e j0 c b i j) ∧
  (∀ i j : ℕ, j < r → i + j + 2 ≤ s → NablaT D U e j0 c b i j)

/-- printed (ii) of Lemma 32: a tile north of `l_r` has a vertex at `x(i0,r)` and its `b` edge on `l_r` running east from it -/
def EastB (D : CongruentDissection N) (U e j0 : Plane) (c b : ℝ) (r i0 : ℕ) : Prop :=
  ∃ (t : Fin N) (Y : Plane), HasV D t (xl U e j0 c b i0 r) (xl U e j0 c b i0 r + b • e) Y ∧
    cross e (Y - xl U e j0 c b i0 r) > 0

/-- **Printed Lemma 32 (trapezoid lemma)** (the hypotheses `S` is a side of `T` (the target lies in `0 <= cross e (y - U)`) and `n >= 1` are implicit in the print, added 2026-10-26): run of `n < k` `c` edges on `S` through `U`, direction `e`, stopped at `V = U + n c e`, `T_1` with alpha at `U`; `1 <= r < s <= n`; then
`T(s,r)` occurring and (ii) cannot both hold.  Standing assumptions: tile `(km, k^2-m^2, k^2)`, `alpha` irrational, no tile has `gamma` at a vertex of `T`. -/
def PrintedL32 : Prop :=
  ∀ (N : ℕ) (D : CongruentDissection N) (k m : ℕ) (U e j0 : Plane) (n s r : ℕ),
    1 ≤ m → m < k → Nat.Coprime m k →
    Erdos634.Draft.FDBBaseBetaE1.HasSides D.model ((m : ℝ) * k) ((k : ℝ) ^ 2 - (m : ℝ) ^ 2) ((k : ℝ) ^ 2) →
    ¬ (∃ q : ℚ, alphaT m k = (q : ℝ) * Real.pi) →
    (∀ t (i : Fin 3), (D.tile t).pts i ∈ Set.range D.target.pts → (D.tile t).localAngle ((D.tile t).pts i) ≠ gammaT m k) →
    ‖e‖ = 1 → ‖j0‖ = 1 →
    (∀ y ∈ D.target.carrier, 0 ≤ cross e (y - U)) → 1 ≤ n →
    CRun D ((k : ℝ) ^ 2) U e n → n < k →
    StoppedAt D (gammaT m k) (U + ((n : ℝ) * (k : ℝ) ^ 2) • e) e →
    Tile1 D (alphaT m k) ((k : ℝ) ^ 2) ((k : ℝ) ^ 2 - (m : ℝ) ^ 2) U e j0 →
    1 ≤ r → r < s → s ≤ n →
    ¬ (Trap D U e j0 ((k : ℝ) ^ 2) ((k : ℝ) ^ 2 - (m : ℝ) ^ 2) s r ∧
       ∃ i0 : ℕ, i0 < s - r ∧ EastB D U e j0 ((k : ℝ) ^ 2) ((k : ℝ) ^ 2 - (m : ℝ) ^ 2) r i0)

/-- **Printed Lemma 33 (how not to start a run)**: same hypotheses; no tile with a vertex at `U`, on the other side of the line `UW` from `T_1`, has its `a` edge or its `c` edge on the ray `UW`. -/
def PrintedL33 : Prop :=
  ∀ (N : ℕ) (D : CongruentDissection N) (k m : ℕ) (U e j0 : Plane) (n : ℕ),
    1 ≤ m → m < k → Nat.Coprime m k →
    Erdos634.Draft.FDBBaseBetaE1.HasSides D.model ((m : ℝ) * k) ((k : ℝ) ^ 2 - (m : ℝ) ^ 2) ((k : ℝ) ^ 2) →
    ¬ (∃ q : ℚ, alphaT m k = (q : ℝ) * Real.pi) →
    (∀ t (i : Fin 3), (D.tile t).pts i ∈ Set.range D.target.pts → (D.tile t).localAngle ((D.tile t).pts i) ≠ gammaT m k) →
    ‖e‖ = 1 → ‖j0‖ = 1 →
    (∀ y ∈ D.target.carrier, 0 ≤ cross e (y - U)) → 1 ≤ n →
    CRun D ((k : ℝ) ^ 2) U e n → n < k →
    StoppedAt D (gammaT m k) (U + ((n : ℝ) * (k : ℝ) ^ 2) • e) e →
    Tile1 D (alphaT m k) ((k : ℝ) ^ 2) ((k : ℝ) ^ 2 - (m : ℝ) ^ 2) U e j0 →
    ∀ (t0 : Fin N) (X Y : Plane) (d : ℝ), 0 < d →
      HasV D t0 U X Y → X = U + d • j0 → 0 < cross j0 (Y - U) →
      (dist X U = (m : ℝ) * k ∨ dist X U = (k : ℝ) ^ 2) → False

/-- **Printed Lemma 34**: `S` a side of `T` (from `P0` in direction `e`, length `L`) such that whenever a tile `R` has its alpha angle at an end `V` of `S` and its `c` edge on `S`, some other
tile has a vertex at `V` and its `a` or `c` edge on the ray from `V` along the `b` edge of `R`.  Then `S` supports a run of at least `k` consecutive `c` edges.  (The end-hypothesis is stated
at BOTH ends, as printed: `P0` and `P0 + L e`; until 2026-10-26 only `P0` was assumed, which made the Lean statement stronger than the print.) -/
def PrintedL34 : Prop :=
  ∀ (N : ℕ) (D : CongruentDissection N) (k m : ℕ) (P0 e : Plane) (L : ℝ),
    1 ≤ m → m < k → Nat.Coprime m k →
    Erdos634.Draft.FDBBaseBetaE1.HasSides D.model ((m : ℝ) * k) ((k : ℝ) ^ 2 - (m : ℝ) ^ 2) ((k : ℝ) ^ 2) →
    ¬ (∃ q : ℚ, alphaT m k = (q : ℝ) * Real.pi) →
    (∀ t (i : Fin 3), (D.tile t).pts i ∈ Set.range D.target.pts → (D.tile t).localAngle ((D.tile t).pts i) ≠ gammaT m k) →
    ‖e‖ = 1 → P0 ∈ Set.range D.target.pts → P0 + L • e ∈ Set.range D.target.pts → 0 < L →
    (∀ y ∈ D.target.carrier, 0 ≤ cross e (y - P0)) →
    (∀ (i₀ : Fin N) (E W : Plane), HasV D i₀ P0 E W → dist W P0 = (k : ℝ) ^ 2 - (m : ℝ) ^ 2 →
        E = P0 + ((k : ℝ) ^ 2) • e → (D.tile i₀).localAngle P0 = alphaT m k →
      ∃ T' : Fin N, T' ≠ i₀ ∧ ∃ (X Y : Plane) (t : ℝ), 0 < t ∧ HasV D T' P0 X Y ∧ X = P0 + t • (W - P0) ∧
        (dist X P0 = (m : ℝ) * k ∨ dist X P0 = (k : ℝ) ^ 2)) →
    (∀ (i₀ : Fin N) (E W : Plane), HasV D i₀ (P0 + L • e) E W → dist W (P0 + L • e) = (k : ℝ) ^ 2 - (m : ℝ) ^ 2 →
        E = (P0 + L • e) - ((k : ℝ) ^ 2) • e → (D.tile i₀).localAngle (P0 + L • e) = alphaT m k →
      ∃ T' : Fin N, T' ≠ i₀ ∧ ∃ (X Y : Plane) (t : ℝ), 0 < t ∧ HasV D T' (P0 + L • e) X Y ∧
        X = (P0 + L • e) + t • (W - (P0 + L • e)) ∧
        (dist X (P0 + L • e) = (m : ℝ) * k ∨ dist X (P0 + L • e) = (k : ℝ) ^ 2)) →
    ∃ (u : ℝ) (n : ℕ), 0 ≤ u ∧ u + (n : ℝ) * (k : ℝ) ^ 2 ≤ L ∧ k ≤ n ∧ CRun D ((k : ℝ) ^ 2) (P0 + u • e) e n

end Erdos634.Draft.BRPFW4
