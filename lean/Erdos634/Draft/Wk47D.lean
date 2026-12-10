import Mathlib
import Erdos634.Draft.Wk47B
import Erdos634.Draft.Wk47C
import Erdos634.Draft.Wk45C

/-!
# Wk47D: corner sum and cotangent of the angle at a convex vertex of a simple loop (2026-11-26)

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  No label is raised by this file.
Credit: Miklos Laczkovich (Combinatorica 10 (1990), Theorem 14, second half), Beeson-Zhang (`scorner_A`, `Wk45C.lcot_polyangle_mem`: the proof of `lcot_loopAngle_mem` is that proof for a `SimpleLoop`).

Atoms (b5) and (c1) of SUBATOM.md.
* `loopAngle P j = cornerAngle (v (j-1)) (v j) (v (j+1))` (for a `ConvPoly` this is `P.angle j`).
* `sAsum_loop` (**the corner-sum theorem for a `SimpleLoop`**, WK45 section 7 (N2)): `D : SimRD N`, `D.region = loopRegion P`, `0 < shoe`, proper corners, `0 < oriP (v (j-1)) (v j) (v (j+1))`:
  the corner angles of the tiles at `v j` add up to `loopAngle P j`.
* `loopAngle_bounds`: `0 < loopAngle < pi` at a proper corner.
* `lcot_loopAngle_mem` (WK45 section 7 (N3)): `cot (loopAngle P j)` lies in any intermediate field containing the vertex coordinates, at a proper corner.
-/

namespace Erdos634.Draft.Wk47D

open scoped Classical Fin.NatCast
open Erdos634.Geometry Erdos634.RegionDissection Erdos634.CertCoord
open Erdos634.Laczkovich.L1990A (lcot)
open Erdos634.Draft.LaczFormal4 Erdos634.Draft.LaczFormal4E
open Erdos634.Draft.Wk25Shoe (shoe)
open Erdos634.Draft.LaczFormal.RG (SimRD sAsum)

/-- the interior angle of the loop at `v j` (the angle between the edges) -/
noncomputable def loopAngle {n : ℕ} [NeZero n] (P : SimpleLoop n) (j : Fin n) : ℝ :=
  cornerAngle (P.v (j - 1)) (P.v j) (P.v (j + 1))

theorem localAngle_triOf {a V b : Plane} (hA : 0 < oriP a V b) :
    (triOf a V b hA).localAngle V = cornerAngle a V b := by
  have h := Tri.localAngle_vertex (triOf a V b hA) 1
  have e : (triOf a V b hA).pts 1 = V := rfl
  rw [e] at h
  rw [h]
  show cornerAngle b V a = cornerAngle a V b
  unfold cornerAngle
  exact EuclideanGeometry.angle_comm _ _ _

theorem sAsum_loop {m N : ℕ} (P : SimpleLoop (m + 3)) (hs : 0 < shoe P.v)
    (hcorner : ∀ i : Fin (m + 3), oriP (P.v (i - 1)) (P.v i) (P.v (i + 1)) ≠ 0)
    (D : SimRD N) (hreg : D.region = loopRegion P) (j : Fin (m + 3))
    (hconv : 0 < oriP (P.v (j - 1)) (P.v j) (P.v (j + 1)))
    (idx : Fin N → Equiv.Perm (Fin 3)) (hidxA : ∀ i v, D.model.angleAt (idx i v) = (D.tile i).angleAt v) :
    sAsum D idx (P.v j) = loopAngle P j := by
  obtain ⟨ρ, hρ, hiff⟩ := Erdos634.Draft.Wk47B.region_local_loop P hs hcorner D.toRegionDissection hreg j hconv
  have h := Erdos634.Draft.Wk47C.scorner_local D (triOf (P.v (j - 1)) (P.v j) (P.v (j + 1)) hconv) hρ hiff idx hidxA
  have e : (triOf (P.v (j - 1)) (P.v j) (P.v (j + 1)) hconv).pts 1 = P.v j := rfl
  rw [e] at h
  rw [h, localAngle_triOf hconv]
  rfl

theorem loopAngle_bounds {n : ℕ} [NeZero n] (P : SimpleLoop n) (j : Fin n)
    (hconv : 0 < oriP (P.v (j - 1)) (P.v j) (P.v (j + 1))) :
    0 < loopAngle P j ∧ loopAngle P j < Real.pi := by
  have h := Erdos634.Laczkovich.L23I.angleAt_mem (triOf (P.v (j - 1)) (P.v j) (P.v (j + 1)) hconv) 1
  have e : loopAngle P j = Erdos634.TilePlacement.angleAt (triOf (P.v (j - 1)) (P.v j) (P.v (j + 1)) hconv) 1 := by
    unfold loopAngle Erdos634.TilePlacement.angleAt
    show cornerAngle _ _ _ = cornerAngle (P.v (j + 1)) (P.v j) (P.v (j - 1))
    unfold cornerAngle
    exact EuclideanGeometry.angle_comm _ _ _
  rw [e]
  exact h

theorem lcot_loopAngle_mem {n : ℕ} [NeZero n] (P : SimpleLoop n) (K : IntermediateField ℚ ℝ) (hK : ∀ i v, P.v i v ∈ K) (i : Fin n)
    (hcc : oriP (P.v (i - 1)) (P.v i) (P.v (i + 1)) ≠ 0) :
    lcot (loopAngle P i) ∈ K := by
  let F : Subfield ℝ := K.toSubfield
  let ψ : F →+* ℝ := F.subtype
  let idx : Fin 3 → Fin n := ![i + 1, i, i - 1]
  let c : Fin 3 → Fin 2 → F := fun k v => ⟨P.v (idx k) v, hK _ _⟩
  have hdψ : ψ (Erdos634.KMoment.detc c) = - oriP (P.v (i - 1)) (P.v i) (P.v (i + 1)) := by
    simp only [Erdos634.KMoment.detc, map_sub, map_mul]
    show (P.v (idx 1) 0 - P.v (idx 0) 0) * (P.v (idx 2) 1 - P.v (idx 0) 1) - (P.v (idx 1) 1 - P.v (idx 0) 1) * (P.v (idx 2) 0 - P.v (idx 0) 0) = _
    simp only [idx]
    unfold oriP
    simp
    ring
  have hd : Erdos634.KMoment.detc c ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hdψ
    exact hcc (by linarith)
  let T : Tri := Erdos634.H1hCT.conjTri ψ c hd
  have hT : ∀ k v, T.pts k v = ψ (c k v) := fun k v => Erdos634.H1hCT.conjTri_pts ψ c hd k v
  have hTp : ∀ k, T.pts k = P.v (idx k) := by
    intro k
    ext v
    exact hT k v
  have hang : loopAngle P i = Erdos634.TilePlacement.angleAt T 1 := by
    unfold loopAngle Erdos634.TilePlacement.angleAt
    have e2 : (1 : Fin 3) + 1 = 2 := rfl
    have e0 : (1 : Fin 3) + 2 = 0 := rfl
    rw [e2, e0, hTp, hTp, hTp]
    rfl
  rw [hang, Erdos634.Laczkovich.L23I.lcot_angleAt_coords ψ T c hT 1]
  have h1 : ψ (Erdos634.Laczkovich.L23I.dotc c 1) ∈ K := (Erdos634.Laczkovich.L23I.dotc c 1).2
  have h2 : ψ (Erdos634.KMoment.detc c) ∈ K := (Erdos634.KMoment.detc c).2
  have h3 : |ψ (Erdos634.KMoment.detc c)| ∈ K := by
    rcases abs_choice (ψ (Erdos634.KMoment.detc c)) with h | h
    · rw [h]; exact h2
    · rw [h]; exact K.neg_mem h2
  exact K.div_mem h1 h3

end Erdos634.Draft.Wk47D

#print axioms Erdos634.Draft.Wk47D.sAsum_loop
#print axioms Erdos634.Draft.Wk47D.loopAngle_bounds
#print axioms Erdos634.Draft.Wk47D.lcot_loopAngle_mem
