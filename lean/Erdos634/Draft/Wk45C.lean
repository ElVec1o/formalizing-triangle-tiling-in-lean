import Mathlib
import Erdos634.Draft.Wk45B
import Erdos634.Draft.LaczFormal23I

/-!
# Wk45C: leaf facts for the geometric half of Laczkovich's Theorem 14 (2026-11-26)

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  No label is raised by this file.
Credit: Miklos Laczkovich (Combinatorica 10 (1990), Theorem 14 and its proof, p. 292-293), Beeson-Zhang (corpus machinery).

* `lcot_lt`, `lcot_inj`: `lcot` is strictly decreasing, hence injective, on `(0, pi)` (`lcot x - lcot y = sin (y - x) / (sin x sin y)`): "an angle in (0, pi) is determined by its cotangent".
* `tile_coords_in_F`: the tile vertices of a tiling of a simple polygon lie in `F` (Theorem 1 of the print, the first step of `Wk44B.thm5`, restated so it can be used outside `thm5`).
* `lcot_polyangle_mem`: for a strictly convex polygon with vertex coordinates in a field `K`, `cot (P.angle i)` lies in `K` (the print: "since `cot delta` is in `F`").
-/

namespace Erdos634.Draft.Wk45C

open scoped Classical Fin.NatCast
open Erdos634.Geometry Erdos634.RegionDissection Erdos634.CertCoord Erdos634.Draft.LaczFormal.Thm21
open Erdos634.Laczkovich.L1990A (lcot)
open Erdos634.Draft.LaczFormal4 Erdos634.Draft.LaczFormal4E
open Erdos634.Draft.Wk25Shoe (shoe)

theorem lcot_sub (x y : ℝ) (hx : Real.sin x ≠ 0) (hy : Real.sin y ≠ 0) :
    lcot x - lcot y = Real.sin (y - x) / (Real.sin x * Real.sin y) := by
  unfold lcot
  rw [Real.sin_sub]
  field_simp

theorem lcot_lt {x y : ℝ} (hx : 0 < x) (hxy : x < y) (hy : y < Real.pi) : lcot y < lcot x := by
  have sx : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx (by linarith)
  have sy : 0 < Real.sin y := Real.sin_pos_of_pos_of_lt_pi (by linarith) hy
  have sd : 0 < Real.sin (y - x) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have := lcot_sub x y sx.ne' sy.ne'
  have h2 : 0 < Real.sin (y - x) / (Real.sin x * Real.sin y) := div_pos sd (mul_pos sx sy)
  linarith

theorem lcot_inj {x y : ℝ} (hx : 0 < x) (hx' : x < Real.pi) (hy : 0 < y) (hy' : y < Real.pi) (h : lcot x = lcot y) : x = y := by
  rcases lt_trichotomy x y with hxy | hxy | hxy
  · have := lcot_lt hx hxy hy'; linarith
  · exact hxy
  · have := lcot_lt hy hxy hx'; linarith

theorem lt_of_lcot_lt {x y : ℝ} (hx : 0 < x) (hx' : x < Real.pi) (hy : 0 < y) (hy' : y < Real.pi) (h : lcot x < lcot y) : y < x := by
  by_contra hh
  push Not at hh
  rcases hh.lt_or_eq with h1 | h1
  · have := lcot_lt hx h1 hy'; linarith
  · rw [h1] at h; exact lt_irrefl _ h

theorem tile_coords_in_F {m N : ℕ} (P : SimpleLoop (m + 3)) (hccw : 0 < shoe P.v)
    (hcorner : ∀ i : Fin (m + 3), oriP (P.v (i - 1)) (P.v i) (P.v (i + 1)) ≠ 0)
    (R : RegionDissection N) (hreg : R.region = loopRegion P)
    (F : Subfield ℝ) (hFv : ∀ i v, P.v i v ∈ F) (hFc : ∀ j k, lcot ((R.tile j).angleAt k) ∈ F) :
    ∀ j k v, (R.tile j).pts k v ∈ F := by
  classical
  have hinj := Erdos634.Draft.Wk41A.inj_of_shoe_pos P hccw
  have h1 := Erdos634.Laczkovich.L1990NC3.laczkovich1990_thm1_simplePolygon R (by omega : 3 ≤ m + 3) P hinj hreg hcorner
  have hle : Erdos634.Laczkovich.L1990NC2.thm1PolyField2 R (fun i : Fin (m + 3) => P.v i) (fun i : Fin (m + 3) => P.v (i + 1)) ≤ F := by
    unfold Erdos634.Laczkovich.L1990NC2.thm1PolyField2
    rw [Subfield.closure_le]
    rintro x (⟨e, rfl | rfl | rfl | rfl⟩ | ⟨a, ha, rfl⟩)
    · exact hFv e 0
    · exact hFv e 1
    · exact hFv (e + 1) 0
    · exact hFv (e + 1) 1
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp ha
      obtain ⟨k, rfl⟩ := hi
      exact hFc i k
  intro j k v
  have := h1.2 j k
  fin_cases v
  · exact hle this.1
  · exact hle this.2

theorem lcot_polyangle_mem {M : ℕ} [NeZero M] (P : ConvPoly M) (K : IntermediateField ℚ ℝ) (hK : ∀ i v, P.v i v ∈ K) (i : Fin M) :
    lcot (P.angle i) ∈ K := by
  let F : Subfield ℝ := K.toSubfield
  let ψ : F →+* ℝ := F.subtype
  let idx : Fin 3 → Fin M := ![i + 1, i, i - 1]
  let c : Fin 3 → Fin 2 → F := fun k v => ⟨P.v (idx k) v, hK _ _⟩
  have hcc : oriP (P.v (i - 1)) (P.v i) (P.v (i + 1)) ≠ 0 := Erdos634.Draft.Wk45A.hcorner_conv P i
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
  have hang : P.angle i = Erdos634.TilePlacement.angleAt T 1 := by
    unfold ConvPoly.angle Erdos634.TilePlacement.angleAt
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

end Erdos634.Draft.Wk45C

#print axioms Erdos634.Draft.Wk45C.lcot_lt
#print axioms Erdos634.Draft.Wk45C.lcot_inj
#print axioms Erdos634.Draft.Wk45C.tile_coords_in_F
#print axioms Erdos634.Draft.Wk45C.lcot_polyangle_mem
