-- Draft/LaczFormalCombi5a.lean -- WITNESS that the hypotheses of `Combi4.lem38_irregular` (Laczkovich DCG 48 (2012), Lemma 3.8, irregular case) are satisfiable:
-- the rectangle [0,3] x [0,sqrt 3] cut along the diagonal into two right triangles (legs 3, sqrt 3), each cut into THREE 30-60-90 tiles (hypotenuse 2) by the
-- fan at the point (1,0) (resp. (2, sqrt 3)): 6 congruent tiles; at (1,0) there are three 60-degree corners and no 30-degree corner (irregular).
-- Tiles (all counter-clockwise), s = sqrt 3:
--   A = ((1,0),(3,0),(3/2,s/2)), B = ((1,0),(3/2,s/2),(0,s)), C = ((1,0),(0,s),(0,0)), and their point reflections through (3/2, s/2):
--   A' = ((2,s),(0,s),(3/2,s/2)), B' = ((2,s),(3/2,s/2),(3,0)), C' = ((2,s),(3,0),(3,s)).
-- NOTE, UNAUDITED.  Credit: Laczkovich (DCG 48 (2012), Sect. 3), Beeson, Beeson-Zhang.
import Erdos634.Draft.LaczFormalRGCaseVWit
import Erdos634.Draft.LaczFormalCombi4d

open scoped Classical
open Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal.Graph Erdos634.Draft.LaczFormal.Thm21 Erdos634.TilePlacement Erdos634.CertCoord
open Erdos634.Draft.LaczFormal.RG

namespace Erdos634.Laczkovich.Combi5

noncomputable abbrev s3 : ℝ := Real.sqrt 3
theorem s3sq : s3 * s3 = 3 := Real.mul_self_sqrt (by norm_num)
theorem s3pos : 0 < s3 := Real.sqrt_pos.mpr (by norm_num)

private theorem hA : 0 < cross2 (mkPt 3 0 - mkPt 1 0) (mkPt (3 / 2) (s3 / 2) - mkPt 1 0) := by
  simp [cross2, mkPt] <;> nlinarith [s3pos]
private theorem hB : 0 < cross2 (mkPt (3 / 2) (s3 / 2) - mkPt 1 0) (mkPt 0 s3 - mkPt 1 0) := by
  simp [cross2, mkPt] <;> nlinarith [s3pos]
private theorem hC : 0 < cross2 (mkPt 0 s3 - mkPt 1 0) (mkPt 0 0 - mkPt 1 0) := by
  simp [cross2, mkPt] <;> nlinarith [s3pos]
private theorem hA' : 0 < cross2 (mkPt 0 s3 - mkPt 2 s3) (mkPt (3 / 2) (s3 / 2) - mkPt 2 s3) := by
  simp [cross2, mkPt] <;> nlinarith [s3pos]
private theorem hB' : 0 < cross2 (mkPt (3 / 2) (s3 / 2) - mkPt 2 s3) (mkPt 3 0 - mkPt 2 s3) := by
  simp [cross2, mkPt] <;> nlinarith [s3pos]
private theorem hC' : 0 < cross2 (mkPt 3 0 - mkPt 2 s3) (mkPt 3 s3 - mkPt 2 s3) := by
  simp [cross2, mkPt] <;> nlinarith [s3pos]

noncomputable def tA : Tri := triOf (mkPt 1 0) (mkPt 3 0) (mkPt (3 / 2) (s3 / 2)) hA
noncomputable def tB : Tri := triOf (mkPt 1 0) (mkPt (3 / 2) (s3 / 2)) (mkPt 0 s3) hB
noncomputable def tC : Tri := triOf (mkPt 1 0) (mkPt 0 s3) (mkPt 0 0) hC
noncomputable def tA' : Tri := triOf (mkPt 2 s3) (mkPt 0 s3) (mkPt (3 / 2) (s3 / 2)) hA'
noncomputable def tB' : Tri := triOf (mkPt 2 s3) (mkPt (3 / 2) (s3 / 2)) (mkPt 3 0) hB'
noncomputable def tC' : Tri := triOf (mkPt 2 s3) (mkPt 3 0) (mkPt 3 s3) hC'

/-- membership in a coordinate triangle as three raw cross products -/
theorem mem_tri_mkPt (a1 a2 b1 b2 c1 c2 : ℝ) (h : 0 < cross2 (mkPt b1 b2 - mkPt a1 a2) (mkPt c1 c2 - mkPt a1 a2)) (x : Plane) :
    x ∈ (triOf (mkPt a1 a2) (mkPt b1 b2) (mkPt c1 c2) h).carrier ↔
      0 ≤ (b1 - a1) * (x 1 - a2) - (b2 - a2) * (x 0 - a1) ∧
      0 ≤ (c1 - b1) * (x 1 - b2) - (c2 - b2) * (x 0 - b1) ∧
      0 ≤ (a1 - c1) * (x 1 - c2) - (a2 - c2) * (x 0 - c1) := by
  rw [triOf_carrier]
  simp only [cross2, PiLp.sub_apply, mkPt_zero, mkPt_one]

theorem tA_mem (x : Plane) : x ∈ tA.carrier ↔
    0 ≤ (3 - 1) * (x 1 - 0) - (0 - 0) * (x 0 - 1) ∧
    0 ≤ (3 / 2 - 3) * (x 1 - 0) - (s3 / 2 - 0) * (x 0 - 3) ∧
    0 ≤ (1 - 3 / 2) * (x 1 - s3 / 2) - (0 - s3 / 2) * (x 0 - 3 / 2) := mem_tri_mkPt _ _ _ _ _ _ hA x
theorem tB_mem (x : Plane) : x ∈ tB.carrier ↔
    0 ≤ (3 / 2 - 1) * (x 1 - 0) - (s3 / 2 - 0) * (x 0 - 1) ∧
    0 ≤ (0 - 3 / 2) * (x 1 - s3 / 2) - (s3 - s3 / 2) * (x 0 - 3 / 2) ∧
    0 ≤ (1 - 0) * (x 1 - s3) - (0 - s3) * (x 0 - 0) := mem_tri_mkPt _ _ _ _ _ _ hB x
theorem tC_mem (x : Plane) : x ∈ tC.carrier ↔
    0 ≤ (0 - 1) * (x 1 - 0) - (s3 - 0) * (x 0 - 1) ∧
    0 ≤ (0 - 0) * (x 1 - s3) - (0 - s3) * (x 0 - 0) ∧
    0 ≤ (1 - 0) * (x 1 - 0) - (0 - 0) * (x 0 - 0) := mem_tri_mkPt _ _ _ _ _ _ hC x
theorem tA'_mem (x : Plane) : x ∈ tA'.carrier ↔
    0 ≤ (0 - 2) * (x 1 - s3) - (s3 - s3) * (x 0 - 2) ∧
    0 ≤ (3 / 2 - 0) * (x 1 - s3) - (s3 / 2 - s3) * (x 0 - 0) ∧
    0 ≤ (2 - 3 / 2) * (x 1 - s3 / 2) - (s3 - s3 / 2) * (x 0 - 3 / 2) := mem_tri_mkPt _ _ _ _ _ _ hA' x
theorem tB'_mem (x : Plane) : x ∈ tB'.carrier ↔
    0 ≤ (3 / 2 - 2) * (x 1 - s3) - (s3 / 2 - s3) * (x 0 - 2) ∧
    0 ≤ (3 - 3 / 2) * (x 1 - s3 / 2) - (0 - s3 / 2) * (x 0 - 3 / 2) ∧
    0 ≤ (2 - 3) * (x 1 - 0) - (s3 - 0) * (x 0 - 3) := mem_tri_mkPt _ _ _ _ _ _ hB' x
theorem tC'_mem (x : Plane) : x ∈ tC'.carrier ↔
    0 ≤ (3 - 2) * (x 1 - s3) - (0 - s3) * (x 0 - 2) ∧
    0 ≤ (3 - 3) * (x 1 - 0) - (s3 - 0) * (x 0 - 3) ∧
    0 ≤ (2 - 3) * (x 1 - s3) - (s3 - s3) * (x 0 - 3) := mem_tri_mkPt _ _ _ _ _ _ hC' x

/-! ### the dissection -/

noncomputable def rectP : ConvPoly 4 := rectPoly 3 s3 (by norm_num) s3pos

theorem rectP_carrier (x : Plane) : x ∈ rectP.carrier ↔ 0 ≤ x 0 ∧ x 0 ≤ 3 ∧ 0 ≤ x 1 ∧ x 1 ≤ s3 :=
  rectPoly_carrier 3 s3 (by norm_num) s3pos x

noncomputable def tl : Fin 6 → Tri := ![tA, tB, tC, tA', tB', tC']

theorem covers_eq : (⋃ i : Fin 6, (tl i).carrier) = rectP.carrier := by
  ext x
  simp only [Set.mem_iUnion]
  rw [rectP_carrier]
  have hs := s3pos
  constructor
  · rintro ⟨i, hi⟩
    fin_cases i
    · have h := (tA_mem x).mp hi
      refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith [h.1, h.2.1, h.2.2]
    · have h := (tB_mem x).mp hi
      refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith [h.1, h.2.1, h.2.2]
    · have h := (tC_mem x).mp hi
      refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith [h.1, h.2.1, h.2.2]
    · have h := (tA'_mem x).mp hi
      refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith [h.1, h.2.1, h.2.2]
    · have h := (tB'_mem x).mp hi
      refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith [h.1, h.2.1, h.2.2]
    · have h := (tC'_mem x).mp hi
      refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith [h.1, h.2.1, h.2.2]
  · rintro ⟨h0, h3, hb0, hbs⟩
    have p1 : 0 ≤ x 0 * s3 := mul_nonneg h0 hs.le
    have p2 : 0 ≤ (3 - x 0) * s3 := mul_nonneg (by linarith) hs.le
    by_cases hd : 0 ≤ 3 * s3 - s3 * x 0 - 3 * x 1
    · by_cases hu : s3 * x 0 + x 1 - s3 ≤ 0
      · exact ⟨2, (tC_mem x).mpr ⟨by nlinarith, by nlinarith, by nlinarith⟩⟩
      · by_cases hw : 0 ≤ x 1 - s3 * x 0 + s3
        · exact ⟨1, (tB_mem x).mpr ⟨by nlinarith, by nlinarith, by nlinarith⟩⟩
        · exact ⟨0, (tA_mem x).mpr ⟨by nlinarith, by nlinarith, by nlinarith⟩⟩
    · by_cases hu : 3 * s3 - s3 * x 0 - x 1 ≤ 0
      · exact ⟨5, (tC'_mem x).mpr ⟨by nlinarith, by nlinarith, by nlinarith⟩⟩
      · by_cases hw : 0 ≤ s3 * x 0 - x 1 - s3
        · exact ⟨4, (tB'_mem x).mpr ⟨by nlinarith, by nlinarith, by nlinarith⟩⟩
        · exact ⟨3, (tA'_mem x).mpr ⟨by nlinarith, by nlinarith, by nlinarith⟩⟩

/-! ### separation of the six tiles -/

theorem sepT {t u : Tri} (p1 p2 q1 q2 : ℝ) (hne : p1 ≠ q1 ∨ p2 ≠ q2)
    (h1 : ∀ x ∈ t.carrier, (q1 - p1) * (x 1 - p2) - (x 0 - p1) * (q2 - p2) ≤ 0)
    (h2 : ∀ x ∈ u.carrier, 0 ≤ (q1 - p1) * (x 1 - p2) - (x 0 - p1) * (q2 - p2)) :
    Disjoint (interior t.carrier) (interior u.carrier) :=
  Erdos634.CertGeom.interiors_disjoint_of_separating (Erdos634.CertGeom.lineFun p1 p2 q1 q2)
    (Erdos634.CertGeom.lineFun_linear_ne_zero hne) 0 (fun x hx => by simpa using h1 x hx) (fun x hx => by simpa using h2 x hx)

theorem disj_lt : ∀ i j : Fin 6, i < j → Disjoint (interior (tl i).carrier) (interior (tl j).carrier) := by
  have hs := s3pos
  intro i j hij
  fin_cases i <;> fin_cases j <;> first | (exfalso; revert hij; decide) | skip
  · exact sepT 1 0 (3 / 2) (s3 / 2) (Or.inl (by norm_num))
      (fun x hx => by have h := (tA_mem x).mp hx; nlinarith [h.1, h.2.1, h.2.2])
      (fun x hx => by have h := (tB_mem x).mp hx; nlinarith [h.1, h.2.1, h.2.2])
  · exact sepT 1 0 0 s3 (Or.inl (by norm_num))
      (fun x hx => by have h := (tA_mem x).mp hx; nlinarith [h.1, h.2.1, h.2.2])
      (fun x hx => by have h := (tC_mem x).mp hx; nlinarith [h.1, h.2.1, h.2.2])
  · exact sepT 0 s3 3 0 (Or.inl (by norm_num))
      (fun x hx => by have h := (tA_mem x).mp hx; nlinarith [h.1, h.2.1, h.2.2])
      (fun x hx => by have h := (tA'_mem x).mp hx; nlinarith [h.1, h.2.1, h.2.2])
  · exact sepT 0 s3 3 0 (Or.inl (by norm_num))
      (fun x hx => by have h := (tA_mem x).mp hx; nlinarith [h.1, h.2.1, h.2.2])
      (fun x hx => by have h := (tB'_mem x).mp hx; nlinarith [h.1, h.2.1, h.2.2])
  · exact sepT 0 s3 3 0 (Or.inl (by norm_num))
      (fun x hx => by have h := (tA_mem x).mp hx; nlinarith [h.1, h.2.1, h.2.2])
      (fun x hx => by have h := (tC'_mem x).mp hx; nlinarith [h.1, h.2.1, h.2.2])
  · exact sepT 1 0 0 s3 (Or.inl (by norm_num))
      (fun x hx => by have h := (tB_mem x).mp hx; nlinarith [h.1, h.2.1, h.2.2])
      (fun x hx => by have h := (tC_mem x).mp hx; nlinarith [h.1, h.2.1, h.2.2])
  · exact sepT 0 s3 3 0 (Or.inl (by norm_num))
      (fun x hx => by have h := (tB_mem x).mp hx; nlinarith [h.1, h.2.1, h.2.2])
      (fun x hx => by have h := (tA'_mem x).mp hx; nlinarith [h.1, h.2.1, h.2.2])
  · exact sepT 0 s3 3 0 (Or.inl (by norm_num))
      (fun x hx => by have h := (tB_mem x).mp hx; nlinarith [h.1, h.2.1, h.2.2])
      (fun x hx => by have h := (tB'_mem x).mp hx; nlinarith [h.1, h.2.1, h.2.2])
  · exact sepT 0 s3 3 0 (Or.inl (by norm_num))
      (fun x hx => by have h := (tB_mem x).mp hx; nlinarith [h.1, h.2.1, h.2.2])
      (fun x hx => by have h := (tC'_mem x).mp hx; nlinarith [h.1, h.2.1, h.2.2])
  · exact sepT 0 s3 3 0 (Or.inl (by norm_num))
      (fun x hx => by have h := (tC_mem x).mp hx; nlinarith [h.1, h.2.1, h.2.2])
      (fun x hx => by have h := (tA'_mem x).mp hx; nlinarith [h.1, h.2.1, h.2.2])
  · exact sepT 0 s3 3 0 (Or.inl (by norm_num))
      (fun x hx => by have h := (tC_mem x).mp hx; nlinarith [h.1, h.2.1, h.2.2])
      (fun x hx => by have h := (tB'_mem x).mp hx; nlinarith [h.1, h.2.1, h.2.2])
  · exact sepT 0 s3 3 0 (Or.inl (by norm_num))
      (fun x hx => by have h := (tC_mem x).mp hx; nlinarith [h.1, h.2.1, h.2.2])
      (fun x hx => by have h := (tC'_mem x).mp hx; nlinarith [h.1, h.2.1, h.2.2])
  · exact sepT 2 s3 (3 / 2) (s3 / 2) (Or.inl (by norm_num))
      (fun x hx => by have h := (tA'_mem x).mp hx; nlinarith [h.1, h.2.1, h.2.2])
      (fun x hx => by have h := (tB'_mem x).mp hx; nlinarith [h.1, h.2.1, h.2.2])
  · exact sepT 2 s3 3 0 (Or.inl (by norm_num))
      (fun x hx => by have h := (tA'_mem x).mp hx; nlinarith [h.1, h.2.1, h.2.2])
      (fun x hx => by have h := (tC'_mem x).mp hx; nlinarith [h.1, h.2.1, h.2.2])
  · exact sepT 2 s3 3 0 (Or.inl (by norm_num))
      (fun x hx => by have h := (tB'_mem x).mp hx; nlinarith [h.1, h.2.1, h.2.2])
      (fun x hx => by have h := (tC'_mem x).mp hx; nlinarith [h.1, h.2.1, h.2.2])

theorem disj_all : Pairwise fun i j : Fin 6 => Disjoint (interior (tl i).carrier) (interior (tl j).carrier) := by
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact disj_lt i j h
  · exact (disj_lt j i h).symm

/-! ### congruence with explicit vertex correspondences -/

open Erdos634.SssCongruent (sssIso permTri dist_of_sq sssIso_apply evMap_basis ev)

theorem iso_perm {T U : Tri} (σ : Equiv.Perm (Fin 3))
    (hd : ∀ i j, dist (T.pts i) (T.pts j) = dist (U.pts (σ i)) (U.pts (σ j))) :
    ∃ f : Plane ≃ᵢ Plane, ∀ k, f (T.pts k) = U.pts (σ k) := by
  have hd' : ∀ i j, dist (T.pts i) (T.pts j) = dist ((permTri U σ).pts i) ((permTri U σ).pts j) := hd
  refine ⟨sssIso hd', ?_⟩
  have htri : ∀ y : Fin 3, y = 0 ∨ y = 1 ∨ y = 2 := by decide
  intro k
  show sssIso hd' (T.pts k) = (permTri U σ).pts k
  rcases htri k with rfl | rfl | rfl
  · rw [sssIso_apply]
    have h0 : T.pts 0 + -T.pts 0 = (0 : Plane) := by abel
    rw [h0, map_zero, zero_add]
  · rw [sssIso_apply]
    have h1 : T.pts 1 + -T.pts 0 = ev T 0 := by simp [ev]; abel
    rw [h1, evMap_basis]
    show (permTri U σ).pts 1 - (permTri U σ).pts 0 + (permTri U σ).pts 0 = (permTri U σ).pts 1
    abel
  · rw [sssIso_apply]
    have h2 : T.pts 2 + -T.pts 0 = ev T 1 := by simp [ev]; abel
    rw [h2, evMap_basis]
    show (permTri U σ).pts 2 - (permTri U σ).pts 0 + (permTri U σ).pts 0 = (permTri U σ).pts 2
    abel

theorem hd_of {T U : Tri} (σ : Equiv.Perm (Fin 3))
    (h01 : dist (T.pts 0) (T.pts 1) ^ 2 = dist (U.pts (σ 0)) (U.pts (σ 1)) ^ 2)
    (h12 : dist (T.pts 1) (T.pts 2) ^ 2 = dist (U.pts (σ 1)) (U.pts (σ 2)) ^ 2)
    (h20 : dist (T.pts 2) (T.pts 0) ^ 2 = dist (U.pts (σ 2)) (U.pts (σ 0)) ^ 2) :
    ∀ i j, dist (T.pts i) (T.pts j) = dist (U.pts (σ i)) (U.pts (σ j)) := by
  have e01 := dist_of_sq h01
  have e12 := dist_of_sq h12
  have e20 := dist_of_sq h20
  intro i j
  fin_cases i <;> fin_cases j
  · simp
  · exact e01
  · exact (dist_comm _ _).trans (e20.trans (dist_comm _ _))
  · exact (dist_comm _ _).trans (e01.trans (dist_comm _ _))
  · simp
  · exact e12
  · exact e20
  · exact (dist_comm _ _).trans (e12.trans (dist_comm _ _))
  · simp

theorem pt0 (a b c : Plane) (h) : (triOf a b c h).pts 0 = a := rfl
theorem pt1 (a b c : Plane) (h) : (triOf a b c h).pts 1 = b := rfl
theorem pt2 (a b c : Plane) (h) : (triOf a b c h).pts 2 = c := rfl

theorem dA01 : dist (tA.pts 0) (tA.pts 1) ^ 2 = 4 := by
  show dist (mkPt 1 0) (mkPt 3 0) ^ 2 = 4; rw [dist_sq_mkPt]; norm_num
theorem dA12 : dist (tA.pts 1) (tA.pts 2) ^ 2 = 3 := by
  show dist (mkPt 3 0) (mkPt (3 / 2) (s3 / 2)) ^ 2 = 3; rw [dist_sq_mkPt]; nlinarith [s3sq]
theorem dA20 : dist (tA.pts 2) (tA.pts 0) ^ 2 = 1 := by
  show dist (mkPt (3 / 2) (s3 / 2)) (mkPt 1 0) ^ 2 = 1; rw [dist_sq_mkPt]; nlinarith [s3sq]

theorem dB01 : dist (tB.pts 0) (tB.pts 1) ^ 2 = 1 := by
  show dist (mkPt 1 0) (mkPt (3 / 2) (s3 / 2)) ^ 2 = 1; rw [dist_sq_mkPt]; nlinarith [s3sq]
theorem dB12 : dist (tB.pts 1) (tB.pts 2) ^ 2 = 3 := by
  show dist (mkPt (3 / 2) (s3 / 2)) (mkPt 0 s3) ^ 2 = 3; rw [dist_sq_mkPt]; nlinarith [s3sq]
theorem dB20 : dist (tB.pts 2) (tB.pts 0) ^ 2 = 4 := by
  show dist (mkPt 0 s3) (mkPt 1 0) ^ 2 = 4; rw [dist_sq_mkPt]; nlinarith [s3sq]

theorem dC01 : dist (tC.pts 0) (tC.pts 1) ^ 2 = 4 := by
  show dist (mkPt 1 0) (mkPt 0 s3) ^ 2 = 4; rw [dist_sq_mkPt]; nlinarith [s3sq]
theorem dC12 : dist (tC.pts 1) (tC.pts 2) ^ 2 = 3 := by
  show dist (mkPt 0 s3) (mkPt 0 0) ^ 2 = 3; rw [dist_sq_mkPt]; nlinarith [s3sq]
theorem dC20 : dist (tC.pts 2) (tC.pts 0) ^ 2 = 1 := by
  show dist (mkPt 0 0) (mkPt 1 0) ^ 2 = 1; rw [dist_sq_mkPt]; norm_num

theorem dA'01 : dist (tA'.pts 0) (tA'.pts 1) ^ 2 = 4 := by
  show dist (mkPt 2 s3) (mkPt 0 s3) ^ 2 = 4; rw [dist_sq_mkPt]; norm_num
theorem dA'12 : dist (tA'.pts 1) (tA'.pts 2) ^ 2 = 3 := by
  show dist (mkPt 0 s3) (mkPt (3 / 2) (s3 / 2)) ^ 2 = 3; rw [dist_sq_mkPt]; nlinarith [s3sq]
theorem dA'20 : dist (tA'.pts 2) (tA'.pts 0) ^ 2 = 1 := by
  show dist (mkPt (3 / 2) (s3 / 2)) (mkPt 2 s3) ^ 2 = 1; rw [dist_sq_mkPt]; nlinarith [s3sq]

theorem dB'01 : dist (tB'.pts 0) (tB'.pts 1) ^ 2 = 1 := by
  show dist (mkPt 2 s3) (mkPt (3 / 2) (s3 / 2)) ^ 2 = 1; rw [dist_sq_mkPt]; nlinarith [s3sq]
theorem dB'12 : dist (tB'.pts 1) (tB'.pts 2) ^ 2 = 3 := by
  show dist (mkPt (3 / 2) (s3 / 2)) (mkPt 3 0) ^ 2 = 3; rw [dist_sq_mkPt]; nlinarith [s3sq]
theorem dB'20 : dist (tB'.pts 2) (tB'.pts 0) ^ 2 = 4 := by
  show dist (mkPt 3 0) (mkPt 2 s3) ^ 2 = 4; rw [dist_sq_mkPt]; nlinarith [s3sq]

theorem dC'01 : dist (tC'.pts 0) (tC'.pts 1) ^ 2 = 4 := by
  show dist (mkPt 2 s3) (mkPt 3 0) ^ 2 = 4; rw [dist_sq_mkPt]; nlinarith [s3sq]
theorem dC'12 : dist (tC'.pts 1) (tC'.pts 2) ^ 2 = 3 := by
  show dist (mkPt 3 0) (mkPt 3 s3) ^ 2 = 3; rw [dist_sq_mkPt]; nlinarith [s3sq]
theorem dC'20 : dist (tC'.pts 2) (tC'.pts 0) ^ 2 = 1 := by
  show dist (mkPt 3 s3) (mkPt 2 s3) ^ 2 = 1; rw [dist_sq_mkPt]; norm_num

/-- the vertex correspondence of each tile with the model `tA` (vertex order: 60-degree, 30-degree, 90-degree corner) -/
def sg : Fin 6 → Equiv.Perm (Fin 3) := ![1, Equiv.swap 1 2, 1, 1, Equiv.swap 1 2, 1]

theorem hd_all : ∀ i : Fin 6, ∀ a b, dist ((tl i).pts a) ((tl i).pts b) = dist (tA.pts (sg i a)) (tA.pts (sg i b)) := by
  intro i
  fin_cases i
  · exact hd_of 1 (by simp [tl, sg, dA01]) (by simp [tl, sg, dA12]) (by simp [tl, sg, dA20])
  · refine hd_of (Equiv.swap 1 2) ?_ ?_ ?_
    · show dist (tB.pts 0) (tB.pts 1) ^ 2 = dist (tA.pts 0) (tA.pts 2) ^ 2
      rw [dB01, dist_comm, dA20]
    · show dist (tB.pts 1) (tB.pts 2) ^ 2 = dist (tA.pts 2) (tA.pts 1) ^ 2
      rw [dB12, dist_comm, dA12]
    · show dist (tB.pts 2) (tB.pts 0) ^ 2 = dist (tA.pts 1) (tA.pts 0) ^ 2
      rw [dB20, dist_comm, dA01]
  · exact hd_of 1 (by simp [tl, sg, dC01, dA01]) (by simp [tl, sg, dC12, dA12]) (by simp [tl, sg, dC20, dA20])
  · exact hd_of 1 (by simp [tl, sg, dA'01, dA01]) (by simp [tl, sg, dA'12, dA12]) (by simp [tl, sg, dA'20, dA20])
  · refine hd_of (Equiv.swap 1 2) ?_ ?_ ?_
    · show dist (tB'.pts 0) (tB'.pts 1) ^ 2 = dist (tA.pts 0) (tA.pts 2) ^ 2
      rw [dB'01, dist_comm, dA20]
    · show dist (tB'.pts 1) (tB'.pts 2) ^ 2 = dist (tA.pts 2) (tA.pts 1) ^ 2
      rw [dB'12, dist_comm, dA12]
    · show dist (tB'.pts 2) (tB'.pts 0) ^ 2 = dist (tA.pts 1) (tA.pts 0) ^ 2
      rw [dB'20, dist_comm, dA01]
  · exact hd_of 1 (by simp [tl, sg, dC'01, dA01]) (by simp [tl, sg, dC'12, dA12]) (by simp [tl, sg, dC'20, dA20])

/-! ### the tiling, as a `PolyTiling 6 4` -/

theorem hiso : ∀ i : Fin 6, ∃ f : Plane ≃ᵢ Plane, ∀ k, f ((tl i).pts k) = tA.pts (sg i k) :=
  fun i => iso_perm (sg i) (hd_all i)

noncomputable def fI (i : Fin 6) : Plane ≃ᵢ Plane := (hiso i).choose
theorem fI_spec (i : Fin 6) (k : Fin 3) : fI i ((tl i).pts k) = tA.pts (sg i k) := (hiso i).choose_spec k

noncomputable def CD : CongruentRegionDissection 6 where
  region := rectP.carrier
  tile := tl
  covers := covers_eq
  interiors_disjoint := disj_all
  model := tA
  tiles_congruent := fun i => ⟨fI i, sg i, fI_spec i⟩

noncomputable def PT : PolyTiling 6 4 where
  C := CD
  P := rectP
  region_eq := rfl

theorem angle_corr (i : Fin 6) (v : Fin 3) : angleAt tA (sg i v) = angleAt (tl i) v := by
  have h := angleAt_of_iso' (T := tl i) (U := permTri tA (sg i)) (fI i) (fI_spec i) v
  rw [← h]
  fin_cases i <;> fin_cases v <;>
    first | rfl | exact EuclideanGeometry.angle_comm _ _ _

theorem hidxA : ∀ (i : Fin 6) (v : Fin 3), PT.C.model.angleAt (sg i v) = (PT.C.tile i).angleAt v :=
  fun i v => angle_corr i v

theorem mkPt_inj {a b c d : ℝ} (h : mkPt a b = mkPt c d) : a = c ∧ b = d := by
  have h0 := congrArg (fun p : Plane => p 0) h
  have h1 := congrArg (fun p : Plane => p 1) h
  simp at h0 h1
  exact ⟨h0, h1⟩

theorem cnt_ne_aux {N : ℕ} (D : CongruentRegionDissection N) (idx : Fin N → Equiv.Perm (Fin 3)) (X : Plane) (l l' : Fin 3)
    (h1 : ∃ i v, (D.tile i).pts v = X ∧ idx i v = l) (h2 : ∀ i v, (D.tile i).pts v = X → idx i v ≠ l') :
    cnt D idx X l ≠ cnt D idx X l' := by
  rw [cnt_eq_cntR', cnt_eq_cntR']
  have e2 : cntR D idx X l' = 0 := by
    unfold cntR
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro ⟨i, v⟩ _ ⟨hp, hv⟩
    exact h2 i v hp hv
  have e1 : 0 < cntR D idx X l := by
    unfold cntR
    obtain ⟨i, v, hp, hv⟩ := h1
    exact Finset.card_pos.mpr ⟨(i, v), by simp [hp, hv]⟩
  omega

/-- irregular: at `(1,0)` there are three corners of type 0 (60 degrees) and none of type 1 (30 degrees). -/
theorem hirr : ∃ X, cnt PT.C sg X 0 ≠ cnt PT.C sg X 1 := by
  refine ⟨mkPt 1 0, cnt_ne_aux PT.C sg _ 0 1 ⟨0, 0, rfl, rfl⟩ ?_⟩
  intro i v hv
  fin_cases i <;> fin_cases v <;>
    first
    | (intro h; revert h; decide)
    | (exfalso; have := mkPt_inj hv; norm_num at this)
    | (exfalso; have := mkPt_inj hv; norm_num [s3] at this)

theorem hang : ∀ i, PT.P.angle i = Real.pi / 2 := by
  intro i
  fin_cases i
  · show EuclideanGeometry.angle (mkPt 0 s3) (mkPt 0 0) (mkPt 3 0) = Real.pi / 2
    unfold EuclideanGeometry.angle
    rw [← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two]
    simp [PiLp.inner_apply, Fin.sum_univ_two, mkPt]
  · show EuclideanGeometry.angle (mkPt 0 0) (mkPt 3 0) (mkPt 3 s3) = Real.pi / 2
    unfold EuclideanGeometry.angle
    rw [← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two]
    simp [PiLp.inner_apply, Fin.sum_univ_two, mkPt]
  · show EuclideanGeometry.angle (mkPt 3 0) (mkPt 3 s3) (mkPt 0 s3) = Real.pi / 2
    unfold EuclideanGeometry.angle
    rw [← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two]
    simp [PiLp.inner_apply, Fin.sum_univ_two, mkPt]
  · show EuclideanGeometry.angle (mkPt 3 s3) (mkPt 0 s3) (mkPt 0 0) = Real.pi / 2
    unfold EuclideanGeometry.angle
    rw [← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two]
    simp [PiLp.inner_apply, Fin.sum_univ_two, mkPt]

theorem hγ : PT.C.model.angleAt 2 = Real.pi / 2 := by
  show EuclideanGeometry.angle (mkPt 1 0) (mkPt (3 / 2) (s3 / 2)) (mkPt 3 0) = Real.pi / 2
  unfold EuclideanGeometry.angle
  rw [← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two]
  simp [PiLp.inner_apply, Fin.sum_univ_two, mkPt]
  nlinarith [s3sq]

/-- **Non-vacuity of `Combi4.lem38_irregular`:** all its hypotheses hold for the 6-tile tiling of `[0,3] x [0,sqrt 3]`, and the lemma then applies. -/
theorem lem38_irregular_fires :
    (∃ q : ℚ, PT.P.side 0 / PT.P.side 3 = q * (sideOpp PT.C.model 0 / sideOpp PT.C.model 1)) ∨
    (∃ q : ℚ, PT.P.side 3 / PT.P.side 0 = q * (sideOpp PT.C.model 0 / sideOpp PT.C.model 1)) :=
  Erdos634.Laczkovich.Combi4.lem38_irregular PT sg hidxA hang hγ hirr

end Erdos634.Laczkovich.Combi5

#print axioms Erdos634.Laczkovich.Combi5.lem38_irregular_fires
