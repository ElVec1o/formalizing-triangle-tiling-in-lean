import Mathlib
import Erdos634.Draft.LaczFormalDM140T51h1
import Erdos634.Draft.LaczFormalDM140T51f1

/-!
# Laczkovich, Discrete Math. 140 (1995) Thm 5.1: similarity normalisation of the target (part h2: field membership)

NOTE, UNAUDITED.  Credit: Miklos Laczkovich (DM 140 (1995) Thm 5.1), Beeson-Zhang.

For a triangle `N` with vertices `(0,0)`, `(1,0)`, `(x,y)`, `y>0`: the base-corner cotangents are `x/y` and `(1-x)/y`;
if both lie in a subfield `F` then all three vertex coordinates lie in `F`.  Combined with the tile identity (`stile_identity`) and C1
(`T51f1.lcot_mem_of_combo`) this puts the normalised target's vertices in `cotFieldS (modelAngles model)`.
-/

open Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal.RG Erdos634.TilePlacement Erdos634.CertCoord
open Erdos634.Laczkovich.L1990A (lcot)
open Erdos634.Laczkovich.L1990H (modelAngles)
open Erdos634.Laczkovich.L23W (cotFieldS)
open Erdos634.Draft.LaczFormal.T51h1

namespace Erdos634.Draft.LaczFormal.T51h2

variable {N : ℕ}

theorem lcot_base (M : Tri) (h0 : M.pts 0 = mkPt 0 0) (h1 : M.pts 1 = mkPt 1 0) (hy : 0 < M.pts 2 1) :
    lcot (M.angleAt 0) = M.pts 2 0 / M.pts 2 1 ∧ lcot (M.angleAt 1) = (1 - M.pts 2 0) / M.pts 2 1 := by
  have p00 : M.pts 0 0 = 0 := by rw [h0]; simp [mkPt_zero]
  have p01 : M.pts 0 1 = 0 := by rw [h0]; simp [mkPt_one]
  have p10 : M.pts 1 0 = 1 := by rw [h1]; simp [mkPt_zero]
  have p11 : M.pts 1 1 = 0 := by rw [h1]; simp [mkPt_one]
  constructor
  · have e : M.angleAt 0 = InnerProductGeometry.angle (M.pts 1 - M.pts 0) (M.pts 2 - M.pts 0) := rfl
    rw [e]
    have hne1 : M.pts 1 - M.pts 0 ≠ 0 := by
      intro h
      have := congrArg (fun p : Plane => p 0) h
      simp [p10, p00] at this
    have hne2 : M.pts 2 - M.pts 0 ≠ 0 := by
      intro h
      have := congrArg (fun p : Plane => p 1) h
      simp [p01] at this; linarith
    have hc : (M.pts 1 - M.pts 0) 0 * (M.pts 2 - M.pts 0) 1 - (M.pts 1 - M.pts 0) 1 * (M.pts 2 - M.pts 0) 0 ≠ 0 := by
      simp [p10, p00, p01, p11]; exact hy.ne'
    rw [lcot_angle _ _ hne1 hne2 hc]
    simp [p10, p00, p01, p11, abs_of_pos hy]
  · have e : M.angleAt 1 = InnerProductGeometry.angle (M.pts 2 - M.pts 1) (M.pts 0 - M.pts 1) := rfl
    rw [e]
    have hne1 : M.pts 2 - M.pts 1 ≠ 0 := by
      intro h
      have := congrArg (fun p : Plane => p 1) h
      simp [p11] at this; linarith
    have hne2 : M.pts 0 - M.pts 1 ≠ 0 := by
      intro h
      have := congrArg (fun p : Plane => p 0) h
      simp [p10, p00] at this
    have hc : (M.pts 2 - M.pts 1) 0 * (M.pts 0 - M.pts 1) 1 - (M.pts 2 - M.pts 1) 1 * (M.pts 0 - M.pts 1) 0 ≠ 0 := by
      simp [p10, p00, p01, p11]; exact hy.ne'
    rw [lcot_angle _ _ hne1 hne2 hc]
    simp [p10, p00, p01, p11, abs_of_pos hy]

theorem coords_of_cot (F : Subfield ℝ) (M : Tri) (h0 : M.pts 0 = mkPt 0 0) (h1 : M.pts 1 = mkPt 1 0) (hy : 0 < M.pts 2 1)
    (c0 : lcot (M.angleAt 0) ∈ F) (c1 : lcot (M.angleAt 1) ∈ F) : ∀ k v, M.pts k v ∈ F := by
  obtain ⟨e0, e1⟩ := lcot_base M h0 h1 hy
  rw [e0] at c0; rw [e1] at c1
  have hyne : M.pts 2 1 ≠ 0 := hy.ne'
  have hs : M.pts 2 0 / M.pts 2 1 + (1 - M.pts 2 0) / M.pts 2 1 = (M.pts 2 1)⁻¹ := by field_simp; ring
  have hsF : (M.pts 2 1)⁻¹ ∈ F := hs ▸ F.add_mem c0 c1
  have hyF : M.pts 2 1 ∈ F := by simpa using F.inv_mem hsF
  have hxF : M.pts 2 0 ∈ F := by
    have := F.mul_mem c0 hyF
    rwa [div_mul_cancel₀ _ hyne] at this
  have p00 : M.pts 0 0 = 0 := by rw [h0]; simp [mkPt_zero]
  have p01 : M.pts 0 1 = 0 := by rw [h0]; simp [mkPt_one]
  have p10 : M.pts 1 0 = 1 := by rw [h1]; simp [mkPt_zero]
  have p11 : M.pts 1 1 = 0 := by rw [h1]; simp [mkPt_one]
  intro k v
  fin_cases k <;> fin_cases v
  · show M.pts 0 0 ∈ F; rw [p00]; exact F.zero_mem
  · show M.pts 0 1 ∈ F; rw [p01]; exact F.zero_mem
  · show M.pts 1 0 ∈ F; rw [p10]; exact F.one_mem
  · show M.pts 1 1 ∈ F; rw [p11]; exact F.zero_mem
  · exact hxF
  · exact hyF

theorem lcot_target_mem (D : SimRD N) (T : Tri) (hreg : D.region = T.carrier) (j : Fin 3) :
    lcot (T.angleAt j) ∈ cotFieldS (modelAngles D.model) := by
  obtain ⟨c, ρ, hρ, -⟩ := stile_identity D T hreg
  have h := hρ (ρ.symm j)
  rw [Equiv.apply_symm_apply] at h
  have hset : Set.range (fun l => D.model.angleAt l) = modelAngles D.model := by
    ext a; constructor
    · rintro ⟨k, rfl⟩; exact ⟨k, rfl⟩
    · rintro ⟨k, rfl⟩; exact ⟨k, rfl⟩
  have hp := Erdos634.Geometry.Tri.angleAt_pos'' T j
  have hl := angleAt_lt_pi T j
  rw [h] at hp hl ⊢
  have := Erdos634.Draft.LaczFormal.T51f1.lcot_mem_of_combo (fun l => D.model.angleAt l) (fun l => ((c (ρ.symm j) l : ℕ) : ℤ))
    (by simpa using hp) (by simpa using hl)
  rw [hset] at this
  simpa using this

end Erdos634.Draft.LaczFormal.T51h2
