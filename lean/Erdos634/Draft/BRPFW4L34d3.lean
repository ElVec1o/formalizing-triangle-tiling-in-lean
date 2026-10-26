import Mathlib
import Erdos634.Draft.BRPFW4L34d2
import Erdos634.Draft.BRPFW4S7K3

/-!
Credit: Michael Beeson and Rosu (Lemma 34), Laczkovich, Bonfioli, Zhang, Paliy, Herdt.
# BRPF W4, Lemma 34 witnesses d3: ALL hypotheses of `PrintedL34` on a real dissection with `k = 3`  (NOTE/UNAUDITED)
Dissection `D126s` (the certified 126-tiling scaled by `1/81`: tile `(6,5,9)`, `k = 3`, `m = 2`; target vertices `V0 = (0,0)`, `V1 = (45,0)`, `V2 = (17, 56 sqrt 2)`), side `S = [V1, V2]` (length 84, direction `eB = (-1/3, 2 sqrt 2 / 3)`, target to the left).
The base `[V0, V1]` and the side `[V2, V0]` do NOT satisfy the end hypotheses (at `V0` the tiles 0 and 1 have their `b` edges on the common ray, no tile with an `a` or `c` edge there); the side `[V1, V2]` does, because the first edge on it
at `V1` is a `b` edge (so no tile has its `c` edge on `S` at `V1`) and `V2 - 9 eB` is not a vertex of any tile.  Both end hypotheses are proved from the vertex data of the 126 tiles (`decide`), not by an angle count.
The side carries the edges `b^9 c^3 a^2` from `V1`: tiles 103, 114, 121 are three consecutive `c` edges (`45..72`), a run of exactly `k = 3` (the conclusion of Lemma 34 is tight).
-/

open scoped Classical
open Erdos634.Geometry Erdos634.CertCoord Erdos634.R126TilingBridge Erdos634.Z2Real Erdos634.Realizable
  Erdos634.Draft.SideRun Erdos634.Draft.BRPFW4S7 Erdos634.Draft.BRPFW4S7K3

set_option maxHeartbeats 800000
set_option maxRecDepth 8000

namespace Erdos634.Draft.BRPFW4

noncomputable def eB : Plane := mkPt (-1 / 3) (2 * s2 / 3)

theorem norm_eB : ‖eB‖ = 1 := by
  unfold eB; rw [norm_mk, show (-1 / 3 : ℝ) ^ 2 + (2 * s2 / 3) ^ 2 = 1 by have := s2_sq; nlinarith]; simp

theorem cross_eB (v : Plane) : cross eB v = (-1 / 3) * v 1 - (2 * s2 / 3) * v 0 := by
  unfold cross eB; simp [mkPt]

theorem hside126B : ∀ y ∈ D126s.target.carrier, 0 ≤ cross eB (y - mkPt 45 0) := by
  apply side_halfplane
  intro i
  rw [cross_eB]
  have := s2_pos
  fin_cases i
  · show 0 ≤ (-1 / 3) * (D126s.target.pts 0 - mkPt 45 0) 1 - (2 * s2 / 3) * (D126s.target.pts 0 - mkPt 45 0) 0
    rw [D126s_target0]; simp [mkPt]; positivity
  · show 0 ≤ (-1 / 3) * (D126s.target.pts 1 - mkPt 45 0) 1 - (2 * s2 / 3) * (D126s.target.pts 1 - mkPt 45 0) 0
    rw [D126s_target1]; simp [mkPt]
  · show 0 ≤ (-1 / 3) * (D126s.target.pts 2 - mkPt 45 0) 1 - (2 * s2 / 3) * (D126s.target.pts 2 - mkPt 45 0) 0
    rw [D126s_target2]; simp [mkPt]; nlinarith [s2_sq]

theorem P1_126 : mkPt 45 0 + (84 : ℝ) • eB = D126s.target.pts 2 := by
  rw [D126s_target2]; apply s7_ext <;> simp [eB, mkPt] <;> ring

theorem l34Hyp_126 : L34Hyp D126s 3 2 (mkPt 45 0) eB 84 :=
  ⟨hasSides_model126, hirr23, hnoG126, norm_eB, ⟨1, D126s_target1⟩, ⟨2, P1_126.symm⟩, by norm_num, hside126B⟩

/-! ### vertices of the 126 tiles -/

theorem int_sqrt2 (p q : ℤ) (h : (p : ℝ) + (q : ℝ) * s2 = 0) : p = 0 ∧ q = 0 := by
  by_cases hq : q = 0
  · subst hq; simp at h; exact ⟨by exact_mod_cast h, rfl⟩
  · exfalso
    have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq
    have : s2 = -((p : ℝ) / q) := by field_simp; linarith
    have hir : Irrational s2 := by unfold s2; exact irrational_sqrt_two
    apply hir
    exact ⟨-((p : ℚ) / q), by push_cast; rw [this]⟩

theorem pts_ne_of_data (x y : ℝ) (a b c d : ℤ) (hx : x = ((a : ℝ) + (b : ℝ) * s2) / 81)
    (hy : y = ((c : ℝ) + (d : ℝ) * s2) / 81)
    (hdata : ∀ (i : Fin R126Tiling.tiles.length) (k : Fin 3), vertexOf (R126Tiling.tiles[i.val]) k ≠ (a, b, c, d)) :
    ∀ (i : Fin R126Tiling.tiles.length) (k : Fin 3), (D126s.tile i).pts k ≠ mkPt x y := by
  intro i k h
  obtain ⟨a', b', c', d', hv⟩ : ∃ a' b' c' d' : ℤ, vertexOf (R126Tiling.tiles[i.val]) k = (a', b', c', d') :=
    ⟨_, _, _, _, rfl⟩
  rw [tile_pt126 i k a' b' c' d' hv] at h
  have h0 := congrArg (fun p : Plane => p 0) h
  have h1 := congrArg (fun p : Plane => p 1) h
  simp only [mkPt, EuclideanSpace.equiv] at h0 h1
  simp at h0 h1
  rw [hx] at h0; rw [hy] at h1
  have e1 : ((a' - a : ℤ) : ℝ) + ((b' - b : ℤ) : ℝ) * s2 = 0 := by push_cast; linarith
  have e2 : ((c' - c : ℤ) : ℝ) + ((d' - d : ℤ) : ℝ) * s2 = 0 := by push_cast; linarith
  obtain ⟨u1, u2⟩ := int_sqrt2 _ _ e1
  obtain ⟨u3, u4⟩ := int_sqrt2 _ _ e2
  apply hdata i k
  rw [hv]
  have : a' = a := by omega
  have : b' = b := by omega
  have : c' = c := by omega
  have : d' = d := by omega
  subst_vars; rfl

theorem no_vertex_W : ∀ (i : Fin R126Tiling.tiles.length) (k : Fin 3), vertexOf (R126Tiling.tiles[i.val]) k ≠ ((3402 : ℤ), (0 : ℤ), (0 : ℤ), (486 : ℤ)) := by
  decide

theorem no_vertex_E : ∀ (i : Fin R126Tiling.tiles.length) (k : Fin 3), vertexOf (R126Tiling.tiles[i.val]) k ≠ ((1620 : ℤ), (0 : ℤ), (0 : ℤ), (4050 : ℤ)) := by
  decide

theorem endW_126 : L34EndW D126s 3 2 (mkPt 45 0) eB := by
  intro i₀ E W hV hd hE hα
  exfalso
  obtain ⟨k0, m0, j0, -, -, -, -, hm0, -⟩ := hV
  have hEv : E = mkPt 42 (6 * s2) := by
    rw [hE]; apply s7_ext <;> simp [eB, mkPt] <;> norm_num <;> ring
  have := pts_ne_of_data 42 (6 * s2) 3402 0 0 486 (by norm_num) (by push_cast; ring) no_vertex_W i₀ m0
  exact this (hm0.trans hEv)

theorem endE_126 : L34EndE D126s 3 2 (mkPt 45 0) eB 84 := by
  intro i₀ E W hV hd hE hα
  exfalso
  obtain ⟨k0, m0, j0, -, -, -, -, hm0, -⟩ := hV
  have hEv : E = mkPt 20 (50 * s2) := by
    rw [hE, P1_126, D126s_target2]; apply s7_ext <;> simp [eB, mkPt] <;> norm_num <;> ring
  have := pts_ne_of_data 20 (50 * s2) 1620 0 0 4050 (by norm_num) (by push_cast; ring) no_vertex_E i₀ m0
  exact this (hm0.trans hEv)

theorem L34_hyps_126 : L34Hyp D126s 3 2 (mkPt 45 0) eB 84 ∧ L34EndW D126s 3 2 (mkPt 45 0) eB ∧
    L34EndE D126s 3 2 (mkPt 45 0) eB 84 := ⟨l34Hyp_126, endW_126, endE_126⟩

end Erdos634.Draft.BRPFW4

#print axioms Erdos634.Draft.BRPFW4.L34_hyps_126
