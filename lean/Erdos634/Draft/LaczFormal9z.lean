import Erdos634.Draft.LaczFormal9y
import Erdos634.Draft.LaczFormalIVcHexWit

/-!
# Laczkovich DCG 48 (2012), Theorem 2.1, existence of conclusion (iv)

NOTE, UNAUDITED.  Credit: Laczkovich (Discrete Comput. Geom. 48 (2012), Thm 2.1 (iv)), Beeson, Beeson-Zhang.  Formalization debt, not /goal progress.

Existence statement used: `∃ T : PolyTiling 9 3, RegularPQ T.C ∧ Concl4 T.C T.P`.  The regular triangle with vertices `Φ(0,0), Φ(3,0), Φ(0,3)`
(`Φ(p,q) = p e0 + q e1`, `e0 = (1,0)`, `e1 = (1/2, √3/2)`), side 3, is cut into 9 unit equilateral triangles (`γ = π/3`, `α = β = π/3`,
all three sines equal, so pairwise commensurable).  The 4-tile and 1-tile versions admit no regular labelling (brute-force check, scratch);
at 9 tiles a labelling exists (`labF`).  The printed (iv) is "See Theorem 3.1 of [2]" (DM 140): this is one explicit instance, not the
general construction of that theorem.
-/

open scoped Classical
open Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal.Thm21 Erdos634.Draft.LaczFormal.RG Erdos634.Draft.LaczFormal.Graph
  Erdos634.TilePlacement Erdos634.CertCoord Erdos634.Laczkovich9y

namespace Erdos634.Laczkovich9z

theorem hDe : (1 : ℝ) * iT - 0 * (1 / 2) ≠ 0 := by
  have := iT_pos; simpa using this.ne'
theorem hDe' : (-1 : ℝ) * (-iT) - 0 * (-(1 / 2)) ≠ 0 := by
  have := iT_pos; simpa using this.ne'

/-- the upward unit triangle `Φ(a,b), Φ(a+1,b), Φ(a,b+1)`, vertex order `(Φ(a+1,b), Φ(a,b+1), Φ(a,b))`. -/
noncomputable def upT (a b : ℝ) : Tri := ct (a + b / 2) (b * iT) 1 0 (1 / 2) iT hDe
/-- the downward unit triangle `Φ(a+1,b), Φ(a,b+1), Φ(a+1,b+1)`, vertex order `(Φ(a,b+1), Φ(a+1,b), Φ(a+1,b+1))`. -/
noncomputable def dnT (a b : ℝ) : Tri := ct ((a + 1) + (b + 1) / 2) ((b + 1) * iT) (-1) 0 (-(1 / 2)) (-iT) hDe'

theorem Phi_eq_iff (p q p' q' : ℝ) : Phi p q = Phi p' q' ↔ p = p' ∧ q = q' := by
  have hh := iT_pos
  constructor
  · intro h
    have h0 := congrArg (fun x : Plane => x 0) h
    have h1 := congrArg (fun x : Plane => x 1) h
    simp only [Phi_0, Phi_1] at h0 h1
    have : (q - q') * iT = 0 := by linear_combination h1
    have hq : q = q' := by
      rcases mul_eq_zero.mp this with h | h
      · linarith
      · exact absurd h hh.ne'
    refine ⟨by linarith, hq⟩
  · rintro ⟨rfl, rfl⟩; rfl

theorem up_iff (a b p q : ℝ) : Phi p q ∈ (upT a b).carrier ↔ a ≤ p ∧ b ≤ q ∧ p + q ≤ a + b + 1 := by
  have hh := iT_pos
  unfold upT
  rw [ct_carrier hDe]
  constructor
  · rintro ⟨l, m, hl, hm, hlm, h0, h1⟩
    rw [Phi_0] at h0; rw [Phi_1] at h1
    have : (q - b - m) * iT = 0 := by linear_combination h1
    have hq : q - b - m = 0 := by
      rcases mul_eq_zero.mp this with h | h
      · exact h
      · exact absurd h hh.ne'
    refine ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨p - a, q - b, by linarith, by linarith, by linarith, ?_, ?_⟩
    · rw [Phi_0]; ring
    · rw [Phi_1]; ring

theorem dn_iff (a b p q : ℝ) : Phi p q ∈ (dnT a b).carrier ↔ p ≤ a + 1 ∧ q ≤ b + 1 ∧ a + b + 1 ≤ p + q := by
  have hh := iT_pos
  unfold dnT
  rw [ct_carrier hDe']
  constructor
  · rintro ⟨l, m, hl, hm, hlm, h0, h1⟩
    rw [Phi_0] at h0; rw [Phi_1] at h1
    have : (q - (b + 1) + m) * iT = 0 := by linear_combination h1
    have hq : q - (b + 1) + m = 0 := by
      rcases mul_eq_zero.mp this with h | h
      · exact h
      · exact absurd h hh.ne'
    refine ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨a + 1 - p, b + 1 - q, by linarith, by linarith, by linarith, ?_, ?_⟩
    · rw [Phi_0]; ring
    · rw [Phi_1]; ring

/-! ### the nine tiles -/

noncomputable def tileF : Fin 9 → Tri := ![(upT 0 0), (dnT 0 0), (upT 1 0), (dnT 1 0), (upT 2 0), (upT 0 1), (dnT 0 1), (upT 1 1), (upT 0 2)]

theorem dj_0_1 : Disjoint (interior (upT 0 0).carrier) (interior (dnT 0 0).carrier) :=
  disj_int (disj_pq 1 (fun p q h => by have h := (up_iff 0 0 p q).mp h; linarith [h.1, h.2.1, h.2.2]) (fun p q h => by have h := (dn_iff 0 0 p q).mp h; linarith [h.1, h.2.1, h.2.2]))
theorem dj_0_2 : Disjoint (interior (upT 0 0).carrier) (interior (upT 1 0).carrier) :=
  disj_int (disj_p 1 (fun p q h => by have h := (up_iff 0 0 p q).mp h; linarith [h.1, h.2.1, h.2.2]) (fun p q h => by have h := (up_iff 1 0 p q).mp h; linarith [h.1, h.2.1, h.2.2]))
theorem dj_0_3 : Disjoint (interior (upT 0 0).carrier) (interior (dnT 1 0).carrier) :=
  disj_int (disj_p 1 (fun p q h => by have h := (up_iff 0 0 p q).mp h; linarith [h.1, h.2.1, h.2.2]) (fun p q h => by have h := (dn_iff 1 0 p q).mp h; linarith [h.1, h.2.1, h.2.2]))
theorem dj_0_4 : Disjoint (interior (upT 0 0).carrier) (interior (upT 2 0).carrier) :=
  disj_int (disj_p 1 (fun p q h => by have h := (up_iff 0 0 p q).mp h; linarith [h.1, h.2.1, h.2.2]) (fun p q h => by have h := (up_iff 2 0 p q).mp h; linarith [h.1, h.2.1, h.2.2]))
theorem dj_0_5 : Disjoint (interior (upT 0 0).carrier) (interior (upT 0 1).carrier) :=
  disj_int (disj_q 1 (fun p q h => by have h := (up_iff 0 0 p q).mp h; linarith [h.1, h.2.1, h.2.2]) (fun p q h => by have h := (up_iff 0 1 p q).mp h; linarith [h.1, h.2.1, h.2.2]))
theorem dj_0_6 : Disjoint (interior (upT 0 0).carrier) (interior (dnT 0 1).carrier) :=
  disj_int (disj_q 1 (fun p q h => by have h := (up_iff 0 0 p q).mp h; linarith [h.1, h.2.1, h.2.2]) (fun p q h => by have h := (dn_iff 0 1 p q).mp h; linarith [h.1, h.2.1, h.2.2]))
theorem dj_0_7 : Disjoint (interior (upT 0 0).carrier) (interior (upT 1 1).carrier) :=
  disj_int (disj_p 1 (fun p q h => by have h := (up_iff 0 0 p q).mp h; linarith [h.1, h.2.1, h.2.2]) (fun p q h => by have h := (up_iff 1 1 p q).mp h; linarith [h.1, h.2.1, h.2.2]))
theorem dj_0_8 : Disjoint (interior (upT 0 0).carrier) (interior (upT 0 2).carrier) :=
  disj_int (disj_q 1 (fun p q h => by have h := (up_iff 0 0 p q).mp h; linarith [h.1, h.2.1, h.2.2]) (fun p q h => by have h := (up_iff 0 2 p q).mp h; linarith [h.1, h.2.1, h.2.2]))
theorem dj_1_2 : Disjoint (interior (dnT 0 0).carrier) (interior (upT 1 0).carrier) :=
  disj_int (disj_p 1 (fun p q h => by have h := (dn_iff 0 0 p q).mp h; linarith [h.1, h.2.1, h.2.2]) (fun p q h => by have h := (up_iff 1 0 p q).mp h; linarith [h.1, h.2.1, h.2.2]))
theorem dj_1_3 : Disjoint (interior (dnT 0 0).carrier) (interior (dnT 1 0).carrier) :=
  disj_int (disj_p 1 (fun p q h => by have h := (dn_iff 0 0 p q).mp h; linarith [h.1, h.2.1, h.2.2]) (fun p q h => by have h := (dn_iff 1 0 p q).mp h; linarith [h.1, h.2.1, h.2.2]))
theorem dj_1_4 : Disjoint (interior (dnT 0 0).carrier) (interior (upT 2 0).carrier) :=
  disj_int (disj_p 1 (fun p q h => by have h := (dn_iff 0 0 p q).mp h; linarith [h.1, h.2.1, h.2.2]) (fun p q h => by have h := (up_iff 2 0 p q).mp h; linarith [h.1, h.2.1, h.2.2]))
theorem dj_1_5 : Disjoint (interior (dnT 0 0).carrier) (interior (upT 0 1).carrier) :=
  disj_int (disj_q 1 (fun p q h => by have h := (dn_iff 0 0 p q).mp h; linarith [h.1, h.2.1, h.2.2]) (fun p q h => by have h := (up_iff 0 1 p q).mp h; linarith [h.1, h.2.1, h.2.2]))
theorem dj_1_6 : Disjoint (interior (dnT 0 0).carrier) (interior (dnT 0 1).carrier) :=
  disj_int (disj_q 1 (fun p q h => by have h := (dn_iff 0 0 p q).mp h; linarith [h.1, h.2.1, h.2.2]) (fun p q h => by have h := (dn_iff 0 1 p q).mp h; linarith [h.1, h.2.1, h.2.2]))
theorem dj_1_7 : Disjoint (interior (dnT 0 0).carrier) (interior (upT 1 1).carrier) :=
  disj_int (disj_p 1 (fun p q h => by have h := (dn_iff 0 0 p q).mp h; linarith [h.1, h.2.1, h.2.2]) (fun p q h => by have h := (up_iff 1 1 p q).mp h; linarith [h.1, h.2.1, h.2.2]))
theorem dj_1_8 : Disjoint (interior (dnT 0 0).carrier) (interior (upT 0 2).carrier) :=
  disj_int (disj_q 1 (fun p q h => by have h := (dn_iff 0 0 p q).mp h; linarith [h.1, h.2.1, h.2.2]) (fun p q h => by have h := (up_iff 0 2 p q).mp h; linarith [h.1, h.2.1, h.2.2]))
theorem dj_2_3 : Disjoint (interior (upT 1 0).carrier) (interior (dnT 1 0).carrier) :=
  disj_int (disj_pq 2 (fun p q h => by have h := (up_iff 1 0 p q).mp h; linarith [h.1, h.2.1, h.2.2]) (fun p q h => by have h := (dn_iff 1 0 p q).mp h; linarith [h.1, h.2.1, h.2.2]))
theorem dj_2_4 : Disjoint (interior (upT 1 0).carrier) (interior (upT 2 0).carrier) :=
  disj_int (disj_p 2 (fun p q h => by have h := (up_iff 1 0 p q).mp h; linarith [h.1, h.2.1, h.2.2]) (fun p q h => by have h := (up_iff 2 0 p q).mp h; linarith [h.1, h.2.1, h.2.2]))
theorem dj_2_5 : Disjoint (interior (upT 1 0).carrier) (interior (upT 0 1).carrier) :=
  (disj_int (disj_p 1 (fun p q h => by have h := (up_iff 0 1 p q).mp h; linarith [h.1, h.2.1, h.2.2]) (fun p q h => by have h := (up_iff 1 0 p q).mp h; linarith [h.1, h.2.1, h.2.2]))).symm
theorem dj_2_6 : Disjoint (interior (upT 1 0).carrier) (interior (dnT 0 1).carrier) :=
  (disj_int (disj_p 1 (fun p q h => by have h := (dn_iff 0 1 p q).mp h; linarith [h.1, h.2.1, h.2.2]) (fun p q h => by have h := (up_iff 1 0 p q).mp h; linarith [h.1, h.2.1, h.2.2]))).symm
theorem dj_2_7 : Disjoint (interior (upT 1 0).carrier) (interior (upT 1 1).carrier) :=
  disj_int (disj_q 1 (fun p q h => by have h := (up_iff 1 0 p q).mp h; linarith [h.1, h.2.1, h.2.2]) (fun p q h => by have h := (up_iff 1 1 p q).mp h; linarith [h.1, h.2.1, h.2.2]))
theorem dj_2_8 : Disjoint (interior (upT 1 0).carrier) (interior (upT 0 2).carrier) :=
  (disj_int (disj_p 1 (fun p q h => by have h := (up_iff 0 2 p q).mp h; linarith [h.1, h.2.1, h.2.2]) (fun p q h => by have h := (up_iff 1 0 p q).mp h; linarith [h.1, h.2.1, h.2.2]))).symm
theorem dj_3_4 : Disjoint (interior (dnT 1 0).carrier) (interior (upT 2 0).carrier) :=
  disj_int (disj_p 2 (fun p q h => by have h := (dn_iff 1 0 p q).mp h; linarith [h.1, h.2.1, h.2.2]) (fun p q h => by have h := (up_iff 2 0 p q).mp h; linarith [h.1, h.2.1, h.2.2]))
theorem dj_3_5 : Disjoint (interior (dnT 1 0).carrier) (interior (upT 0 1).carrier) :=
  (disj_int (disj_p 1 (fun p q h => by have h := (up_iff 0 1 p q).mp h; linarith [h.1, h.2.1, h.2.2]) (fun p q h => by have h := (dn_iff 1 0 p q).mp h; linarith [h.1, h.2.1, h.2.2]))).symm
theorem dj_3_6 : Disjoint (interior (dnT 1 0).carrier) (interior (dnT 0 1).carrier) :=
  (disj_int (disj_p 1 (fun p q h => by have h := (dn_iff 0 1 p q).mp h; linarith [h.1, h.2.1, h.2.2]) (fun p q h => by have h := (dn_iff 1 0 p q).mp h; linarith [h.1, h.2.1, h.2.2]))).symm
theorem dj_3_7 : Disjoint (interior (dnT 1 0).carrier) (interior (upT 1 1).carrier) :=
  disj_int (disj_q 1 (fun p q h => by have h := (dn_iff 1 0 p q).mp h; linarith [h.1, h.2.1, h.2.2]) (fun p q h => by have h := (up_iff 1 1 p q).mp h; linarith [h.1, h.2.1, h.2.2]))
theorem dj_3_8 : Disjoint (interior (dnT 1 0).carrier) (interior (upT 0 2).carrier) :=
  (disj_int (disj_p 1 (fun p q h => by have h := (up_iff 0 2 p q).mp h; linarith [h.1, h.2.1, h.2.2]) (fun p q h => by have h := (dn_iff 1 0 p q).mp h; linarith [h.1, h.2.1, h.2.2]))).symm
theorem dj_4_5 : Disjoint (interior (upT 2 0).carrier) (interior (upT 0 1).carrier) :=
  (disj_int (disj_p 1 (fun p q h => by have h := (up_iff 0 1 p q).mp h; linarith [h.1, h.2.1, h.2.2]) (fun p q h => by have h := (up_iff 2 0 p q).mp h; linarith [h.1, h.2.1, h.2.2]))).symm
theorem dj_4_6 : Disjoint (interior (upT 2 0).carrier) (interior (dnT 0 1).carrier) :=
  (disj_int (disj_p 1 (fun p q h => by have h := (dn_iff 0 1 p q).mp h; linarith [h.1, h.2.1, h.2.2]) (fun p q h => by have h := (up_iff 2 0 p q).mp h; linarith [h.1, h.2.1, h.2.2]))).symm
theorem dj_4_7 : Disjoint (interior (upT 2 0).carrier) (interior (upT 1 1).carrier) :=
  (disj_int (disj_p 2 (fun p q h => by have h := (up_iff 1 1 p q).mp h; linarith [h.1, h.2.1, h.2.2]) (fun p q h => by have h := (up_iff 2 0 p q).mp h; linarith [h.1, h.2.1, h.2.2]))).symm
theorem dj_4_8 : Disjoint (interior (upT 2 0).carrier) (interior (upT 0 2).carrier) :=
  (disj_int (disj_p 1 (fun p q h => by have h := (up_iff 0 2 p q).mp h; linarith [h.1, h.2.1, h.2.2]) (fun p q h => by have h := (up_iff 2 0 p q).mp h; linarith [h.1, h.2.1, h.2.2]))).symm
theorem dj_5_6 : Disjoint (interior (upT 0 1).carrier) (interior (dnT 0 1).carrier) :=
  disj_int (disj_pq 2 (fun p q h => by have h := (up_iff 0 1 p q).mp h; linarith [h.1, h.2.1, h.2.2]) (fun p q h => by have h := (dn_iff 0 1 p q).mp h; linarith [h.1, h.2.1, h.2.2]))
theorem dj_5_7 : Disjoint (interior (upT 0 1).carrier) (interior (upT 1 1).carrier) :=
  disj_int (disj_p 1 (fun p q h => by have h := (up_iff 0 1 p q).mp h; linarith [h.1, h.2.1, h.2.2]) (fun p q h => by have h := (up_iff 1 1 p q).mp h; linarith [h.1, h.2.1, h.2.2]))
theorem dj_5_8 : Disjoint (interior (upT 0 1).carrier) (interior (upT 0 2).carrier) :=
  disj_int (disj_q 2 (fun p q h => by have h := (up_iff 0 1 p q).mp h; linarith [h.1, h.2.1, h.2.2]) (fun p q h => by have h := (up_iff 0 2 p q).mp h; linarith [h.1, h.2.1, h.2.2]))
theorem dj_6_7 : Disjoint (interior (dnT 0 1).carrier) (interior (upT 1 1).carrier) :=
  disj_int (disj_p 1 (fun p q h => by have h := (dn_iff 0 1 p q).mp h; linarith [h.1, h.2.1, h.2.2]) (fun p q h => by have h := (up_iff 1 1 p q).mp h; linarith [h.1, h.2.1, h.2.2]))
theorem dj_6_8 : Disjoint (interior (dnT 0 1).carrier) (interior (upT 0 2).carrier) :=
  disj_int (disj_q 2 (fun p q h => by have h := (dn_iff 0 1 p q).mp h; linarith [h.1, h.2.1, h.2.2]) (fun p q h => by have h := (up_iff 0 2 p q).mp h; linarith [h.1, h.2.1, h.2.2]))
theorem dj_7_8 : Disjoint (interior (upT 1 1).carrier) (interior (upT 0 2).carrier) :=
  (disj_int (disj_p 1 (fun p q h => by have h := (up_iff 0 2 p q).mp h; linarith [h.1, h.2.1, h.2.2]) (fun p q h => by have h := (up_iff 1 1 p q).mp h; linarith [h.1, h.2.1, h.2.2]))).symm

theorem tile_disj : Pairwise fun i j : Fin 9 => Disjoint (interior (tileF i).carrier) (interior (tileF j).carrier) := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact dj_0_1
  · exact dj_0_2
  · exact dj_0_3
  · exact dj_0_4
  · exact dj_0_5
  · exact dj_0_6
  · exact dj_0_7
  · exact dj_0_8
  · exact (dj_0_1).symm
  · exact absurd rfl hij
  · exact dj_1_2
  · exact dj_1_3
  · exact dj_1_4
  · exact dj_1_5
  · exact dj_1_6
  · exact dj_1_7
  · exact dj_1_8
  · exact (dj_0_2).symm
  · exact (dj_1_2).symm
  · exact absurd rfl hij
  · exact dj_2_3
  · exact dj_2_4
  · exact dj_2_5
  · exact dj_2_6
  · exact dj_2_7
  · exact dj_2_8
  · exact (dj_0_3).symm
  · exact (dj_1_3).symm
  · exact (dj_2_3).symm
  · exact absurd rfl hij
  · exact dj_3_4
  · exact dj_3_5
  · exact dj_3_6
  · exact dj_3_7
  · exact dj_3_8
  · exact (dj_0_4).symm
  · exact (dj_1_4).symm
  · exact (dj_2_4).symm
  · exact (dj_3_4).symm
  · exact absurd rfl hij
  · exact dj_4_5
  · exact dj_4_6
  · exact dj_4_7
  · exact dj_4_8
  · exact (dj_0_5).symm
  · exact (dj_1_5).symm
  · exact (dj_2_5).symm
  · exact (dj_3_5).symm
  · exact (dj_4_5).symm
  · exact absurd rfl hij
  · exact dj_5_6
  · exact dj_5_7
  · exact dj_5_8
  · exact (dj_0_6).symm
  · exact (dj_1_6).symm
  · exact (dj_2_6).symm
  · exact (dj_3_6).symm
  · exact (dj_4_6).symm
  · exact (dj_5_6).symm
  · exact absurd rfl hij
  · exact dj_6_7
  · exact dj_6_8
  · exact (dj_0_7).symm
  · exact (dj_1_7).symm
  · exact (dj_2_7).symm
  · exact (dj_3_7).symm
  · exact (dj_4_7).symm
  · exact (dj_5_7).symm
  · exact (dj_6_7).symm
  · exact absurd rfl hij
  · exact dj_7_8
  · exact (dj_0_8).symm
  · exact (dj_1_8).symm
  · exact (dj_2_8).symm
  · exact (dj_3_8).symm
  · exact (dj_4_8).symm
  · exact (dj_5_8).symm
  · exact (dj_6_8).symm
  · exact (dj_7_8).symm
  · exact absurd rfl hij

theorem cover_pt (p q : ℝ) (h0 : 0 ≤ p) (h1 : 0 ≤ q) (h2 : p + q ≤ 3) : ∃ i : Fin 9, Phi p q ∈ (tileF i).carrier := by
  by_cases a1 : p ≤ 1 <;> by_cases a2 : p ≤ 2 <;> by_cases b1 : q ≤ 1 <;> by_cases b2 : q ≤ 2 <;>
    by_cases c1 : p + q ≤ 1 <;> by_cases c2 : p + q ≤ 2 <;>
  first
  | exact ⟨0, (up_iff 0 0 p q).mpr ⟨by linarith, by linarith, by linarith⟩⟩
  | exact ⟨1, (dn_iff 0 0 p q).mpr ⟨by linarith, by linarith, by linarith⟩⟩
  | exact ⟨2, (up_iff 1 0 p q).mpr ⟨by linarith, by linarith, by linarith⟩⟩
  | exact ⟨3, (dn_iff 1 0 p q).mpr ⟨by linarith, by linarith, by linarith⟩⟩
  | exact ⟨4, (up_iff 2 0 p q).mpr ⟨by linarith, by linarith, by linarith⟩⟩
  | exact ⟨5, (up_iff 0 1 p q).mpr ⟨by linarith, by linarith, by linarith⟩⟩
  | exact ⟨6, (dn_iff 0 1 p q).mpr ⟨by linarith, by linarith, by linarith⟩⟩
  | exact ⟨7, (up_iff 1 1 p q).mpr ⟨by linarith, by linarith, by linarith⟩⟩
  | exact ⟨8, (up_iff 0 2 p q).mpr ⟨by linarith, by linarith, by linarith⟩⟩

/-! ### the big triangle -/

noncomputable def triPoly : ConvPoly 3 where
  v := ![Phi 0 0, Phi 3 0, Phi 0 3]
  three_le := le_refl 3
  left := by
    have hh := iT_pos
    intro i j hji hji1
    fin_cases i <;> fin_cases j <;>
      first | (exfalso; revert hji hji1; decide) | (simp [cross2, Phi, mkPt]; nlinarith [hh])

theorem tri_iff (p q : ℝ) : Phi p q ∈ triPoly.carrier ↔ 0 ≤ p ∧ 0 ≤ q ∧ p + q ≤ 3 := by
  have hh := iT_pos
  constructor
  · intro h
    have h0 : 0 ≤ cross2 (Phi 3 0 - Phi 0 0) (Phi p q - Phi 0 0) := h 0
    have h1 : 0 ≤ cross2 (Phi 0 3 - Phi 3 0) (Phi p q - Phi 3 0) := h 1
    have h2 : 0 ≤ cross2 (Phi 0 0 - Phi 0 3) (Phi p q - Phi 0 3) := h 2
    simp [cross2, Phi_0, Phi_1] at h0 h1 h2
    refine ⟨?_, ?_, ?_⟩ <;> nlinarith
  · rintro ⟨h0, h1, h2⟩ i
    fin_cases i
    · show 0 ≤ cross2 (Phi 3 0 - Phi 0 0) (Phi p q - Phi 0 0)
      simp [cross2, Phi_0, Phi_1]; nlinarith
    · show 0 ≤ cross2 (Phi 0 3 - Phi 3 0) (Phi p q - Phi 3 0)
      simp [cross2, Phi_0, Phi_1]; nlinarith
    · show 0 ≤ cross2 (Phi 0 0 - Phi 0 3) (Phi p q - Phi 0 3)
      simp [cross2, Phi_0, Phi_1]; nlinarith

/-! ### congruence of the tiles to the model -/

noncomputable def qM : Tri := ct 0 0 1 0 (1 / 2) iT hDe

theorem ctQ_iso {g0 g1 u0 u1 w0 w1 : ℝ} (hD : u0 * w1 - u1 * w0 ≠ 0)
    (hu : u0 ^ 2 + u1 ^ 2 = 1) (hw : w0 ^ 2 + w1 ^ 2 = 1) (huw : u0 * w0 + u1 * w1 = 1 / 2) :
    ∃ f : Plane ≃ᵢ Plane, ∀ k, f ((ct g0 g1 u0 u1 w0 w1 hD).pts k) = qM.pts k := by
  have hh := iT_sq
  refine iso_of_dist3 ?_ ?_ ?_
  · show dist (mkPt (g0 + u0) (g1 + u1)) (mkPt (g0 + w0) (g1 + w1)) = dist (mkPt (0 + 1) (0 + 0)) (mkPt (0 + 1 / 2) (0 + iT))
    refine Erdos634.SssCongruent.dist_of_sq ?_
    rw [sqd_mk, sqd_mk]; nlinarith
  · show dist (mkPt (g0 + w0) (g1 + w1)) (mkPt g0 g1) = dist (mkPt (0 + 1 / 2) (0 + iT)) (mkPt 0 0)
    refine Erdos634.SssCongruent.dist_of_sq ?_
    rw [sqd_mk, sqd_mk]; nlinarith
  · show dist (mkPt g0 g1) (mkPt (g0 + u0) (g1 + u1)) = dist (mkPt 0 0) (mkPt (0 + 1) (0 + 0))
    refine Erdos634.SssCongruent.dist_of_sq ?_
    rw [sqd_mk, sqd_mk]; nlinarith

theorem up_iso (a b : ℝ) : ∃ f : Plane ≃ᵢ Plane, ∀ k, f ((upT a b).pts k) = qM.pts k :=
  ctQ_iso hDe (by norm_num) (by have := iT_sq; nlinarith) (by norm_num)

theorem dn_iso (a b : ℝ) : ∃ f : Plane ≃ᵢ Plane, ∀ k, f ((dnT a b).pts k) = qM.pts k :=
  ctQ_iso hDe' (by norm_num) (by have := iT_sq; nlinarith) (by norm_num)

theorem tile_iso (i : Fin 9) : ∃ f : Plane ≃ᵢ Plane, ∀ k, f ((tileF i).pts k) = qM.pts k := by
  fin_cases i <;> first | exact up_iso _ _ | exact dn_iso _ _

theorem model_angle (w : Fin 3) : angleAt qM w = Real.pi / 3 := by
  have hh := iT_sq
  have hs := iT_pos
  have c3 : Real.cos (Real.pi / 3) = 1 / 2 := Real.cos_pi_div_three
  have hp := Real.pi_pos
  fin_cases w
  · show EuclideanGeometry.angle (mkPt (0 + 1 / 2) (0 + iT)) (mkPt (0 + 1) (0 + 0)) (mkPt 0 0) = _
    exact angle_mk _ _ _ _ _ _ 1 1 _ one_pos one_pos (by positivity) (by linarith) (by nlinarith) (by norm_num)
      (by rw [c3]; norm_num)
  · show EuclideanGeometry.angle (mkPt 0 0) (mkPt (0 + 1 / 2) (0 + iT)) (mkPt (0 + 1) (0 + 0)) = _
    exact angle_mk _ _ _ _ _ _ 1 1 _ one_pos one_pos (by positivity) (by linarith) (by nlinarith) (by nlinarith)
      (by rw [c3]; nlinarith)
  · show EuclideanGeometry.angle (mkPt (0 + 1) (0 + 0)) (mkPt 0 0) (mkPt (0 + 1 / 2) (0 + iT)) = _
    exact angle_mk _ _ _ _ _ _ 1 1 _ one_pos one_pos (by positivity) (by linarith) (by norm_num) (by nlinarith)
      (by rw [c3]; norm_num)

/-! ### the dissection and the polygon tiling -/

noncomputable def triC : CongruentRegionDissection 9 where
  region := triPoly.carrier
  tile := tileF
  covers := by
    ext x
    obtain ⟨p, q, rfl⟩ := exists_lat x
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨i, hi⟩
      rw [tri_iff]
      fin_cases i
      · have h := (up_iff 0 0 p q).mp hi; refine ⟨by linarith [h.1, h.2.1, h.2.2], by linarith [h.1, h.2.1, h.2.2], by linarith [h.1, h.2.1, h.2.2]⟩
      · have h := (dn_iff 0 0 p q).mp hi; refine ⟨by linarith [h.1, h.2.1, h.2.2], by linarith [h.1, h.2.1, h.2.2], by linarith [h.1, h.2.1, h.2.2]⟩
      · have h := (up_iff 1 0 p q).mp hi; refine ⟨by linarith [h.1, h.2.1, h.2.2], by linarith [h.1, h.2.1, h.2.2], by linarith [h.1, h.2.1, h.2.2]⟩
      · have h := (dn_iff 1 0 p q).mp hi; refine ⟨by linarith [h.1, h.2.1, h.2.2], by linarith [h.1, h.2.1, h.2.2], by linarith [h.1, h.2.1, h.2.2]⟩
      · have h := (up_iff 2 0 p q).mp hi; refine ⟨by linarith [h.1, h.2.1, h.2.2], by linarith [h.1, h.2.1, h.2.2], by linarith [h.1, h.2.1, h.2.2]⟩
      · have h := (up_iff 0 1 p q).mp hi; refine ⟨by linarith [h.1, h.2.1, h.2.2], by linarith [h.1, h.2.1, h.2.2], by linarith [h.1, h.2.1, h.2.2]⟩
      · have h := (dn_iff 0 1 p q).mp hi; refine ⟨by linarith [h.1, h.2.1, h.2.2], by linarith [h.1, h.2.1, h.2.2], by linarith [h.1, h.2.1, h.2.2]⟩
      · have h := (up_iff 1 1 p q).mp hi; refine ⟨by linarith [h.1, h.2.1, h.2.2], by linarith [h.1, h.2.1, h.2.2], by linarith [h.1, h.2.1, h.2.2]⟩
      · have h := (up_iff 0 2 p q).mp hi; refine ⟨by linarith [h.1, h.2.1, h.2.2], by linarith [h.1, h.2.1, h.2.2], by linarith [h.1, h.2.1, h.2.2]⟩
    · intro h
      rw [tri_iff] at h
      exact cover_pt p q h.1 h.2.1 h.2.2
  interiors_disjoint := tile_disj
  model := qM
  tiles_congruent := by
    intro i
    obtain ⟨f, hf⟩ := tile_iso i
    exact ⟨f, Equiv.refl _, hf⟩

noncomputable def triTiling : PolyTiling 9 3 where
  C := triC
  P := triPoly
  region_eq := rfl

/-! ### regularity -/

def labF : Fin 9 → Fin 3 → Fin 3 := ![![0, 1, 2], ![0, 2, 1], ![2, 0, 1], ![0, 1, 2], ![2, 1, 0], ![0, 1, 2], ![2, 1, 0], ![0, 2, 1], ![1, 2, 0]]

noncomputable def idxF (i : Fin 9) : Equiv.Perm (Fin 3) := Equiv.ofBijective (labF i) (by fin_cases i <;> decide)

def cz : Fin 9 → Fin 3 → ℤ × ℤ := ![![(1, 0), (0, 1), (0, 0)], ![(0, 1), (1, 0), (1, 1)], ![(2, 0), (1, 1), (1, 0)], ![(1, 1), (2, 0), (2, 1)], ![(3, 0), (2, 1), (2, 0)], ![(1, 1), (0, 2), (0, 1)], ![(0, 2), (1, 1), (1, 2)], ![(2, 1), (1, 2), (1, 1)], ![(1, 2), (0, 3), (0, 2)]]

theorem tile_pts (i : Fin 9) (v : Fin 3) : (tileF i).pts v = Phi ((cz i v).1 : ℝ) ((cz i v).2 : ℝ) := by
  fin_cases i <;> fin_cases v <;>
    simp [tileF, cz, upT, dnT, ct, Phi] <;>
    refine mkPt_congr ?_ ?_ <;> ring

def ptsS : Finset (ℤ × ℤ) := {(0, 0), (1, 0), (2, 0), (3, 0), (0, 1), (1, 1), (2, 1), (0, 2), (1, 2), (0, 3)}

theorem cz_mem : ∀ i v, cz i v ∈ ptsS := by decide

theorem cnt_eq (m n : ℤ) :
    ((Finset.univ : Finset (Fin 9 × Fin 3)).filter (fun x => cz x.1 x.2 = (m, n) ∧ labF x.1 x.2 = 0)).card =
    ((Finset.univ : Finset (Fin 9 × Fin 3)).filter (fun x => cz x.1 x.2 = (m, n) ∧ labF x.1 x.2 = 1)).card := by
  by_cases hS : (m, n) ∈ ptsS
  · simp only [ptsS, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hS
    rcases hS with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  · have e : ∀ l : Fin 3, ((Finset.univ : Finset (Fin 9 × Fin 3)).filter (fun x => cz x.1 x.2 = (m, n) ∧ labF x.1 x.2 = l)) = ∅ :=
      fun l => Finset.filter_eq_empty_iff.mpr (fun x _ h => hS (h.1 ▸ cz_mem x.1 x.2))
    rw [e 0, e 1]

theorem tri_regular : RegularPQ triC := by
  refine ⟨idxF, ?_, ?_⟩
  · intro i v
    obtain ⟨f, hf⟩ := tile_iso i
    have h1 := angleAt_of_iso' f hf v
    show angleAt qM (idxF i v) = angleAt (tileF i) v
    calc angleAt qM (idxF i v) = Real.pi / 3 := model_angle _
      _ = angleAt qM v := (model_angle v).symm
      _ = angleAt (tileF i) v := h1
  · intro X
    obtain ⟨a, b, rfl⟩ := exists_lat X
    have key : ∀ l : Fin 3, cntR triC idxF (Phi a b) l =
        ((Finset.univ : Finset (Fin 9 × Fin 3)).filter
          (fun x => ((cz x.1 x.2).1 : ℝ) = a ∧ ((cz x.1 x.2).2 : ℝ) = b ∧ labF x.1 x.2 = l)).card := by
      intro l
      unfold cntR
      congr 1
      apply Finset.filter_congr
      intro x _
      show (tileF x.1).pts x.2 = Phi a b ∧ idxF x.1 x.2 = l ↔ _
      rw [tile_pts, Phi_eq_iff]
      have : idxF x.1 x.2 = labF x.1 x.2 := rfl
      rw [this]; tauto
    rw [key 0, key 1]
    by_cases hz : ∃ m n : ℤ, a = m ∧ b = n
    · obtain ⟨m, n, rfl, rfl⟩ := hz
      have e : ∀ l : Fin 3, ((Finset.univ : Finset (Fin 9 × Fin 3)).filter
          (fun x => ((cz x.1 x.2).1 : ℝ) = (m : ℝ) ∧ ((cz x.1 x.2).2 : ℝ) = (n : ℝ) ∧ labF x.1 x.2 = l)) =
          (Finset.univ : Finset (Fin 9 × Fin 3)).filter (fun x => cz x.1 x.2 = (m, n) ∧ labF x.1 x.2 = l) := by
        intro l
        apply Finset.filter_congr
        intro x _
        simp only [Prod.ext_iff, Int.cast_inj, and_assoc]
      rw [e 0, e 1]; exact cnt_eq m n
    · have e : ∀ l : Fin 3, ((Finset.univ : Finset (Fin 9 × Fin 3)).filter
          (fun x => ((cz x.1 x.2).1 : ℝ) = a ∧ ((cz x.1 x.2).2 : ℝ) = b ∧ labF x.1 x.2 = l)) = ∅ :=
        fun l => Finset.filter_eq_empty_iff.mpr (fun x _ h => hz ⟨_, _, h.1.symm, h.2.1.symm⟩)
      rw [e 0, e 1]

theorem tri_side (i : Fin 3) : triPoly.side i = 3 := by
  have hh := iT_sq
  unfold ConvPoly.side
  fin_cases i
  · show dist (mkPt (0 + 0 / 2) (0 * iT)) (mkPt (3 + 0 / 2) (0 * iT)) = 3
    exact dist_mk _ _ _ _ _ (by norm_num) (by nlinarith)
  · show dist (mkPt (3 + 0 / 2) (0 * iT)) (mkPt (0 + 3 / 2) (3 * iT)) = 3
    exact dist_mk _ _ _ _ _ (by norm_num) (by nlinarith)
  · show dist (mkPt (0 + 3 / 2) (3 * iT)) (mkPt (0 + 0 / 2) (0 * iT)) = 3
    exact dist_mk _ _ _ _ _ (by norm_num) (by nlinarith)

theorem tri_concl4 : Concl4 triC triPoly := by
  refine ⟨rfl, fun i => by rw [tri_side, tri_side], Or.inl (model_angle 2), ?_⟩
  have h : ∀ w, Real.sin (angleAt triC.model w) = Real.sin (Real.pi / 3) := fun w => by
    have : angleAt triC.model w = Real.pi / 3 := model_angle w
    rw [this]
  refine ⟨?_, ?_, ?_⟩ <;> rw [h, h] <;> exact ⟨1, 1, one_pos, one_pos, by ring⟩

/-- Existence of a regular tiling attaining conclusion (iv) of Theorem 2.1. -/
theorem exists_concl4 : ∃ T : PolyTiling 9 3, RegularPQ T.C ∧ Concl4 T.C T.P := ⟨triTiling, tri_regular, tri_concl4⟩

end Erdos634.Laczkovich9z

#print axioms Erdos634.Laczkovich9z.exists_concl4

