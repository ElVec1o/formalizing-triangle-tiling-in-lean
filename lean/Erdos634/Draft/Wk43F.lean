import Erdos634.Draft.Wk43C
import Erdos634.Draft.Wk43D3
import Erdos634.Draft.Wk43E2
import Erdos634.Draft.Wk43E3

/-!
# Wk43F: DCG 48 (2012), Theorem 2.1, case (viii), existence

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  No label is raised by this file.
Credit: Miklos Laczkovich (Discrete Comput. Geom. 48 (2012) 330-372, Theorem 2.1 (viii) and its existence proof p. 336: "Since A is rational and each angle of A equals
pi/3 or 2pi/3, it follows that A can be decomposed into congruent regular triangles. We can decompose each of these triangles into three triangles of angles alpha, beta,
gamma. It is clear that we can label the acute angles of these triangles with alpha and beta in such a way that we obtain a regular tiling"); framework `LaczFormalThm21Def`: Beeson, Beeson-Zhang.

PRINTED STATEMENT (p. 334, sentence before (i)): in each case (with the possible exception of (ix)), whenever the polygon `A` and the angles `alpha, beta, gamma` satisfy the
conditions of the case, `A` has a regular tiling with congruent triangles of angles `alpha, beta, gamma`.  Case (viii): `A` is a rational `N`-gon with `N <= 6`, each angle of `A`
equals `pi/3` or `2pi/3`, `alpha = beta = pi/6` and `gamma = 2pi/3`.

LEAN (`thm21_exist_viii`): `P : ConvPoly M` (`M <= 6`), `RationalPoly P` (sides pairwise commensurable), every angle `pi/3` or `2 pi/3`, reals `alpha = beta = pi/6`, `gamma = 2pi/3`:
there is a `PolyTiling N M` of `P` (`T.P = P`, `T.C.region = P.carrier`) that is `RegularPQ` (at every point the number of corners labelled `alpha` equals the number labelled `beta`),
whose model has the angles `alpha, beta, gamma` at the vertices `0, 1, 2`, and `Concl8` holds.
-/

open Erdos634.Geometry Erdos634.CertCoord Erdos634.Draft.LaczFormal.Thm21 Erdos634.Draft.Wk36 Erdos634.Laczkovich9z3 Erdos634.RegionDissection
  Erdos634.TilePlacement

namespace Erdos634.Draft.Wk43

theorem union_cells_eq {M : ℕ} [NeZero M] {P : ConvPoly M} {u w : Plane} {ε : ℝ} (L : LatD P u w ε) (B : ℕ)
    (hB : ∀ p q : ℝ, InR L.a L.b L.c p q → |p| ≤ B ∧ |q| ≤ B)
    (hst : ∃ p0 q0 : ℝ, ∀ j, ((L.c j : ℤ) : ℝ) < (L.a j : ℝ) * q0 - (L.b j : ℝ) * p0) :
    (⋃ cell ∈ (cellsIn L.a L.b L.c B).toList, cellSet L.F (P.v 0) cell) = P.carrier := by
  have hK := L.F.K
  ext x
  simp only [Set.mem_iUnion, exists_prop, Finset.mem_toList]
  obtain ⟨p, q, hx⟩ := exists_pq hK (P.v 0) x
  subst hx
  constructor
  · rintro ⟨cell, hcell, hm⟩
    rw [cellSet, cellPoly_mem] at hm
    rw [mem_cellsIn] at hcell
    rw [carrier_pq L]
    exact fun j => cellOK_form (L.a j) (L.b j) (L.c j) (L.hD j) cell.1 cell.2.1 cell.2.2 p q (fun k => hcell.2 j k) hm
  · intro hx
    rw [carrier_pq L] at hx
    obtain ⟨cell, hcell, hm⟩ := cover_R L.a L.b L.c L.hD B hB hst p q hx
    exact ⟨cell, hcell, by rw [cellSet, cellPoly_mem]; exact hm⟩

theorem thm21_exist_viii {M : ℕ} [NeZero M] (P : ConvPoly M) (hM : M ≤ 6) (hrat : RationalPoly P)
    (hang : ∀ i, P.angle i = Real.pi / 3 ∨ P.angle i = 2 * Real.pi / 3)
    (α β γ : ℝ) (hα : α = Real.pi / 6) (hβ : β = Real.pi / 6) (hγ : γ = 2 * Real.pi / 3) :
    ∃ (N : ℕ) (T : PolyTiling N M), T.P = P ∧ RegularPQ T.C ∧
      angleAt T.C.model 0 = α ∧ angleAt T.C.model 1 = β ∧ angleAt T.C.model 2 = γ ∧ Concl8 T.C T.P := by
  obtain ⟨u, w, ε, ⟨L⟩⟩ := lattice_data P hrat hang
  obtain ⟨B, hB⟩ := bounded_box L
  have hB' : ∀ p q : ℝ, InR L.a L.b L.c p q → |p| ≤ B ∧ |q| ≤ B := fun p q h => hB p q ((carrier_pq L p q).mpr h)
  have hst := strict_point L
  obtain ⟨Cc, -, -, d12, d20, b0, b1, b2⟩ := cellDiss_data L.F (P.v 0) false 0 0
  have hnod : (cellsIn L.a L.b L.c B).toList.Nodup := Finset.nodup_toList _
  have hpair := hnod.imp (fun {c1 c2} h => disj_cells L.F (P.v 0) c1 c2 h)
  obtain ⟨N, C, hmod, hreg, hR⟩ := assemble_list L.F (P.v 0) Cc.model d12 d20 b0 b1 b2 _ hpair
  have hregion : C.region = P.carrier := by rw [hreg]; exact union_cells_eq L B hB' hst
  refine ⟨N, ⟨C, P, hregion⟩, rfl, hR, ?_, ?_, ?_, ?_⟩
  · show angleAt C.model 0 = α
    rw [hmod, b0, hα]
  · show angleAt C.model 1 = β
    rw [hmod, b1, hβ]
  · show angleAt C.model 2 = γ
    rw [hmod, b2, hγ]
  · refine ⟨hrat, hM, hang, ?_, ?_, ?_⟩
    · show angleAt C.model 0 = Real.pi / 6
      rw [hmod, b0]
    · show angleAt C.model 1 = Real.pi / 6
      rw [hmod, b1]
    · show angleAt C.model 2 = 2 * Real.pi / 3
      rw [hmod, b2]

end Erdos634.Draft.Wk43

#print axioms Erdos634.Draft.Wk43.union_cells_eq
#print axioms Erdos634.Draft.Wk43.thm21_exist_viii
