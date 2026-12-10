import Mathlib
import Erdos634.Draft.Wk65B
import Erdos634.Draft.LaczFormalDCG19Ear95

/-!
# Wk65C: the angle sum `(n - 2) pi` of a simple polygon with proper corners (atom T3-0c, the fact L2)

NOTE / UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  Credit: M. Laczkovich (DCG 19 (1998), Theorem 3 proof: `(n-2) pi = P delta + R gamma`),
Beeson-Zhang (corpus `exists_dissection_phi_vtx`, the ear/diagonal triangulation with every tile vertex a polygon vertex and total defect `>= 2 pi`).
* `sum_vc_tile`: the corner angles of one tile add up to `pi` over any finite set containing its vertices.
* `sum_dens_ge`: `N pi <= sum_{X in vtxSet E} dens E X` (each tile contributes its three corner angles).
* `angle_sum_loop`: for a counterclockwise `SimpleLoop (m + 3)` with proper corners, `sum_j intAngle P.v j = (m + 1) pi`.
  Both inequalities: `>=` from `sum_dens_ge` for the ear triangulation `E` (`N + 2 = m + 3`, `vtxSet E` = the vertices of `P`, `dens E (v j) = intAngle j` by `Wk65.dens_corner`),
  `<=` from the defect `2 pi <= PHI E = sum_j (pi - intAngle j)`.
-/

namespace Erdos634.Draft.Wk65

open scoped Classical Fin.NatCast
open MeasureTheory
open Erdos634.Geometry Erdos634.RegionDissection Erdos634.TilePlacement
open Erdos634.Draft.LaczFormal4 Erdos634.Draft.LaczFormal4E Erdos634.Draft.Wk48
open Erdos634.Draft.LaczFormal.RG
open Erdos634.Draft.Wk25Shoe (shoe)

theorem sum_vc_tile (T : Tri) (V : Finset Plane) (hV : ∀ k, T.pts k ∈ V) :
    ∑ X ∈ V, Erdos634.KConj.vc T X = Real.pi := by
  unfold Erdos634.KConj.vc
  rw [Finset.sum_comm]
  have : ∀ v : Fin 3, (∑ X ∈ V, if T.pts v = X then T.angleAt v else 0) = T.angleAt v := by
    intro v
    rw [Finset.sum_ite_eq, if_pos (hV v)]
  simp only [this]
  rw [Fin.sum_univ_three]
  exact Erdos634.Draft.LaczFormal.angleAt_sum T

theorem vc_le_localAngle (T : Tri) (X : Plane) : Erdos634.KConj.vc T X ≤ T.localAngle X := by
  by_cases h : ∃ v, T.pts v = X
  · obtain ⟨v, rfl⟩ := h
    exact (Erdos634.KConj.vc_of_vertex T v).le
  · push_neg at h
    rw [Erdos634.KConj.vc_of_nonvertex T X (fun v hv => h v hv.symm)]
    exact T.localAngle_nonneg X

theorem sum_dens_ge {N : ℕ} (E : RegionDissection N) : (N : ℝ) * Real.pi ≤ ∑ X ∈ vtxSet E, dens E X := by
  have h1 : ∑ X ∈ vtxSet E, ∑ i, Erdos634.KConj.vc (E.tile i) X ≤ ∑ X ∈ vtxSet E, dens E X :=
    Finset.sum_le_sum (fun X _ => Finset.sum_le_sum (fun i _ => vc_le_localAngle _ X))
  have h2 : ∑ X ∈ vtxSet E, ∑ i, Erdos634.KConj.vc (E.tile i) X = (N : ℝ) * Real.pi := by
    rw [Finset.sum_comm]
    have : ∀ i, ∑ X ∈ vtxSet E, Erdos634.KConj.vc (E.tile i) X = Real.pi := fun i =>
      sum_vc_tile (E.tile i) _ (fun k => mem_vtxSet.mpr ⟨i, k, rfl⟩)
    simp only [this]
    simp
  linarith

theorem angle_sum_loop {m : ℕ} (P : SimpleLoop (m + 3)) (hs : 0 < shoe P.v)
    (hcorner : ∀ i : Fin (m + 3), oriP (P.v (i - 1)) (P.v i) (P.v (i + 1)) ≠ 0) :
    ∑ j, intAngle P.v j = ((m : ℝ) + 1) * Real.pi := by
  have hpi := Real.pi_pos
  have hinj : Function.Injective P.v := Erdos634.Draft.Wk47I.inj_of_corner P hcorner
  obtain ⟨N, E, hN, hE, hphi, hvt⟩ := exists_dissection_phi_vtx (m + 3) (by omega) P hinj
  have hN0 : 0 < N := by omega
  have hNr : (N : ℝ) = (m : ℝ) + 1 := by
    have : N = m + 1 := by omega
    rw [this]; push_cast; ring
  have hdens : ∀ j, dens E (P.v j) = intAngle P.v j := fun j => dens_corner E hN0 P hs hcorner hE j
  have hmem : ∀ j, P.v j ∈ vtxSet E := by
    intro j
    obtain ⟨h0, h1, h2⟩ := intAngle_bounds P.v j (hcorner j)
    exact cornerSet_sub_vtxSet E hN0 ((mem_cornerSet E _).mpr (by rw [hdens]; exact ⟨h0, h1, h2⟩))
  have himg : vtxSet E = Finset.univ.image P.v := by
    ext X
    constructor
    · intro hX
      obtain ⟨i, hi⟩ := hvt X hX
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩
    · intro hX
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hX
      exact hmem i
  have hsumD : ∑ X ∈ vtxSet E, dens E X = ∑ j, intAngle P.v j := by
    rw [himg, Finset.sum_image (fun a _ b _ h => hinj h)]
    exact Finset.sum_congr rfl (fun j _ => hdens j)
  have hlow := sum_dens_ge E
  rw [hsumD, hNr] at hlow
  have hPHI : PHI E = ∑ j, (Real.pi - intAngle P.v j) := by
    unfold PHI PHIV
    rw [himg, Finset.sum_image (fun a _ b _ h => hinj h)]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    obtain ⟨h0, h1, -⟩ := intAngle_bounds P.v j (hcorner j)
    rw [hdens]
    unfold phi
    rw [if_pos ⟨h0, h1⟩]
  rw [hPHI, Finset.sum_sub_distrib] at hphi
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hphi
  push_cast at hphi
  apply le_antisymm
  · nlinarith
  · exact hlow

end Erdos634.Draft.Wk65

#print axioms Erdos634.Draft.Wk65.sum_dens_ge
#print axioms Erdos634.Draft.Wk65.angle_sum_loop
