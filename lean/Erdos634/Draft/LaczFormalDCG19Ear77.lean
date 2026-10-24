-- Draft/LaczFormalDCG19Ear77.lean -- H2 (algebra): the exterior-angle defect `phi d = π - d` on `0 < d < 2π` (else 0), its additivity law `phi_add`,
--   additivity of `dens` over `unionRegion` (`dens_union`) and the resulting union law for the total defect `PHIV`.
-- NOTE, UNAUDITED.  Credit: Laczkovich (DCG 19 (1998), Thm 4), Beeson-Zhang.
import Erdos634.Draft.LaczFormalDCG19Ear76

open scoped Classical
open MeasureTheory Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal.Graph Erdos634.Draft.LaczFormal.Thm21 Erdos634.TilePlacement Erdos634.Draft.LaczFormal.RG
open Erdos634.Draft.LaczFormal4

namespace Erdos634.Draft.LaczFormal4E

/-- exterior-angle defect of a local density -/
noncomputable def phi (d : ℝ) : ℝ := if 0 < d ∧ d < 2 * Real.pi then Real.pi - d else 0

theorem phi_add (d1 d2 : ℝ) (h1 : 0 ≤ d1) (h2 : 0 ≤ d2) (h : d1 + d2 ≤ 2 * Real.pi) :
    phi (d1 + d2) = phi d1 + phi d2 - Real.pi * (if 0 < d1 ∧ 0 < d2 ∧ d1 + d2 < 2 * Real.pi then 1 else 0) := by
  have hpi := Real.pi_pos
  by_cases a1 : 0 < d1
  · by_cases a2 : 0 < d2
    · have b1 : d1 < 2 * Real.pi := by linarith
      have b2 : d2 < 2 * Real.pi := by linarith
      have e1 : phi d1 = Real.pi - d1 := by unfold phi; rw [if_pos ⟨a1, b1⟩]
      have e2 : phi d2 = Real.pi - d2 := by unfold phi; rw [if_pos ⟨a2, b2⟩]
      by_cases c : d1 + d2 < 2 * Real.pi
      · have e3 : phi (d1 + d2) = Real.pi - (d1 + d2) := by unfold phi; rw [if_pos ⟨by linarith, c⟩]
        rw [e1, e2, e3, if_pos ⟨a1, a2, c⟩]; ring
      · have e3 : phi (d1 + d2) = 0 := by unfold phi; rw [if_neg (fun hh => c hh.2)]
        have : d1 + d2 = 2 * Real.pi := le_antisymm h (not_lt.mp c)
        rw [e1, e2, e3, if_neg (fun hh => c hh.2.2)]; linarith
    · have : d2 = 0 := le_antisymm (not_lt.mp a2) h2
      subst this
      have : phi 0 = 0 := by unfold phi; rw [if_neg (fun hh => lt_irrefl _ hh.1)]
      rw [this, add_zero, if_neg (fun hh => a2 hh.2.1)]; ring
  · have : d1 = 0 := le_antisymm (not_lt.mp a1) h1
    subst this
    have : phi 0 = 0 := by unfold phi; rw [if_neg (fun hh => lt_irrefl _ hh.1)]
    rw [this, zero_add, if_neg (fun hh => a1 hh.1)]; ring

theorem dens_union {M N : ℕ} (R1 : RegionDissection M) (R2 : RegionDissection N)
    (hdisj : Disjoint (interior R1.region) (interior R2.region)) (X : Plane) :
    dens (unionRegion R1 R2 hdisj) X = dens R1 X + dens R2 X := by
  unfold dens
  rw [Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl (fun i _ => ?_); rw [unionRegion_tile_left]
  · refine Finset.sum_congr rfl (fun i _ => ?_); rw [unionRegion_tile_right]

theorem phi_dens_zero {N : ℕ} (E : RegionDissection N) (hN : 0 < N) (X : Plane) (hX : X ∉ vtxSet E) : phi (dens E X) = 0 := by
  obtain ⟨n, hn⟩ := dens_mul_pi E X hX
  have h2 := dens_le E hN X
  have hpi := Real.pi_pos
  unfold phi
  rw [hn] at h2 ⊢
  split_ifs with h
  · have h3 : (n : ℝ) < 2 := by nlinarith [h.2]
    have h4 : (0 : ℝ) < n := by nlinarith [h.1]
    have h5 : n < 2 := by exact_mod_cast h3
    have h6 : 0 < n := by exact_mod_cast h4
    have : n = 1 := by omega
    subst this; simp
  · rfl

end Erdos634.Draft.LaczFormal4E
