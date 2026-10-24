-- Draft/LaczFormalDCG19Ear93.lean -- `normalize_ccw2` (Ear73 with range preserved) and `tri_dissection_vtx` (Ear90 with: every tile vertex is a polygon vertex).
-- NOTE, UNAUDITED.  Credit: Laczkovich (DCG 19 (1998), Thm 4), Beeson-Zhang.
import Erdos634.Draft.LaczFormalDCG19Ear92

open scoped Classical
open Erdos634.Geometry Erdos634.RegionDissection
open Erdos634.Draft.LaczFormal4
open Fin.NatCast
open Erdos634.Draft.LaczFormal.WN (windP wind turnSum angStep edgeSetP)
open Erdos634.Draft.LaczFormal.RG (vtxSet)
local notation "tC" => Erdos634.Draft.LaczFormal.WN.toC

namespace Erdos634.Draft.LaczFormal4E

theorem normalize_ccw2 {m : ℕ} (P : SimpleLoop (m + 3)) (hinjP : Function.Injective P.v) :
    ∃ P' : SimpleLoop (m + 3), Set.range P'.v = Set.range P.v ∧ loopRegion P' = loopRegion P ∧ (Function.Injective P.v → Function.Injective P'.v) ∧ (∀ x, parF P'.v x = parF P.v x) ∧
      0 < oriP (VNL P' (m + 2)) (VNL P' 0) (VNL P' 1) ∧
      (∀ i : Fin (m + 3), (VNL P' 0) 0 ≤ (P'.v i) 0) ∧
      (∀ j : ℕ, j < m + 3 → (VNL P' 0) 0 < (VNL P' j) 0 ∨ ((VNL P' 0) 0 = (VNL P' j) 0 ∧ (VNL P' 0) 1 ≤ (VNL P' j) 1)) := by
  obtain ⟨P1, hP1, hreg1, hrg1, hinj1, hlex⟩ := exists_lexmin_reg2 P
  have hlexN : ∀ j : ℕ, j < m + 3 → (VNL P1 0) 0 < (VNL P1 j) 0 ∨ ((VNL P1 0) 0 = (VNL P1 j) 0 ∧ (VNL P1 0) 1 ≤ (VNL P1 j) 1) := by
    intro j _; exact hlex (j : Fin (m + 3))
  have hne := nondeg_lexmin' P1 (hinj1 hinjP) hlexN
  have hfin : ∀ (Q : SimpleLoop (m + 3)), (∀ x, parF Q.v x = parF P.v x) → loopRegion Q = loopRegion P → Set.range Q.v = Set.range P.v →
      (Function.Injective P.v → Function.Injective Q.v) → 0 < oriP (VNL Q (m + 2)) (VNL Q 0) (VNL Q 1) →
      (∀ i : Fin (m + 3), (VNL Q 0) 0 ≤ (Q.v i) 0) →
      (∀ j : ℕ, j < m + 3 → (VNL Q 0) 0 < (VNL Q j) 0 ∨ ((VNL Q 0) 0 = (VNL Q j) 0 ∧ (VNL Q 0) 1 ≤ (VNL Q j) 1)) →
      ∃ P' : SimpleLoop (m + 3), Set.range P'.v = Set.range P.v ∧ loopRegion P' = loopRegion P ∧ (Function.Injective P.v → Function.Injective P'.v) ∧ (∀ x, parF P'.v x = parF P.v x) ∧
        0 < oriP (VNL P' (m + 2)) (VNL P' 0) (VNL P' 1) ∧
        (∀ i : Fin (m + 3), (VNL P' 0) 0 ≤ (P'.v i) 0) ∧
        (∀ j : ℕ, j < m + 3 → (VNL P' 0) 0 < (VNL P' j) 0 ∨ ((VNL P' 0) 0 = (VNL P' j) 0 ∧ (VNL P' 0) 1 ≤ (VNL P' j) 1)) :=
    fun Q h1 hreg hrg hinj h2 h3 h4 => ⟨Q, hrg, hreg, hinj, h1, h2, h3, h4⟩
  have hleft1 : ∀ i : Fin (m + 3), (VNL P1 0) 0 ≤ (P1.v i) 0 := by
    intro i; rcases hlex i with h | ⟨h, _⟩
    · have : VNL P1 0 = P1.v 0 := VN_zeroL P1
      rw [this]; exact h.le
    · have : VNL P1 0 = P1.v 0 := VN_zeroL P1
      rw [this]; exact h.le
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · -- reverse
    have hk : ((m + 2 : ℕ) : Fin (m + 3)) + 1 = 0 := by rw [← Nat.cast_succ]; exact Fin.natCast_self (m + 3)
    have n1 : -(1 : Fin (m + 3)) = ((m + 2 : ℕ) : Fin (m + 3)) := (eq_neg_of_add_eq_zero_left hk).symm
    have n2 : -((m + 2 : ℕ) : Fin (m + 3)) = 1 := by rw [eq_neg_of_add_eq_zero_left hk]; simp
    have e0 : VNL (revLoop P1) 0 = VNL P1 0 := by
      unfold VNL revLoop; simp
    have e1 : VNL (revLoop P1) 1 = VNL P1 (m + 2) := by
      unfold VNL revLoop
      show P1.v (-((1 : ℕ) : Fin (m + 3))) = P1.v ((m + 2 : ℕ) : Fin (m + 3))
      rw [Nat.cast_one, n1]
    have e2 : VNL (revLoop P1) (m + 2) = VNL P1 1 := by
      unfold VNL revLoop
      show P1.v (-((m + 2 : ℕ) : Fin (m + 3))) = P1.v ((1 : ℕ) : Fin (m + 3))
      rw [n2, Nat.cast_one]
    refine hfin (revLoop P1) (fun x => (parF_rev P1 x).trans (hP1 x)) ((loopRegion_rev P1).trans hreg1) (by
      refine Eq.trans ?_ hrg1
      ext x; constructor
      · rintro ⟨i, rfl⟩; exact ⟨-i, rfl⟩
      · rintro ⟨j, rfl⟩; exact ⟨-j, by show P1.v (-(-j)) = P1.v j; simp⟩) (fun h a b hab => by
      have := hinj1 h (show P1.v (-a) = P1.v (-b) from hab)
      exact neg_injective this) ?_ ?_ ?_
    · rw [e0, e1, e2, oriP_swap]; linarith
    · intro i
      rw [e0]
      have := hleft1 (-i)
      exact this
    · intro j hj
      rw [e0]
      have e3 : VNL (revLoop P1) j = P1.v (-(j : Fin (m + 3))) := by unfold VNL revLoop; rfl
      rw [e3]
      have := hlex (-(j : Fin (m + 3)))
      have e4 : VNL P1 0 = P1.v 0 := VN_zeroL P1
      rw [e4]; exact this
  · exact hfin P1 hP1 hreg1 hrg1 hinj1 hpos hleft1 hlexN


theorem tri_dissection_vtx (P : SimpleLoop 3) (hinj : Function.Injective P.v) :
    ∃ (N : ℕ) (E : RegionDissection N), N + 2 = 3 ∧ E.region = loopRegion P ∧ 2 * Real.pi ≤ PHI E ∧ (∀ X ∈ vtxSet E, X ∈ Set.range P.v) := by
  obtain ⟨P', hrg, hreg, -, -, hA, -, -⟩ := normalize_ccw2 (m := 0) P hinj
  set u := VNL P' (0 + 2) with hu
  set v := VNL P' 0 with hv
  set w := VNL P' 1 with hw
  have e0 : P'.v 0 = v := (VN_zeroL P').symm
  have e1 : P'.v 1 = w := (VN_oneL P').symm
  have e2 : P'.v 2 = u := by rw [hu]; unfold VNL; rfl
  have hwind : ∀ z, windP P'.v z = twP u v w z := by
    intro z
    unfold windP wind turnSum angStep twP
    rw [Fin.sum_univ_three]
    have a1 : (0 : Fin 3) + 1 = 1 := rfl
    have a2 : (1 : Fin 3) + 1 = 2 := rfl
    have a3 : (2 : Fin 3) + 1 = 0 := rfl
    simp only [a1, a2, a3, e0, e1, e2]
    ring
  have hedge : ∀ z ∈ edgeSetP P'.v, oriP u v z = 0 ∨ oriP v w z = 0 ∨ oriP w u z = 0 := by
    intro z hz
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hz
    fin_cases i
    · right; left
      have a1 : (0 : Fin 3) + 1 = 1 := rfl
      simp only [Fin.zero_eta, a1, e0, e1] at hi
      exact oriP_seg_zero _ _ _ hi
    · right; right
      have a2 : (1 : Fin 3) + 1 = 2 := rfl
      simp only [Fin.mk_one, a2, e1, e2] at hi
      exact oriP_seg_zero _ _ _ hi
    · left
      have a3 : (2 : Fin 3) + 1 = 0 := rfl
      have h2 : ((⟨2, by omega⟩ : Fin 3)) = 2 := rfl
      simp only [h2, a3, e2, e0] at hi
      exact oriP_seg_zero _ _ _ hi
  have hA' : {z | z ∉ edgeSetP P'.v ∧ windP P'.v z ≠ 0} = openTri u v w := by
    ext z
    simp only [Set.mem_setOf_eq]
    constructor
    · rintro ⟨hzE, hzW⟩
      rw [hwind] at hzW
      by_cases hz : z ∈ closedTri u v w
      · obtain ⟨g1, g2, g3⟩ := hz
        refine ⟨lt_of_le_of_ne g1 (fun h => hzE ?_), lt_of_le_of_ne g2 (fun h => hzE ?_), lt_of_le_of_ne g3 (fun h => hzE ?_)⟩
        · have hs := side_uv u v w z hA h.symm g2 g3
          exact Set.mem_iUnion.mpr ⟨2, by
            have a3 : (2 : Fin 3) + 1 = 0 := rfl
            show z ∈ segment ℝ (P'.v 2) (P'.v (2 + 1)); rw [a3, e2, e0]; exact hs⟩
        · have hs := side_vw u v w z hA g1 h.symm g3
          exact Set.mem_iUnion.mpr ⟨0, by
            have a1 : (0 : Fin 3) + 1 = 1 := rfl
            show z ∈ segment ℝ (P'.v 0) (P'.v (0 + 1)); rw [a1, e0, e1]; exact hs⟩
        · have hs := side_wu u v w z hA g1 g2 h.symm
          exact Set.mem_iUnion.mpr ⟨1, by
            have a2 : (1 : Fin 3) + 1 = 2 := rfl
            show z ∈ segment ℝ (P'.v 1) (P'.v (1 + 1)); rw [a2, e1, e2]; exact hs⟩
      · exact absurd (twP_out u v w z hA ((notClosed_iff_out _ _ _ _).mp hz)) hzW
    · intro hz
      refine ⟨fun hzE => ?_, by rw [hwind, twP_in _ _ _ _ hz.1 hz.2.1 hz.2.2]; norm_num⟩
      rcases hedge z hzE with h | h | h
      · exact hz.1.ne' h
      · exact hz.2.1.ne' h
      · exact hz.2.2.ne' h
  have hreg' : loopRegion P' = closedTri u v w := by
    unfold loopRegion
    rw [hA']
    apply Set.Subset.antisymm
    · exact closure_minimal (fun x hx => ⟨hx.1.le, hx.2.1.le, hx.2.2.le⟩) (isClosed_closedTri u v w)
    · exact closedTri_sub_closure' u v w hA _ subset_rfl
  refine ⟨1, oneTile u v w hA, rfl, ?_, by rw [PHI_oneTile], ?_⟩
  · show closedTri u v w = loopRegion P
    rw [← hreg, hreg']
  · intro X hX
    obtain ⟨j, k, hk⟩ := (Erdos634.Draft.LaczFormal.RG.mem_vtxSet (D := oneTile u v w hA)).mp hX
    have hmem : ∀ Y : Plane, Y ∈ Set.range P'.v → Y ∈ Set.range P.v := fun Y hY => by rw [← hrg]; exact hY
    have hu' : u ∈ Set.range P.v := hmem _ ⟨((0 + 2 : ℕ) : Fin (0 + 3)), rfl⟩
    have hv' : v ∈ Set.range P.v := hmem _ ⟨((0 : ℕ) : Fin (0 + 3)), rfl⟩
    have hw' : w ∈ Set.range P.v := hmem _ ⟨((1 : ℕ) : Fin (0 + 3)), rfl⟩
    fin_cases k
    · rw [← hk]; simpa [oneTile, triOf] using hu'
    · rw [← hk]; simpa [oneTile, triOf] using hv'
    · rw [← hk]; simpa [oneTile, triOf] using hw'

end Erdos634.Draft.LaczFormal4E
