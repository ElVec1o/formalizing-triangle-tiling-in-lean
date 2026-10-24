import Mathlib
import Erdos634.Draft.LaczFormal1990I

/-!
# Laczkovich (Combinatorica 10 (1990), Thm 1/2; DCG 48 (2012), Lemma 3.9): direction group, part J (B2)

NOTE, UNAUDITED.  Credit: Miklos Laczkovich (Combinatorica 10 (1990); DCG 48 (2012)), Beeson-Zhang.

`local_contact`: two tiles with disjoint interiors sharing a point that is a vertex of neither share a
positive-length segment (the common point is in the relative interior of an edge of each; the two half-discs
must lie on opposite sides of one line, else their interiors meet by `interiors_meet_of_dir`).
-/

namespace Erdos634.Laczkovich.L1990J

open Erdos634.Geometry Erdos634.Laczkovich.L1990G Erdos634.Laczkovich.L1990H Erdos634.Laczkovich.L1990I
open Erdos634.EdgeDisjoint

theorem fin3_ne1 (k : Fin 3) : k + 1 ≠ k := by revert k; decide
theorem fin3_ne2 (k : Fin 3) : k + 2 ≠ k := by revert k; decide

theorem local_contact {S T : Tri} (hd : Disjoint (interior S.carrier) (interior T.carrier)) {p : Plane}
    (hpS : p ∈ S.carrier) (hpT : p ∈ T.carrier) (hvS : ∀ k, p ≠ S.pts k) (hvT : ∀ k, p ≠ T.pts k) :
    ∃ x y : Plane, x ≠ y ∧ segment ℝ x y ⊆ S.carrier ∩ T.carrier := by
  classical
  have hfin : ∀ j i : Fin 3, i = j ∨ i = j + 1 ∨ i = j + 2 := by decide
  have hSge : ∀ i, 0 ≤ S.basis.coord i p := by
    have := hpS; rw [S.carrier_eq_nonneg_coord] at this; exact this
  have hTge : ∀ i, 0 ≤ T.basis.coord i p := by
    have := hpT; rw [T.carrier_eq_nonneg_coord] at this; exact this
  rcases S.classify hvS with hS | ⟨k, hk0, hk⟩ | ⟨k, hk⟩
  · exfalso
    obtain ⟨r, hr, hsub⟩ := S.ball_subset_of_pos hS
    exact not_mem_interior_of_disjoint hd hpT
      (mem_interior.mpr ⟨_, hsub, Metric.isOpen_ball, Metric.mem_ball_self hr⟩)
  swap
  · exfalso; exact absurd (hSge k) (not_le.mpr hk)
  rcases T.classify hvT with hT | ⟨l, hl0, hl⟩ | ⟨l, hl⟩
  · exfalso
    obtain ⟨r, hr, hsub⟩ := T.ball_subset_of_pos hT
    exact not_mem_interior_of_disjoint hd.symm hpS
      (mem_interior.mpr ⟨_, hsub, Metric.isOpen_ball, Metric.mem_ball_self hr⟩)
  swap
  · exfalso; exact absurd (hTge l) (not_le.mpr hl)
  have hS1 : 0 < S.basis.coord (k + 1) p := hk _ (fin3_ne1 k)
  have hS2 : 0 < S.basis.coord (k + 2) p := hk _ (fin3_ne2 k)
  have hT1 : 0 < T.basis.coord (l + 1) p := hl _ (fin3_ne1 l)
  have hT2 : 0 < T.basis.coord (l + 2) p := hl _ (fin3_ne2 l)
  set f := S.basis.coord k with hf
  set g := T.basis.coord l with hg
  set n := rotVec f.linear with hn_def
  set m := rotVec g.linear with hm_def
  have hn : n ≠ 0 := rotVec_ne_zero (S.coord_linear_ne_zero k)
  have hm : m ≠ 0 := rotVec_ne_zero (T.coord_linear_ne_zero l)
  by_cases hex : ∃ v : Plane, 0 < f.linear v ∧ 0 < g.linear v
  · exfalso
    obtain ⟨v, h1, h2⟩ := hex
    obtain ⟨w, hw1, hw2⟩ := interiors_meet_of_dir S T k l p hpS hpT hS1 hS2 hT1 hT2 v h1 h2
    exact Set.disjoint_left.mp hd hw1 hw2
  have hcr : cross n m = 0 := by
    by_contra hD
    apply hex
    set D := cross n m with hDdef
    let v : Plane := ((m 0 - n 0) / D) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
      + ((m 1 - n 1) / D) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
    have hv0 : v 0 = (m 0 - n 0) / D := by simp [v]
    have hv1 : v 1 = (m 1 - n 1) / D := by simp [v]
    have e1 : cross n v = 1 := by
      have : cross n v = (n 0 * (m 1 - n 1) - n 1 * (m 0 - n 0)) / D := by
        simp only [cross, hv0, hv1]; ring
      rw [this]
      have h' : n 0 * (m 1 - n 1) - n 1 * (m 0 - n 0) = D := by simp only [hDdef, cross]; ring
      rw [h']; exact div_self hD
    have e2 : cross m v = 1 := by
      have : cross m v = (m 0 * (m 1 - n 1) - m 1 * (m 0 - n 0)) / D := by
        simp only [cross, hv0, hv1]; ring
      rw [this]
      have h' : m 0 * (m 1 - n 1) - m 1 * (m 0 - n 0) = D := by simp only [hDdef, cross]; ring
      rw [h']; exact div_self hD
    refine ⟨v, ?_, ?_⟩
    · rw [rotVec_spec f.linear v]; rw [← hn_def, e1]; exact one_pos
    · rw [rotVec_spec g.linear v]; rw [← hm_def, e2]; exact one_pos
  -- common kernel direction `n`
  have hfn : f.linear n = 0 := by
    rw [rotVec_spec f.linear n, ← hn_def]; simp [cross]; ring
  have hgn : g.linear n = 0 := by
    rw [rotVec_spec g.linear n, ← hm_def]
    have : cross m n = - cross n m := by simp [cross]; ring
    rw [this, hcr]; simp
  set W : Set Plane := {y | 0 < S.basis.coord (k + 1) y ∧ 0 < S.basis.coord (k + 2) y ∧
      0 < T.basis.coord (l + 1) y ∧ 0 < T.basis.coord (l + 2) y} with hW
  have hWopen : IsOpen W := by
    have c : ∀ (U : Tri) (j : Fin 3), Continuous (U.basis.coord j) := fun U j =>
      AffineMap.continuous_of_finiteDimensional _
    exact ((isOpen_lt continuous_const (c S (k+1))).inter
      ((isOpen_lt continuous_const (c S (k+2))).inter
        ((isOpen_lt continuous_const (c T (l+1))).inter
          (isOpen_lt continuous_const (c T (l+2))))))
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hWopen p ⟨hS1, hS2, hT1, hT2⟩
  have hnpos : 0 < ‖n‖ := norm_pos_iff.mpr hn
  set t : ℝ := r / (2 * ‖n‖) with ht
  have htpos : 0 < t := by positivity
  have htn : t * ‖n‖ = r / 2 := by rw [ht]; field_simp
  refine ⟨p - t • n, p + t • n, ?_, ?_⟩
  · intro h
    have : (2 * t) • n = 0 := by
      have : p + t • n - (p - t • n) = 0 := by rw [h]; abel
      rw [← this]; module
    rcases smul_eq_zero.mp this with h' | h'
    · linarith
    · exact hn h'
  · intro z hz
    rw [segment_eq_image'] at hz
    obtain ⟨θ, ⟨h0, h1⟩, rfl⟩ := hz
    have ez : p - t • n + θ • (p + t • n - (p - t • n)) = p + ((2 * θ - 1) * t) • n := by module
    show p - t • n + θ • (p + t • n - (p - t • n)) ∈ S.carrier ∩ T.carrier
    rw [ez]
    set s : ℝ := (2 * θ - 1) * t with hs
    have hsabs : |s| ≤ t := by
      rw [hs, abs_mul, abs_of_pos htpos]
      have : |2 * θ - 1| ≤ 1 := by rw [abs_le]; constructor <;> linarith
      nlinarith
    have hzball : p + s • n ∈ Metric.ball p r := by
      rw [Metric.mem_ball, dist_eq_norm]
      have : p + s • n - p = s • n := by abel
      rw [this, norm_smul, Real.norm_eq_abs]
      have : |s| * ‖n‖ ≤ t * ‖n‖ := mul_le_mul_of_nonneg_right hsabs hnpos.le
      linarith
    have hzW := hball hzball
    have fz : f (p + s • n) = 0 := by
      rw [coord_add_smul f p n s, hfn, hk0]; ring
    have gz : g (p + s • n) = 0 := by
      rw [coord_add_smul g p n s, hgn, hl0]; ring
    constructor
    · rw [S.carrier_eq_nonneg_coord]
      intro i
      rcases hfin k i with rfl | rfl | rfl
      · exact fz.ge
      · exact hzW.1.le
      · exact hzW.2.1.le
    · rw [T.carrier_eq_nonneg_coord]
      intro i
      rcases hfin l i with rfl | rfl | rfl
      · exact gz.ge
      · exact hzW.2.2.1.le
      · exact hzW.2.2.2.le

end Erdos634.Laczkovich.L1990J
