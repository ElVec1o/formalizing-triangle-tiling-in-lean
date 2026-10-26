import Mathlib
import Erdos634.Draft.BRPFW4Frame

/-!
Credit: Michael Beeson and Rosu (Lemma 33 hypotheses: a run on a SIDE of `T`), Laczkovich, Bonfioli, Zhang, Paliy, Herdt.
# BRPF W4, blocker 2 (M3a): a supporting line through two points of the target contains a side  (NOTE/UNAUDITED)
`exists_side`: if `T` lies in the closed half-plane `0 ≤ cross ev (y - U)` and two distinct points of `T` lie on the line, there is an ordering `τ` of the vertices with `τ 1 = τ 0 + L ev`, `L > 0`, both on the line.
-/

open scoped Classical

namespace Erdos634.Draft.BRPFW4

open Erdos634.Geometry Erdos634.CertCoord Erdos634.MarchInduction

theorem eq_smul_of_cross_zero {ev z : Plane} (hev : ev 0 ^ 2 + ev 1 ^ 2 = 1) (h : cross ev z = 0) :
    z = ((ev 0 * z 0 + ev 1 * z 1) : ℝ) • ev := by
  unfold cross at h
  refine plane_ext ?_ ?_
  · simp only [PiLp.smul_apply, smul_eq_mul]
    linear_combination (-(z 0)) * hev + (-(ev 1)) * h
  · simp only [PiLp.smul_apply, smul_eq_mul]
    linear_combination (-(z 1)) * hev + (ev 0) * h

theorem exists_perm_of_ne : ∀ i j : Fin 3, i ≠ j → ∃ τ : Equiv.Perm (Fin 3), τ 0 = i ∧ τ 1 = j := by decide

theorem exists_side (T : Erdos634.Geometry.Tri) {ev U : Plane} (hev : ev 0 ^ 2 + ev 1 ^ 2 = 1)
    (hside : ∀ y ∈ T.carrier, 0 ≤ cross ev (y - U)) {P Q : Plane} (hP : P ∈ T.carrier) (hQ : Q ∈ T.carrier)
    (hPl : cross ev (P - U) = 0) (hQl : cross ev (Q - U) = 0) (hPQ : P ≠ Q) :
    ∃ (τ : Equiv.Perm (Fin 3)) (L : ℝ), 0 < L ∧ T.pts (τ 1) = T.pts (τ 0) + L • ev ∧ cross ev (T.pts (τ 0) - U) = 0 := by
  classical
  set f : Plane →ₗ[ℝ] ℝ := -(crossL ev) with hf
  set c : ℝ := -cross ev U with hc
  have hcr : ∀ y, cross ev (y - U) = cross ev y - cross ev U := fun y => cross_sub_right ev y U
  have hle : ∀ x ∈ T.carrier, f x ≤ c := by
    intro x hx
    have := hside x hx
    rw [hcr] at this
    simp only [hf, LinearMap.neg_apply, crossL_apply, hc]
    linarith
  have hface := tile_contact_face T f c hle
  have hPf : f P = c := by
    simp only [hf, LinearMap.neg_apply, crossL_apply, hc]
    have := hPl; rw [hcr] at this; linarith
  have hQf : f Q = c := by
    simp only [hf, LinearMap.neg_apply, crossL_apply, hc]
    have := hQl; rw [hcr] at this; linarith
  have hPm : P ∈ convexHull ℝ (((Finset.univ.image T.pts).filter (fun v => f v = c) : Finset Plane) : Set Plane) := by
    rw [← hface]; exact ⟨hP, hPf⟩
  have hQm : Q ∈ convexHull ℝ (((Finset.univ.image T.pts).filter (fun v => f v = c) : Finset Plane) : Set Plane) := by
    rw [← hface]; exact ⟨hQ, hQf⟩
  -- at least two distinct vertices on the line
  obtain ⟨v, hv, w, hw, hvw⟩ : ∃ v ∈ (Finset.univ.image T.pts).filter (fun v => f v = c),
      ∃ w ∈ (Finset.univ.image T.pts).filter (fun v => f v = c), v ≠ w := by
    by_contra hno
    push_neg at hno
    have hsub : ((((Finset.univ.image T.pts).filter (fun v => f v = c) : Finset Plane) : Set Plane)).Subsingleton := by
      intro a ha b hb
      exact hno a (Finset.mem_coe.mp ha) b (Finset.mem_coe.mp hb)
    rcases hsub.eq_empty_or_singleton with h | ⟨v0, h⟩
    · rw [h, convexHull_empty] at hPm; exact hPm
    · rw [h, convexHull_singleton] at hPm hQm
      exact hPQ ((Set.mem_singleton_iff.mp hPm).trans (Set.mem_singleton_iff.mp hQm).symm)
  obtain ⟨hvT, hvf⟩ := Finset.mem_filter.mp hv
  obtain ⟨hwT, hwf⟩ := Finset.mem_filter.mp hw
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hvT
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hwT
  have hij : i ≠ j := fun h => hvw (by rw [h])
  have hli : cross ev (T.pts i - U) = 0 := by
    rw [hcr]; simp only [hf, LinearMap.neg_apply, crossL_apply, hc] at hvf; linarith
  have hlj : cross ev (T.pts j - U) = 0 := by
    rw [hcr]; simp only [hf, LinearMap.neg_apply, crossL_apply, hc] at hwf; linarith
  have hd : cross ev (T.pts j - T.pts i) = 0 := by
    have := cross_sub_right ev (T.pts j - U) (T.pts i - U)
    rw [hli, hlj] at *
    have e2 : T.pts j - U - (T.pts i - U) = T.pts j - T.pts i := by abel
    rw [e2] at this; linarith
  have hsm := eq_smul_of_cross_zero hev hd
  set s : ℝ := ev 0 * (T.pts j - T.pts i) 0 + ev 1 * (T.pts j - T.pts i) 1 with hs
  have hs0 : s ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at hsm
    exact hvw (by have := sub_eq_zero.mp hsm; rw [this])
  rcases lt_or_gt_of_ne hs0 with hneg | hpos
  · obtain ⟨τ, h0, h1⟩ := exists_perm_of_ne j i (Ne.symm hij)
    refine ⟨τ, -s, by linarith, ?_, ?_⟩
    · rw [h0, h1]
      have : T.pts i = T.pts j + (-s) • ev := by
        rw [neg_smul, ← sub_eq_add_neg, ← hsm]; abel
      exact this
    · rw [h0]; exact hlj
  · obtain ⟨τ, h0, h1⟩ := exists_perm_of_ne i j hij
    refine ⟨τ, s, hpos, ?_, ?_⟩
    · rw [h0, h1]
      have : T.pts j = T.pts i + s • ev := by rw [← hsm]; abel
      exact this
    · rw [h0]; exact hli

end Erdos634.Draft.BRPFW4
