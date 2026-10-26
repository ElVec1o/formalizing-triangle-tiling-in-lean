import Mathlib
import Erdos634.MarchOverlap
import Erdos634.VertexSector
import Erdos634.Draft.BRPFW4Pol

/-!
Credit: Michael Beeson and Rosu (Lemma 34: the tile with its `beta` angle fills the leftover sector), Laczkovich, Bonfioli, Zhang, Paliy, Herdt.
# BRPF W4 S6: the wedge of a tile at a vertex in polar terms  (NOTE/UNAUDITED)
`wedge_iff`: for a tile with a vertex `P` on the line `y = 0` and all vertices in `y >= 0`, the direction `(cos phi, sin phi)`, `0 < phi < pi`, is strictly inside the wedge at `P` iff `lo < phi < hi`, where
`lo < hi` are the polar angles of the two edge vectors at `P` (`hi - lo` is the corner angle).
-/

open scoped Classical

namespace Erdos634.Draft.BRPFW4

open Erdos634.Geometry Erdos634.CertCoord

theorem coord1_mul_det (T : Erdos634.Geometry.Tri) (j : Fin 3) (y : Plane) :
    T.basis.coord (j + 1) y * T.det = cross (y - T.pts j) (T.pts (j + 2) - T.pts j) := by
  have hfin : ∀ m : Fin 3, (m + 2) + 2 = m + 1 ∧ (m + 2) + 1 = m := by decide
  have h := T.coord_mul_det (j + 2) y
  rw [(hfin j).1, (hfin j).2] at h
  rw [h]
  have hsplit : y - T.pts (j + 2) = (y - T.pts j) - (T.pts (j + 2) - T.pts j) := by abel
  have h1 : T.pts j - T.pts (j + 2) = -(T.pts (j + 2) - T.pts j) := by abel
  rw [hsplit, cross_sub_right, h1, cross_neg_left, cross_neg_left, cross_self, neg_zero, sub_zero]
  rw [cross_swap (T.pts (j + 2) - T.pts j) ((y - T.pts j))]
  ring

theorem lin_coord_det (T : Erdos634.Geometry.Tri) (k : Fin 3) (z : Plane) :
    ((T.basis.coord (k + 2)).linear z) * T.det = cross (T.pts (k + 1) - T.pts k) z ∧
    ((T.basis.coord (k + 1)).linear z) * T.det = cross z (T.pts (k + 2) - T.pts k) := by
  have hne1 : ∀ j : Fin 3, j + 1 ≠ j := by decide
  have hne2 : ∀ j : Fin 3, j + 2 ≠ j := by decide
  have hl : ∀ (j : Fin 3), (T.basis.coord j).linear z = T.basis.coord j (T.pts k + z) - T.basis.coord j (T.pts k) := by
    intro j
    have := AffineMap.linearMap_vsub (T.basis.coord j) (T.pts k + z) (T.pts k)
    simpa [vsub_eq_sub] using this
  constructor
  · rw [hl, sub_mul, T.coord_mul_det k, T.coord_mul_det k]
    simp
  · rw [hl, sub_mul, coord1_mul_det, coord1_mul_det]
    simp [cross]

theorem pol_dir {φ : ℝ} (h0 : 0 < φ) (h1 : φ < Real.pi) :
    pol (mkPt (Real.cos φ) (Real.sin φ)) = φ := by
  unfold pol
  have : ‖(mkPt (Real.cos φ) (Real.sin φ) : Plane)‖ = 1 := by
    have h := Erdos634.Geometry.norm_sq_coords (mkPt (Real.cos φ) (Real.sin φ))
    simp only [mkPt_zero, mkPt_one] at h
    nlinarith [Real.cos_sq_add_sin_sq φ, norm_nonneg (mkPt (Real.cos φ) (Real.sin φ) : Plane)]
  rw [this, div_one, mkPt_zero]
  exact Real.arccos_cos h0.le h1.le

theorem sin_pos_iff_of_mem {x : ℝ} (h1 : -Real.pi < x) (h2 : x < Real.pi) : 0 < Real.sin x ↔ 0 < x := by
  constructor
  · intro h
    by_contra hx
    push_neg at hx
    have := Real.sin_nonpos_of_nonpos_of_neg_pi_le hx h1.le
    linarith
  · intro h; exact Real.sin_pos_of_pos_of_lt_pi h h2

theorem sin_neg_iff_of_mem {x : ℝ} (h1 : -Real.pi < x) (h2 : x < Real.pi) : Real.sin x < 0 ↔ x < 0 := by
  have := sin_pos_iff_of_mem (x := -x) (by linarith) (by linarith)
  rw [Real.sin_neg, neg_pos] at this
  constructor
  · intro h; have := this.mp h; linarith
  · intro h; exact this.mpr (by linarith)

theorem norm_dir (φ : ℝ) : ‖(mkPt (Real.cos φ) (Real.sin φ) : Plane)‖ = 1 := by
  have h := Erdos634.Geometry.norm_sq_coords (mkPt (Real.cos φ) (Real.sin φ))
  simp only [mkPt_zero, mkPt_one] at h
  nlinarith [Real.cos_sq_add_sin_sq φ, norm_nonneg (mkPt (Real.cos φ) (Real.sin φ) : Plane)]

theorem dir_ne (φ : ℝ) : (mkPt (Real.cos φ) (Real.sin φ) : Plane) ≠ 0 := by
  intro h; have := norm_dir φ; rw [h] at this; simp at this

theorem sgn_neg {l d A s : ℝ} (hd : d < 0) (h : l * d = A * s) (hA : 0 < A) : 0 < l ↔ s < 0 := by
  constructor
  · intro hl
    have h1 : l * d < 0 := mul_neg_of_pos_of_neg hl hd
    rw [h] at h1
    by_contra hs; push_neg at hs
    nlinarith [mul_nonneg hA.le hs]
  · intro hs
    by_contra hl; push_neg at hl
    have h1 : 0 ≤ l * d := mul_nonneg_of_nonpos_of_nonpos hl hd.le
    rw [h] at h1
    nlinarith [mul_neg_of_pos_of_neg hA hs]

theorem sgn_pos {l d A s : ℝ} (hd : 0 < d) (h : l * d = A * s) (hA : 0 < A) : 0 < l ↔ 0 < s := by
  constructor
  · intro hl
    have h1 : 0 < l * d := mul_pos hl hd
    rw [h] at h1
    by_contra hs; push_neg at hs
    nlinarith [mul_nonneg hA.le (neg_nonneg.mpr hs)]
  · intro hs
    by_contra hl; push_neg at hl
    have h1 : l * d ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hl hd.le
    rw [h] at h1
    nlinarith [mul_pos hA hs]

/-- **The wedge of a tile at a vertex on the line `y = 0` in polar terms.** -/
theorem wedge_iff (T : Erdos634.Geometry.Tri) (k : Fin 3) (hy : ∀ j, 0 ≤ (T.pts j) 1) (hP : (T.pts k) 1 = 0) :
    ∃ lo hi : ℝ, lo < hi ∧ hi - lo = cornerAngle (T.pts (k + 1)) (T.pts k) (T.pts (k + 2)) ∧ 0 ≤ lo ∧ hi ≤ Real.pi ∧
      ((pol (T.pts (k + 1) - T.pts k) = lo ∧ pol (T.pts (k + 2) - T.pts k) = hi) ∨
        (pol (T.pts (k + 1) - T.pts k) = hi ∧ pol (T.pts (k + 2) - T.pts k) = lo)) ∧
      ∀ φ : ℝ, 0 < φ → φ < Real.pi →
        ((0 < ((T.basis.coord (k + 1)).linear (mkPt (Real.cos φ) (Real.sin φ))) ∧
          0 < ((T.basis.coord (k + 2)).linear (mkPt (Real.cos φ) (Real.sin φ)))) ↔ (lo < φ ∧ φ < hi)) := by
  set a : Plane := T.pts (k + 1) - T.pts k with ha
  set b : Plane := T.pts (k + 2) - T.pts k with hb
  have ha0 : a ≠ 0 := T.edgeVec_ne_zero k
  have hb0 : b ≠ 0 := T.edgeVec'_ne_zero k
  have ha1 : 0 ≤ a 1 := by simp only [ha, PiLp.sub_apply]; rw [hP]; linarith [hy (k + 1)]
  have hb1 : 0 ≤ b 1 := by simp only [hb, PiLp.sub_apply]; rw [hP]; linarith [hy (k + 2)]
  have hna := norm_pos_of_ne ha0
  have hnb := norm_pos_of_ne hb0
  have hdet : T.det = cross a b := (T.cross_edgeVec k).symm
  have hdne := T.det_ne_zero
  have hab := pol_cross ha0 hb0 ha1 hb1
  obtain ⟨pa0, pa1⟩ := pol_mem (x := a)
  obtain ⟨pb0, pb1⟩ := pol_mem (x := b)
  have hang : cornerAngle (T.pts (k + 1)) (T.pts k) (T.pts (k + 2)) = |pol a - pol b| := by
    have := pol_angle ha0 hb0 ha1 hb1
    unfold cornerAngle EuclideanGeometry.angle
    simpa [vsub_eq_sub] using this
  have hz : ∀ φ : ℝ, 0 < φ → φ < Real.pi → pol (mkPt (Real.cos φ) (Real.sin φ)) = φ := fun φ h0 h1 => pol_dir h0 h1
  have hzy : ∀ φ : ℝ, 0 < φ → φ < Real.pi → 0 ≤ (mkPt (Real.cos φ) (Real.sin φ) : Plane) 1 := by
    intro φ h0 h1; rw [mkPt_one]; exact (Real.sin_pos_of_pos_of_lt_pi h0 h1).le
  have hcaz : ∀ φ : ℝ, 0 < φ → φ < Real.pi → cross a (mkPt (Real.cos φ) (Real.sin φ)) = ‖a‖ * Real.sin (φ - pol a) := by
    intro φ h0 h1
    rw [pol_cross ha0 (dir_ne φ) ha1 (hzy φ h0 h1), norm_dir, hz φ h0 h1]; ring
  have hczb : ∀ φ : ℝ, 0 < φ → φ < Real.pi → cross (mkPt (Real.cos φ) (Real.sin φ)) b = ‖b‖ * Real.sin (pol b - φ) := by
    intro φ h0 h1
    rw [pol_cross (dir_ne φ) hb0 (hzy φ h0 h1) hb1, norm_dir, hz φ h0 h1]; ring
  rcases lt_or_gt_of_ne hdne with hneg | hpos
  · -- det < 0: pol b < pol a
    have hsin : Real.sin (pol b - pol a) < 0 := by
      have : cross a b < 0 := by rw [← hdet]; exact hneg
      rw [hab] at this
      by_contra hc; push_neg at hc
      nlinarith [mul_nonneg (mul_pos hna hnb).le hc]
    have hlt : pol b < pol a := by
      by_contra hc; push_neg at hc
      have := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith : 0 ≤ pol b - pol a) (by linarith)
      linarith
    refine ⟨pol b, pol a, hlt, ?_, pb0, pa1, Or.inr ⟨rfl, rfl⟩, ?_⟩
    · rw [hang, abs_of_nonneg (by linarith)]
    · intro φ h0 h1
      have e2 := (lin_coord_det T k (mkPt (Real.cos φ) (Real.sin φ))).1
      have e1 := (lin_coord_det T k (mkPt (Real.cos φ) (Real.sin φ))).2
      rw [hcaz φ h0 h1] at e2
      rw [hczb φ h0 h1] at e1
      have q2 := sgn_neg hneg e2 hna
      have q1 := sgn_neg hneg e1 hnb
      rw [q1, q2, sin_neg_iff_of_mem (by linarith) (by linarith), sin_neg_iff_of_mem (by linarith) (by linarith)]
      constructor
      · rintro ⟨x1, x2⟩; exact ⟨by linarith, by linarith⟩
      · rintro ⟨x1, x2⟩; exact ⟨by linarith, by linarith⟩
  · have hsin : 0 < Real.sin (pol b - pol a) := by
      have : 0 < cross a b := by rw [← hdet]; exact hpos
      rw [hab] at this
      by_contra hc; push_neg at hc
      nlinarith [mul_nonneg (mul_pos hna hnb).le (neg_nonneg.mpr hc)]
    have hlt : pol a < pol b := by
      by_contra hc; push_neg at hc
      have := Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith : pol b - pol a ≤ 0) (by linarith)
      linarith
    refine ⟨pol a, pol b, hlt, ?_, pa0, pb1, Or.inl ⟨rfl, rfl⟩, ?_⟩
    · rw [hang, abs_of_nonpos (by linarith)]; ring
    · intro φ h0 h1
      have e2 := (lin_coord_det T k (mkPt (Real.cos φ) (Real.sin φ))).1
      have e1 := (lin_coord_det T k (mkPt (Real.cos φ) (Real.sin φ))).2
      rw [hcaz φ h0 h1] at e2
      rw [hczb φ h0 h1] at e1
      have q2 := sgn_pos hpos e2 hna
      have q1 := sgn_pos hpos e1 hnb
      rw [q1, q2, sin_pos_iff_of_mem (by linarith) (by linarith), sin_pos_iff_of_mem (by linarith) (by linarith)]
      constructor
      · rintro ⟨x1, x2⟩; exact ⟨by linarith, by linarith⟩
      · rintro ⟨x1, x2⟩; exact ⟨by linarith, by linarith⟩

theorem pol_edge_zero {v : Plane} (h1 : v 1 = 0) (h0 : 0 < v 0) : pol v = 0 := by
  have hne : v ≠ 0 := by intro h; rw [h] at h0; simp at h0
  have hn : ‖v‖ = v 0 := by
    have := Erdos634.Geometry.norm_sq_coords v
    rw [h1] at this
    nlinarith [norm_nonneg v]
  unfold pol; rw [hn, div_self h0.ne']; exact Real.arccos_one

theorem pol_edge_pi {v : Plane} (h1 : v 1 = 0) (h0 : v 0 < 0) : pol v = Real.pi := by
  have hne : v ≠ 0 := by intro h; rw [h] at h0; simp at h0
  have hn : ‖v‖ = -v 0 := by
    have := Erdos634.Geometry.norm_sq_coords v
    rw [h1] at this
    nlinarith [norm_nonneg v]
  unfold pol; rw [hn, div_neg, div_self (by linarith : v 0 ≠ 0)]
  · exact Real.arccos_neg_one

/-- **A tile whose angle fills the leftover sector has its edges along the bounding rays.** -/
theorem fill_edges {N : ℕ} (D : Dissection N) {iA iB iG : Fin N} (hAG : iA ≠ iG) (hBG : iB ≠ iG)
    {kA kB kG : Fin 3} {P : Plane} (hP1 : P 1 = 0)
    (hPA : (D.tile iA).pts kA = P) (hPB : (D.tile iB).pts kB = P) (hPG : (D.tile iG).pts kG = P)
    (hyA : ∀ j, 0 ≤ ((D.tile iA).pts j) 1) (hyB : ∀ j, 0 ≤ ((D.tile iB).pts j) 1)
    (hyG : ∀ j, 0 ≤ ((D.tile iG).pts j) 1) {α γ : ℝ} (hα : 0 < α) (hγ : 0 < γ) (hαγ : α + γ < Real.pi)
    (hAang : cornerAngle ((D.tile iA).pts (kA + 1)) ((D.tile iA).pts kA) ((D.tile iA).pts (kA + 2)) = α)
    (hBang : cornerAngle ((D.tile iB).pts (kB + 1)) ((D.tile iB).pts kB) ((D.tile iB).pts (kB + 2)) = γ)
    (hGang : cornerAngle ((D.tile iG).pts (kG + 1)) ((D.tile iG).pts kG) ((D.tile iG).pts (kG + 2)) = Real.pi - α - γ)
    (hAe : ∃ j, j ≠ kA ∧ ((D.tile iA).pts j) 1 = 0 ∧ P 0 < ((D.tile iA).pts j) 0)
    (hBe : ∃ j, j ≠ kB ∧ ((D.tile iB).pts j) 1 = 0 ∧ ((D.tile iB).pts j) 0 < P 0) :
    ∃ jG jG' : Fin 3, jG ≠ kG ∧ jG' ≠ kG ∧ jG ≠ jG' ∧ pol ((D.tile iG).pts jG - P) = α ∧
      pol ((D.tile iG).pts jG' - P) = Real.pi - γ := by
  obtain ⟨loA, hiA, hltA, hwA, h0A, hπA, hpA, hfA⟩ := wedge_iff (D.tile iA) kA hyA (by rw [hPA]; exact hP1)
  obtain ⟨loB, hiB, hltB, hwB, h0B, hπB, hpB, hfB⟩ := wedge_iff (D.tile iB) kB hyB (by rw [hPB]; exact hP1)
  obtain ⟨loG, hiG, hltG, hwG, h0G, hπG, hpG, hfG⟩ := wedge_iff (D.tile iG) kG hyG (by rw [hPG]; exact hP1)
  rw [hPA] at hpA; rw [hPB] at hpB; rw [hPG] at hpG
  have hcov : ∀ j k : Fin 3, j ≠ k → j = k + 1 ∨ j = k + 2 := by decide
  -- loA = 0
  have hloA : loA = 0 := by
    obtain ⟨j, hjk, hj1, hj0⟩ := hAe
    have hz : pol ((D.tile iA).pts j - P) = 0 :=
      pol_edge_zero (by simp only [PiLp.sub_apply]; rw [hj1, hP1]; ring) (by simp only [PiLp.sub_apply]; linarith)
    rcases hcov j kA hjk with rfl | rfl <;> rcases hpA with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> first | linarith | (exfalso; linarith)
  have hhiA : hiA = α := by linarith
  have hhiB : hiB = Real.pi := by
    obtain ⟨j, hjk, hj1, hj0⟩ := hBe
    have hz : pol ((D.tile iB).pts j - P) = Real.pi :=
      pol_edge_pi (by simp only [PiLp.sub_apply]; rw [hj1, hP1]; ring) (by simp only [PiLp.sub_apply]; linarith)
    rcases hcov j kB hjk with rfl | rfl <;> rcases hpB with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> first | linarith | (exfalso; linarith)
  have hloB : loB = Real.pi - γ := by linarith
  have hlin : ∀ (i : Fin N) (k : Fin 3) (φ : ℝ), True := fun _ _ _ => trivial
  have H1 : ¬ ∃ φ : ℝ, 0 < φ ∧ φ < α ∧ loG < φ ∧ φ < hiG := by
    rintro ⟨φ, h0, hφα, h1, h2⟩
    have hπ : φ < Real.pi := by linarith
    have a1 := (hfA φ h0 hπ).mpr ⟨by linarith, by linarith⟩
    have g1 := (hfG φ h0 hπ).mpr ⟨h1, h2⟩
    exact Erdos634.MarchOverlap.Dissection.wedge_disjoint_at_vertex D hAG (by rw [hPA, hPG]) _ ⟨a1.1, a1.2, g1.1, g1.2⟩
  have H2 : ¬ ∃ φ : ℝ, Real.pi - γ < φ ∧ φ < Real.pi ∧ loG < φ ∧ φ < hiG := by
    rintro ⟨φ, h0, hπ, h1, h2⟩
    have h0' : 0 < φ := by linarith
    have b1 := (hfB φ h0' hπ).mpr ⟨by linarith, by linarith⟩
    have g1 := (hfG φ h0' hπ).mpr ⟨h1, h2⟩
    exact Erdos634.MarchOverlap.Dissection.wedge_disjoint_at_vertex D hBG (by rw [hPB, hPG]) _ ⟨b1.1, b1.2, g1.1, g1.2⟩
  have hw : hiG - loG = Real.pi - α - γ := by linarith
  obtain ⟨e1, e2⟩ := sector_core h0G hπG hltG hα hγ hw H1 H2
  have n1 : ∀ k : Fin 3, k + 1 ≠ k := by decide
  have n2 : ∀ k : Fin 3, k + 2 ≠ k := by decide
  have n3 : ∀ k : Fin 3, k + 1 ≠ k + 2 := by decide
  have n4 : ∀ k : Fin 3, k + 2 ≠ k + 1 := by decide
  rcases hpG with ⟨c1, c2⟩ | ⟨c1, c2⟩
  · exact ⟨kG + 1, kG + 2, n1 kG, n2 kG, n3 kG, by rw [c1]; exact e1, by rw [c2]; exact e2⟩
  · exact ⟨kG + 2, kG + 1, n2 kG, n1 kG, n4 kG, by rw [c2]; exact e1, by rw [c1]; exact e2⟩

end Erdos634.Draft.BRPFW4
