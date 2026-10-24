import Mathlib
import Erdos634.Draft.BeesonT710H1

/-!
# Beeson 1206.1974v7 Theorem 7.10 (iv), construction: see `BeesonT710G` for the coordinates.

NOTE, UNAUDITED.  Credit: Michael Beeson (arXiv 1206.1974v7, Theorem 7.10 (iv), Fig. 5), Beeson-Rosu, Zhang, Laczkovich, Herdt.
`iv_core`: the right triangle `H(ks, 3kt)` (legs `ks`, `3kt`; `s² = 3t²`) is dissected into `3k²` copies of `H(s,t)`.
`thm710_iv`: the isosceles triangle `ISO(ks, 3kt)` (base angles `π/6`: `tan = X/Y = s/(3t) = 1/sqrt 3`) is dissected into `6k²` copies of the `(π/3, π/6, π/2)` tile.
-/

namespace Erdos634.Draft.BeesonT710

open Erdos634.Geometry Erdos634.CertCoord Erdos634.MirrorGauge Erdos634.AreaDet Erdos634.Subdivision MeasureTheory

theorem combine2c_target {M1 M2 : ℕ} (H S1 S2 : Tri) (D1 : CongruentDissection M1) (D2 : CongruentDissection M2)
    (h1 : D1.target = S1) (h2 : D2.target = S2) (hmod : D2.model = D1.model)
    (hs1 : S1.carrier ⊆ H.carrier) (hs2 : S2.carrier ⊆ H.carrier)
    (f : Plane →ₗ[ℝ] ℝ) (c0 : ℝ) (hf : f ≠ 0) (hf1 : ∀ y ∈ S1.carrier, f y ≤ c0)
    (hf2 : ∀ y ∈ S2.carrier, (-f) y ≤ -c0)
    (hvol : volume S1.carrier + volume S2.carrier = volume H.carrier) :
    (combine2c H S1 S2 D1 D2 h1 h2 hmod hs1 hs2 f c0 hf hf1 hf2 hvol).target = H := rfl

theorem combine2c_model {M1 M2 : ℕ} (H S1 S2 : Tri) (D1 : CongruentDissection M1) (D2 : CongruentDissection M2)
    (h1 : D1.target = S1) (h2 : D2.target = S2) (hmod : D2.model = D1.model)
    (hs1 : S1.carrier ⊆ H.carrier) (hs2 : S2.carrier ⊆ H.carrier)
    (f : Plane →ₗ[ℝ] ℝ) (c0 : ℝ) (hf : f ≠ 0) (hf1 : ∀ y ∈ S1.carrier, f y ≤ c0)
    (hf2 : ∀ y ∈ S2.carrier, (-f) y ≤ -c0)
    (hvol : volume S1.carrier + volume S2.carrier = volume H.carrier) :
    (combine2c H S1 S2 D1 D2 h1 h2 hmod hs1 hs2 f c0 hf hf1 hf2 hvol).model = D1.model := rfl

theorem iv_abe (k : ℕ) (hk : 0 < k) (s t a u : ℝ) (ha : a = (k : ℝ) * s) (hu : u = (k : ℝ) * t) (hA : 0 < a) (hU : 0 < u)
    (hs : 0 < s) (ht : 0 < t) (hst : s * s = 3 * (t * t)) :
    ∃ D : CongruentDissection (k * k + k * k), D.target = ABEt a u hA hU ∧ D.model = Hm s t hs ht := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hAU := mul_pos hA hU
  have dT2 : det3 (a / 2) (3 * u / 2) (a / 2 - s / 2) (3 * u / 2 + 3 * t / 2) (a / 2 - s / 2) (3 * u / 2 - t / 2) ≠ 0 := by
    have : det3 (a / 2) (3 * u / 2) (a / 2 - s / 2) (3 * u / 2 + 3 * t / 2) (a / 2 - s / 2) (3 * u / 2 - t / 2) = s * t := by
      simp only [det3]; ring
    rw [this]; positivity
  have dT3 : det3 (a / 2) (3 * u / 2) (a / 2 + s / 2) (3 * u / 2 - 3 * t / 2) (a / 2 - s / 2) (3 * u / 2 - t / 2) ≠ 0 := by
    have : det3 (a / 2) (3 * u / 2) (a / 2 + s / 2) (3 * u / 2 - 3 * t / 2) (a / 2 - s / 2) (3 * u / 2 - t / 2) = -(s * t) := by
      simp only [det3]; ring
    rw [this]; exact neg_ne_zero.mpr (by positivity)
  let T2 := mkTri (a / 2) (3 * u / 2) (a / 2 - s / 2) (3 * u / 2 + 3 * t / 2) (a / 2 - s / 2) (3 * u / 2 - t / 2) dT2
  let T3 := mkTri (a / 2) (3 * u / 2) (a / 2 + s / 2) (3 * u / 2 - 3 * t / 2) (a / 2 - s / 2) (3 * u / 2 - t / 2) dT3
  have c2 : (Hm s t hs ht).Congruent T2 := by
    refine Erdos634.SssCongruent.congruent_of_dist_three (dist_mk_eq ?_) (dist_mk_eq ?_) (dist_mk_eq ?_)
    · linear_combination (3 / 4) * hst
    · linear_combination hst
    · linear_combination (-1 / 4) * hst
  have c3 : (Hm s t hs ht).Congruent T3 := by
    refine Erdos634.SssCongruent.congruent_of_dist_three (dist_mk_eq ?_) (dist_mk_eq ?_) (dist_mk_eq ?_)
    · linear_combination (3 / 4) * hst
    · ring
    · linear_combination (-1 / 4) * hst
  let D2 := cdLadder T2 (Hm s t hs ht) c2 k hk
  let D3 := cdLadder T3 (Hm s t hs ht) c3 k hk
  have h2 : D2.target = P2t a u hA hU := by
    apply tri_ext
    show (ladderT T2 k hk).target.pts = _
    rw [ladderT_target_pts]
    funext i; fin_cases i
    · rfl
    · ext j; fin_cases j <;> simp [T2, P2t, mkTri_pts, mkPt_zero, mkPt_one] <;> (simp only [ha, hu]; ring)
    · ext j; fin_cases j <;> simp [T2, P2t, mkTri_pts, mkPt_zero, mkPt_one] <;> (simp only [ha, hu]; ring)
  have h3 : D3.target = P3t a u hA hU := by
    apply tri_ext
    show (ladderT T3 k hk).target.pts = _
    rw [ladderT_target_pts]
    funext i; fin_cases i
    · rfl
    · ext j; fin_cases j <;> simp [T3, P3t, mkTri_pts, mkPt_zero, mkPt_one] <;> (simp only [ha, hu]; ring)
    · ext j; fin_cases j <;> simp [T3, P3t, mkTri_pts, mkPt_zero, mkPt_one] <;> (simp only [ha, hu]; ring)
  obtain ⟨E2, hE2t, hE2m⟩ : ∃ D : CongruentDissection (k * k), D.target = P2t a u hA hU ∧ D.model = Hm s t hs ht :=
    ⟨D2, h2, rfl⟩
  obtain ⟨E3, hE3t, hE3m⟩ : ∃ D : CongruentDissection (k * k), D.target = P3t a u hA hU ∧ D.model = Hm s t hs ht :=
    ⟨D3, h3, rfl⟩
  have hh0 : mkPt (a / 2) (u / 2) ≠ 0 := mkPt_ne_zero _ _ (by positivity)
  have hv : volume (P3t a u hA hU).carrier + volume (P2t a u hA hU).carrier = volume (ABEt a u hA hU).carrier := by
    rw [vP3, vP2, vABE, ← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 2; ring
  exact ⟨combine2c (ABEt a u hA hU) (P3t a u hA hU) (P2t a u hA hU) E3 E2 hE3t hE2t (hE2m.trans hE3m.symm) (sP3 hA hU) (sP2 hA hU) _
    (a * u / 2) (crossL_ne_zero hh0) (hhP3 hA hU) (hhP2 hA hU) hv, combine2c_target _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _,
    (combine2c_model _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).trans hE3m⟩

theorem iv_core2 (k : ℕ) (hk : 0 < k) (s t a u : ℝ) (ha : a = (k : ℝ) * s) (hu : u = (k : ℝ) * t)
    (hs : 0 < s) (ht : 0 < t) (hst : s * s = 3 * (t * t)) :
    ∃ (hX : 0 < a) (hY : 0 < 3 * u) (D : CongruentDissection (k * k + (k * k + k * k))),
      D.target = Hm a (3 * u) hX hY ∧ D.model = Hm s t hs ht := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hA : 0 < a := by rw [ha]; positivity
  have hU : 0 < u := by rw [hu]; positivity
  have h3U : 0 < 3 * u := by positivity
  obtain ⟨DABE, hDt, hDm⟩ := iv_abe k hk s t a u ha hu hA hU hs ht hst
  have h1 : (quadCD s t hs ht k hk).target = Hm a u hA hU := by
    rw [quadCD_target s t hs ht k hk]; subst ha hu; rfl
  have hg0 : mkPt a (-u) ≠ 0 := mkPt_ne_zero _ _ hA.ne'
  have vH : volume (Hm a (3 * u) hA h3U).carrier = ENNReal.ofReal (3 * (a * u)) * volume stdCarrier := by
    rw [volume_carrier_Hm]; congr 2; ring
  exact ⟨hA, h3U, combine2c (Hm a (3 * u) hA h3U) (Hm a u hA hU) (ABEt a u hA hU) (quadCD s t hs ht k hk) DABE h1 hDt
    hDm (sP1 hA hU h3U) (sABE hA hU h3U) _ (a * u) (crossL_ne_zero hg0) (hgP1 hA hU) (hgABE hA hU)
    (by rw [volume_carrier_Hm, vABE, vH, ← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 2; ring), combine2c_target _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _, combine2c_model _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _⟩

theorem iv_core (k : ℕ) (hk : 0 < k) (s t : ℝ) (hs : 0 < s) (ht : 0 < t) (hst : s * s = 3 * (t * t)) :
    ∃ (hX : 0 < (k : ℝ) * s) (hY : 0 < 3 * ((k : ℝ) * t)) (D : CongruentDissection (k * k + (k * k + k * k))),
      D.target = Hm ((k : ℝ) * s) (3 * ((k : ℝ) * t)) hX hY ∧ D.model = Hm s t hs ht :=
  iv_core2 k hk s t _ _ rfl rfl hs ht hst

/-- **Clause (iv)** (construction): `ISO(ks, 3kt)`, the `(π/6, π/6, 2π/3)` triangle, is dissected into `6k²` copies of the `(π/3, π/6, π/2)` tile `H(s,t)`, `s = √3 t`. -/
theorem thm710_iv (k : ℕ) (hk : 0 < k) (s t : ℝ) (hs : 0 < s) (ht : 0 < t) (hst : s * s = 3 * (t * t)) :
    ∃ (hX : 0 < (k : ℝ) * s) (hY : 0 < 3 * ((k : ℝ) * t))
      (D : CongruentDissection ((k * k + (k * k + k * k)) + (k * k + (k * k + k * k)))),
      D.target = ISO ((k : ℝ) * s) (3 * ((k : ℝ) * t)) hX hY ∧ D.model = Hm s t hs ht ∧
      (k : ℝ) * s / (3 * ((k : ℝ) * t)) = s / (3 * t) := by
  obtain ⟨hX, hY, D, hT, hM⟩ := iv_core k hk s t hs ht hst
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  refine ⟨hX, hY, glueMirror _ _ hX hY D hT, rfl, hM, ?_⟩
  field_simp

end Erdos634.Draft.BeesonT710

#print axioms Erdos634.Draft.BeesonT710.iv_core
#print axioms Erdos634.Draft.BeesonT710.thm710_iv
