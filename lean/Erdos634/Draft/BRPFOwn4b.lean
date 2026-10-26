import Mathlib
import Erdos634.Draft.BRPFOwn4a
import Erdos634.Draft.BRPFW4L34e1
import Erdos634.Draft.B633NC

/-!
# BRPFOwn4b: the angles of the tile `(km, k^2 - m^2, k^2)` and of the isosceles-beta triangle `(k^3, k^3, m (3k^2 - m^2))`, for general `(m, k)`  (NOTE/UNAUDITED)
Credit: Michael Beeson and Rosu (Lemmas 25, 26, 35), Laczkovich, Bonfioli, Zhang, Paliy, Herdt.
* `cos_betaT_gen`: `cos (betaT m k) = m (3k^2 - m^2) / (2 k^3)`; `alphaT_pos_gen`, `betaT_pos_gen`, `rel_gen`.
* `hmodel_gen`: for a `CongruentDissection` whose model has sides `(km, k^2 - m^2, k^2)`, every angle of every tile is `alpha`, `beta` or `gamma = 2 alpha + beta` (`alphaT m k`, `betaT m k`).
* `iso_corner_beta`, `iso_apex`: in a triangle with sides `(k^3, k^3, m (3k^2 - m^2))` (the base opposite the apex) the base angles are `beta` and the apex angle is `3 alpha`.
-/

open scoped Classical
open Erdos634.Geometry Erdos634.BaseBetaTargetCoord

namespace Erdos634.Draft.BRPFW4

variable {N : ℕ}

theorem cos_betaT_gen (m k : ℕ) (hm : 1 ≤ m) (hmk : m < k) :
    Real.cos (betaT m k) = (m : ℝ) * (3 * (k : ℝ) ^ 2 - (m : ℝ) ^ 2) / (2 * (k : ℝ) ^ 3) := by
  have hk : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hmk' : (m : ℝ) < k := by exact_mod_cast hmk
  set cb : ℝ := (m : ℝ) * (3 * (k : ℝ) ^ 2 - (m : ℝ) ^ 2) / (2 * (k : ℝ) ^ 3) with hcb
  have hcb_eq : baseLen (m : ℝ) (k : ℝ) / (2 * (k : ℝ) ^ 3) = cb := by
    unfold baseLen Nq; rw [hcb]
  have hcb0 : 0 ≤ cb := by rw [hcb]; apply div_nonneg <;> nlinarith [mul_pos hm0 hk]
  have hcb1 : cb ≤ 1 := by
    rw [hcb, div_le_one (by positivity)]
    nlinarith [mul_pos hm0 hk, mul_pos (sub_pos.2 hmk') hk, mul_pos (mul_pos (sub_pos.2 hmk') (sub_pos.2 hmk')) (add_pos hm0 hk)]
  have hβ : betaT m k = Real.arccos cb := by
    show modelBeta (m : ℝ) (k : ℝ) = _
    unfold modelBeta; rw [hcb_eq]
  rw [hβ]; exact Real.cos_arccos (by linarith) hcb1

theorem alphaT_mem_gen (m k : ℕ) (hm : 1 ≤ m) (hmk : m < k) : 0 ≤ alphaT m k ∧ alphaT m k ≤ Real.pi := by
  have hα : alphaT m k = (Real.pi - 2 * betaT m k) / 3 := rfl
  have hk : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hβ0 : 0 ≤ betaT m k := Real.arccos_nonneg _
  have hβl : betaT m k ≤ Real.pi / 2 := by
    show modelBeta (m : ℝ) (k : ℝ) ≤ _
    unfold modelBeta
    refine Real.arccos_le_pi_div_two.mpr ?_
    apply div_nonneg
    · unfold baseLen Nq
      have hmk' : (m : ℝ) < k := by exact_mod_cast hmk
      nlinarith [mul_pos hm0 hk]
    · positivity
  constructor <;> linarith [Real.pi_pos]

theorem betaT_mem_gen (m k : ℕ) : 0 ≤ betaT m k ∧ betaT m k ≤ Real.pi :=
  ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩

theorem alphaT_pos_gen (m k : ℕ) (hm : 1 ≤ m) (hmk : m < k) : 0 < alphaT m k := by
  rcases (alphaT_mem_gen m k hm hmk).1.lt_or_eq with h | h
  · exact h
  · exfalso
    have hc := cos_alphaT_gen m k hm hmk
    rw [← h] at hc; simp at hc
    have hk : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    have : (0 : ℝ) < (m : ℝ) ^ 2 / (2 * (k : ℝ) ^ 2) := by positivity
    linarith

theorem betaT_pos_gen (m k : ℕ) (hm : 1 ≤ m) (hmk : m < k) : 0 < betaT m k := by
  rcases (betaT_mem_gen m k).1.lt_or_eq with h | h
  · exact h
  · exfalso
    have hc := cos_betaT_gen m k hm hmk
    rw [← h] at hc; simp at hc
    have hk : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    have hmk' : (m : ℝ) < k := by exact_mod_cast hmk
    rw [eq_div_iff (by positivity)] at hc
    nlinarith [mul_pos hm0 hk, mul_pos (sub_pos.2 hmk') hk, mul_pos (mul_pos (sub_pos.2 hmk') (sub_pos.2 hmk')) (add_pos hm0 hk)]

theorem rel_gen (m k : ℕ) : 3 * alphaT m k + 2 * betaT m k = Real.pi :=
  modelAngle_rel ((m : ℕ) : ℝ) ((k : ℕ) : ℝ)

theorem cosAng_eq' (p q r : Plane) (d1 d2 d3 c : ℝ) (h1 : dist p q = d1) (h2 : dist r q = d2) (h3 : dist p r = d3)
    (hd1 : 0 < d1) (hd2 : 0 < d2) (hc : (d1 ^ 2 + d2 ^ 2 - d3 ^ 2) = 2 * d1 * d2 * c) :
    Real.cos (cornerAngle p q r) = c := by
  have h := EuclideanGeometry.law_cos p q r
  rw [h1, h2, h3] at h
  unfold cornerAngle
  have : 2 * d1 * d2 * Real.cos (EuclideanGeometry.angle p q r) = 2 * d1 * d2 * c := by nlinarith [h]
  exact mul_left_cancel₀ (by positivity) this


theorem angleAt_eq_corner (T : Erdos634.Geometry.Tri) (v u w : Fin 3) (huv : v ≠ u) (hvw : v ≠ w) (huw : u ≠ w) :
    T.angleAt v = cornerAngle (T.pts u) (T.pts v) (T.pts w) := by
  have key : ∀ v u w : Fin 3, v ≠ u → v ≠ w → u ≠ w → (u = v + 1 ∧ w = v + 2) ∨ (u = v + 2 ∧ w = v + 1) := by decide
  rcases key v u w huv hvw huw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · unfold Erdos634.Geometry.Tri.angleAt cornerAngle; exact EuclideanGeometry.angle_comm _ _ _

theorem cornerAngle_mem' (p q r : Plane) : 0 ≤ cornerAngle p q r ∧ cornerAngle p q r ≤ Real.pi :=
  ⟨EuclideanGeometry.angle_nonneg _ _ _, EuclideanGeometry.angle_le_pi _ _ _⟩

theorem model_angle_values (D₀ : CongruentDissection N) (m k : ℕ) (hm : 1 ≤ m) (hmk : m < k)
    (hMod : Erdos634.Draft.FDBBaseBetaE1.HasSides D₀.model ((m : ℝ) * k) ((k : ℝ) ^ 2 - (m : ℝ) ^ 2) ((k : ℝ) ^ 2)) :
    ∃ τ : Equiv.Perm (Fin 3), D₀.model.angleAt (τ 0) = alphaT m k ∧ D₀.model.angleAt (τ 1) = betaT m k ∧
      D₀.model.angleAt (τ 2) = 2 * alphaT m k + betaT m k := by
  obtain ⟨τ, h1, h2, h3⟩ := hMod
  have hk : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hmk' : (m : ℝ) < k := by exact_mod_cast hmk
  have hb : 0 < (k : ℝ) ^ 2 - (m : ℝ) ^ 2 := by nlinarith
  have n01 : τ 0 ≠ τ 1 := τ.injective.ne (by decide)
  have n02 : τ 0 ≠ τ 2 := τ.injective.ne (by decide)
  have n12 : τ 1 ≠ τ 2 := τ.injective.ne (by decide)
  have A0 : D₀.model.angleAt (τ 0) = alphaT m k := by
    rw [angleAt_eq_corner _ _ (τ 1) (τ 2) n01 n02 n12]
    have hc := cosAng_eq' (D₀.model.pts (τ 1)) (D₀.model.pts (τ 0)) (D₀.model.pts (τ 2)) ((k : ℝ) ^ 2) ((k : ℝ) ^ 2 - (m : ℝ) ^ 2)
      ((m : ℝ) * k) (1 - (m : ℝ) ^ 2 / (2 * (k : ℝ) ^ 2)) ((dist_comm _ _).trans h3) h2 h1 (by positivity) hb
      (by field_simp; ring)
    exact Real.injOn_cos (cornerAngle_mem' _ _ _) (alphaT_mem_gen m k hm hmk) (hc.trans (cos_alphaT_gen m k hm hmk).symm)
  have A1 : D₀.model.angleAt (τ 1) = betaT m k := by
    rw [angleAt_eq_corner _ _ (τ 2) (τ 0) n12 n01.symm n02.symm]
    have hc := cosAng_eq' (D₀.model.pts (τ 2)) (D₀.model.pts (τ 1)) (D₀.model.pts (τ 0)) ((m : ℝ) * k) ((k : ℝ) ^ 2)
      ((k : ℝ) ^ 2 - (m : ℝ) ^ 2) ((m : ℝ) * (3 * (k : ℝ) ^ 2 - (m : ℝ) ^ 2) / (2 * (k : ℝ) ^ 3))
      ((dist_comm _ _).trans h1) h3 h2 (by positivity) (by positivity) (by field_simp; ring)
    exact Real.injOn_cos (cornerAngle_mem' _ _ _) (betaT_mem_gen m k) (hc.trans (cos_betaT_gen m k hm hmk).symm)
  refine ⟨τ, A0, A1, ?_⟩
  have hs := Erdos634.Draft.LaczFormal.angleAt_sum D₀.model
  have hperm : ∀ f : Fin 3 → ℝ, f (τ 0) + f (τ 1) + f (τ 2) = f 0 + f 1 + f 2 := by
    intro f
    have := Equiv.sum_comp τ f
    simpa [Fin.sum_univ_three] using this
  have := hperm (fun j => D₀.model.angleAt j)
  simp only at this
  have hrel := rel_gen m k
  linarith


theorem hmodel_gen (D₀ : CongruentDissection N) (m k : ℕ) (hm : 1 ≤ m) (hmk : m < k)
    (hMod : Erdos634.Draft.FDBBaseBetaE1.HasSides D₀.model ((m : ℝ) * k) ((k : ℝ) ^ 2 - (m : ℝ) ^ 2) ((k : ℝ) ^ 2)) :
    ∀ (i : Fin N) (j : Fin 3),
      cornerAngle ((D₀.tile i).pts (j + 1)) ((D₀.tile i).pts j) ((D₀.tile i).pts (j + 2))
        ∈ ({alphaT m k, betaT m k, 2 * alphaT m k + betaT m k} : Finset ℝ) := by
  obtain ⟨τ, A0, A1, A2⟩ := model_angle_values D₀ m k hm hmk hMod
  have hmodel : ∀ l : Fin 3, D₀.model.angleAt l ∈ ({alphaT m k, betaT m k, 2 * alphaT m k + betaT m k} : Finset ℝ) := by
    intro l
    obtain ⟨i, rfl⟩ : ∃ i : Fin 3, τ i = l := ⟨τ.symm l, by simp⟩
    fin_cases i
    · show D₀.model.angleAt (τ 0) ∈ _; rw [A0]; simp
    · show D₀.model.angleAt (τ 1) ∈ _; rw [A1]; simp
    · show D₀.model.angleAt (τ 2) ∈ _; rw [A2]; simp
  intro i j
  have hp := Erdos634.Draft.B633NC.congr_angle_perm (D₀.tiles_congruent i)
  have hmem : (D₀.tile i).angleAt j ∈ [D₀.model.angleAt 0, D₀.model.angleAt 1, D₀.model.angleAt 2] := by
    rw [← hp.mem_iff]
    fin_cases j <;> simp
  have : (D₀.tile i).angleAt j = cornerAngle ((D₀.tile i).pts (j + 1)) ((D₀.tile i).pts j) ((D₀.tile i).pts (j + 2)) := rfl
  rw [← this]
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hmem
  rcases hmem with h | h | h <;> rw [h] <;> exact hmodel _

/-- the isosceles-beta triangle `(k^3, k^3, m (3k^2 - m^2))`: base angles `beta`, apex angle `3 alpha` -/
theorem iso_angles (T : Erdos634.Geometry.Tri) (m k : ℕ) (hm : 1 ≤ m) (hmk : m < k)
    (hT : Erdos634.Draft.FDBBaseBetaE1.HasSides T ((k : ℝ) ^ 3) ((k : ℝ) ^ 3) ((m : ℝ) * (3 * (k : ℝ) ^ 2 - (m : ℝ) ^ 2))) :
    ∃ τ : Equiv.Perm (Fin 3), T.angleAt (τ 0) = betaT m k ∧ T.angleAt (τ 1) = betaT m k ∧ T.angleAt (τ 2) = 3 * alphaT m k ∧
      dist (T.pts (τ 1)) (T.pts (τ 2)) = (k : ℝ) ^ 3 ∧ dist (T.pts (τ 2)) (T.pts (τ 0)) = (k : ℝ) ^ 3 ∧
      dist (T.pts (τ 0)) (T.pts (τ 1)) = (m : ℝ) * (3 * (k : ℝ) ^ 2 - (m : ℝ) ^ 2) := by
  obtain ⟨τ, h1, h2, h3⟩ := hT
  have hk : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hmk' : (m : ℝ) < k := by exact_mod_cast hmk
  have hY : 0 < (m : ℝ) * (3 * (k : ℝ) ^ 2 - (m : ℝ) ^ 2) := by
    have : 0 < 3 * (k : ℝ) ^ 2 - (m : ℝ) ^ 2 := by nlinarith
    positivity
  have n01 : τ 0 ≠ τ 1 := τ.injective.ne (by decide)
  have n02 : τ 0 ≠ τ 2 := τ.injective.ne (by decide)
  have n12 : τ 1 ≠ τ 2 := τ.injective.ne (by decide)
  have B0 : T.angleAt (τ 0) = betaT m k := by
    rw [angleAt_eq_corner _ _ (τ 1) (τ 2) n01 n02 n12]
    have hc := cosAng_eq' (T.pts (τ 1)) (T.pts (τ 0)) (T.pts (τ 2)) ((m : ℝ) * (3 * (k : ℝ) ^ 2 - (m : ℝ) ^ 2)) ((k : ℝ) ^ 3)
      ((k : ℝ) ^ 3) ((m : ℝ) * (3 * (k : ℝ) ^ 2 - (m : ℝ) ^ 2) / (2 * (k : ℝ) ^ 3)) ((dist_comm _ _).trans h3) h2 h1 hY
      (by positivity) (by field_simp; ring)
    exact Real.injOn_cos (cornerAngle_mem' _ _ _) (betaT_mem_gen m k) (hc.trans (cos_betaT_gen m k hm hmk).symm)
  have B1 : T.angleAt (τ 1) = betaT m k := by
    rw [angleAt_eq_corner _ _ (τ 2) (τ 0) n12 n01.symm n02.symm]
    have hc := cosAng_eq' (T.pts (τ 2)) (T.pts (τ 1)) (T.pts (τ 0)) ((k : ℝ) ^ 3) ((m : ℝ) * (3 * (k : ℝ) ^ 2 - (m : ℝ) ^ 2))
      ((k : ℝ) ^ 3) ((m : ℝ) * (3 * (k : ℝ) ^ 2 - (m : ℝ) ^ 2) / (2 * (k : ℝ) ^ 3)) ((dist_comm _ _).trans h1) h3 h2
      (by positivity) hY (by field_simp; ring)
    exact Real.injOn_cos (cornerAngle_mem' _ _ _) (betaT_mem_gen m k) (hc.trans (cos_betaT_gen m k hm hmk).symm)
  refine ⟨τ, B0, B1, ?_, h1, h2, h3⟩
  have hs := Erdos634.Draft.LaczFormal.angleAt_sum T
  have hperm : ∀ f : Fin 3 → ℝ, f (τ 0) + f (τ 1) + f (τ 2) = f 0 + f 1 + f 2 := by
    intro f
    have := Equiv.sum_comp τ f
    simpa [Fin.sum_univ_three] using this
  have := hperm (fun j => T.angleAt j)
  simp only at this
  have hrel := rel_gen m k
  linarith

end Erdos634.Draft.BRPFW4

#print axioms Erdos634.Draft.BRPFW4.cos_betaT_gen
#print axioms Erdos634.Draft.BRPFW4.betaT_pos_gen
#print axioms Erdos634.Draft.BRPFW4.model_angle_values
#print axioms Erdos634.Draft.BRPFW4.hmodel_gen
#print axioms Erdos634.Draft.BRPFW4.iso_angles
