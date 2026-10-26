import Mathlib
import Erdos634.Draft.BeesonRowSect10
import Erdos634.Dissection

/-!
# BRPF D: Beeson-Rosu Lemma 40 (the trisector decomposition), PRINTED form: pure metric statement, no tiling

NOTE, UNAUDITED.  Credit: Michael Beeson and Rosu (arXiv 2607.23453 v3, Lemma 40), Laczkovich, Bonfioli, Zhang, Paliy, Herdt.
Formalization debt, not progress on the /goal outcomes.

Printed: `ABC` isosceles with base angles `beta` at `A`, `C` and apex `3 alpha` at `B`; `(a,b,c) = (km, k^2-m^2, k^2)` the sides of a triangle with angles `(alpha, beta, gamma)`;
`|AB| = |CB| = j k c`.  `E` on `AC` with `angle ABE = alpha` (the trisector nearer `A`).  Then `|AE| = jka`, `|BE| = jkb` (triangle `ABE` similar to the tile, ratio `jk`),
`EBC` has angles `2 alpha` at `B`, `beta` at `C`, `alpha + beta` at `E`, `|EC| = jm(b+c)`, and `|AC| = |AE| + |EC| = jm(b+2c)`.
The tile enters through its law of sines (`la`, `lb`) and `3 alpha + 2 beta = pi`.  The old `BeesonMap31d.glue_trisector` is the converse (gluing) direction used for Theorem 41.
-/

open EuclideanGeometry

namespace Erdos634.Draft.BRPFD

theorem lemma40 {A B C E : Erdos634.Geometry.Plane} {α β γ a b c j : ℝ} {k m : ℕ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hs : α + β + γ = Real.pi) (h3 : 3 * α + 2 * β = Real.pi)
    (hm : 0 < m) (hmk : m < k) (ha' : a = (k : ℝ) * m) (hb' : b = (k : ℝ) ^ 2 - (m : ℝ) ^ 2) (hc' : c = (k : ℝ) ^ 2)
    (la : a * Real.sin γ = c * Real.sin α) (lb : b * Real.sin γ = c * Real.sin β) (hj : 0 < j)
    (hAB : dist A B = j * k * c) (hCB : dist C B = j * k * c)
    (hA : ∠ C A B = β) (hE : Sbtw ℝ A E C) (hABE : ∠ A B E = α) :
    dist A E = j * k * a ∧ dist B E = j * k * b ∧
    ∠ E B C = 2 * α ∧ ∠ E C B = β ∧ ∠ B E C = α + β ∧
    dist E C = j * m * (b + c) ∧ dist A E + dist E C = dist A C ∧ dist A C = j * m * (b + 2 * c) := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hmkR : (m : ℝ) < k := by exact_mod_cast hmk
  have hc0 : 0 < c := by rw [hc']; positivity
  have ha0 : 0 < a := by rw [ha']; positivity
  have hb0 : 0 < b := by rw [hb']; nlinarith
  have hpi := Real.pi_pos
  have hsinγ : 0 < Real.sin γ := Real.sin_pos_of_pos_of_lt_pi hγ (by linarith)
  have hsinα : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα (by linarith)
  have hsinβ : 0 < Real.sin β := Real.sin_pos_of_pos_of_lt_pi hβ (by linarith)
  have hAE : A ≠ E := hE.left_ne
  have hEC : E ≠ C := hE.ne_right
  have hAEdist : 0 < dist A E := dist_pos.mpr hAE
  -- angle at A in triangle ABE
  have hBAE : ∠ E A B = β := by
    rw [angle_comm, hE.angle_eq_right B, angle_comm]; exact hA
  have hAEB : ∠ A E B = Real.pi - α - β := by
    have := angle_add_angle_add_angle_eq_pi E (show B ≠ A from fun h => by
      rw [h, dist_self] at hAB; have : 0 < j * k * c := mul_pos (mul_pos hj hkR) hc0
      linarith)
    -- ∠ A B E + ∠ B E A + ∠ E A B = π
    rw [angle_comm B E A] at this
    rw [hABE, hBAE] at this
    linarith
  have hsinAEB : Real.sin (∠ A E B) = Real.sin γ := by
    rw [hAEB, show Real.pi - α - β = Real.pi - (α + β) by ring, Real.sin_pi_sub,
      show α + β = Real.pi - γ by linarith, Real.sin_pi_sub]
  -- law of sines in A B E
  have l1 := law_sin A B E   -- sin ∠ABE * dist B E = sin ∠EAB * dist E A
  have l2 := law_sin B E A   -- sin ∠BEA * dist E A = sin ∠ABE * dist A B
  rw [hABE, hBAE, dist_comm E A] at l1
  rw [angle_comm B E A, hsinAEB, hABE, dist_comm E A] at l2
  have hAEv : dist A E = j * k * a := by
    have : Real.sin γ * dist A E = Real.sin α * (j * k * c) := by rw [← hAB]; exact l2
    have h2 : Real.sin γ * (dist A E - j * k * a) = 0 := by
      have : Real.sin γ * dist A E - Real.sin γ * (j * k * a) = 0 := by
        have e : Real.sin γ * (j * k * a) = j * k * (a * Real.sin γ) := by ring
        rw [e, la]; linarith
      linarith
    rcases mul_eq_zero.mp h2 with h | h
    · exact absurd h hsinγ.ne'
    · linarith
  have hBEv : dist B E = j * k * b := by
    have h2 : Real.sin α * (dist B E - j * k * b) = 0 := by
      have e : Real.sin α * (j * k * b) = j * k * (b * Real.sin α) := by ring
      have hba : b * Real.sin α = a * Real.sin β := by
        have : (b * Real.sin α) * Real.sin γ = (a * Real.sin β) * Real.sin γ := by
          have e1 : (b * Real.sin α) * Real.sin γ = (b * Real.sin γ) * Real.sin α := by ring
          have e2 : (a * Real.sin β) * Real.sin γ = (a * Real.sin γ) * Real.sin β := by ring
          rw [e1, e2, lb, la]; ring
        exact mul_right_cancel₀ hsinγ.ne' this
      have : Real.sin α * dist B E = Real.sin β * dist A E := by linarith
      rw [hAEv] at this
      nlinarith [hba]
    rcases mul_eq_zero.mp h2 with h | h
    · exact absurd h hsinα.ne'
    · linarith
  -- triangle E B C
  have hBEC : ∠ B E C = α + β := by
    have := angle_add_angle_eq_pi_of_angle_eq_pi B hE.angle₁₂₃_eq_pi
    rw [angle_comm B E A] at this
    linarith [hAEB]
  have hBAC : ∠ B A C = ∠ B C A := angle_eq_angle_of_dist_eq (by rw [dist_comm B A, dist_comm B C]; rw [hAB, hCB])
  have hECB : ∠ E C B = β := by
    have h1 : ∠ E C B = ∠ A C B := hE.symm.angle_eq_left B
    rw [h1, angle_comm A C B, ← hBAC, angle_comm B A C]; exact hA
  have hEBC : ∠ E B C = 2 * α := by
    have hne : B ≠ E := fun h => by
      rw [h, dist_self] at hBEv; have : 0 < j * k * b := mul_pos (mul_pos hj hkR) hb0
      linarith
    have := angle_add_angle_add_angle_eq_pi C hne
    -- ∠ E B C + ∠ B C E + ∠ C E B = π
    rw [angle_comm B C E, hECB, angle_comm C E B, hBEC] at this
    linarith
  have l3 := law_sin B E C  -- sin ∠BEC * dist E C = sin ∠CBE * dist C B
  rw [hBEC, angle_comm C B E, hEBC, hCB] at l3
  have hsinab : Real.sin (α + β) = Real.sin γ := by
    rw [show α + β = Real.pi - γ by linarith, Real.sin_pi_sub]
  rw [hsinab, Real.sin_two_mul] at l3
  obtain ⟨-, -, -, -, -, -, hcosα⟩ := Erdos634.BeesonRow.lemma25 α β γ a b c hα hβ hγ hs h3 ha0 hb0 hc0 la lb
  have hECv : dist E C = j * m * (b + c) := by
    have this : Real.sin γ * dist E C = 2 * Real.sin α * Real.cos α * (j * k * c) := l3
    rw [hcosα] at this
    have hsa : Real.sin α = a * Real.sin γ / c := by field_simp; linarith
    rw [hsa] at this
    have key : Real.sin γ * dist E C = Real.sin γ * (j * k * a * (b + c) / c) := by
      rw [this]; field_simp
    have h1 : dist E C = j * k * a * (b + c) / c := mul_left_cancel₀ hsinγ.ne' key
    rw [h1, ha', hc']
    field_simp
  have hsum : dist A E + dist E C = dist A C := hE.wbtw.dist_add_dist
  refine ⟨hAEv, hBEv, hEBC, hECB, hBEC, hECv, hsum, ?_⟩
  rw [← hsum, hAEv, hECv, ha', hc', hb']
  ring
end Erdos634.Draft.BRPFD

#print axioms Erdos634.Draft.BRPFD.lemma40
