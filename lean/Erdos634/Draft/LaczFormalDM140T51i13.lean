-- Draft/LaczFormalDM140T51i13.lean -- Laczkovich (Discrete Math. 140 (1995)) THEOREM 5.3, the clause `s(T) <= 4` (similar pieces), from the printed Thm 5.1 (`thm51_similar`).
--   `sSet T` = the similarity classes (angle multisets) of models of dissections of `T` into finitely many triangles similar to the model (`SimRD`, any N); `sT T` = its cardinality.
--   `shape_cases`: for `T` with rational angles, not equilateral, the class of a piece is `shape T`, or the (ii)-class `{alpha, pi/2 - alpha, pi/2}` (alpha the repeated angle of `T`),
--   or one of the special classes of the printed cases (iv)-(vii).  `thm53_sT_le_four`: `(sSet T).Finite` and `sT T <= 4`.
-- NOTE, UNAUDITED.  Credit: Laczkovich (Discrete Math. 140 (1995) Thm 5.3), Beeson-Zhang.
import Erdos634.Draft.LaczFormalDM140T51i12

open scoped Classical
open Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal.RG Erdos634.TilePlacement
open Erdos634.Draft.LaczFormal4 (T3 Out)
open Erdos634.Draft.LaczFormal4.T51d (Out51)
open Erdos634.Draft.LaczFormal.T51i4 (Case7)
open Erdos634.Draft.LaczFormal.T51i11
open Erdos634.Draft.LaczFormal.T51i12
open Erdos634.Laczkovich9 (shape shape_perm angle_sum3 eq_of_two_pairs not_all_eq)

namespace Erdos634.Draft.LaczFormal.T51i13

variable {N : ℕ}

noncomputable abbrev tIV : Multiset ℝ := {Real.pi / 6, Real.pi / 3, Real.pi / 2}
noncomputable abbrev sIV : Multiset ℝ := {Real.pi / 6, Real.pi / 6, 2 * Real.pi / 3}
noncomputable abbrev tV : Multiset ℝ := {3 * Real.pi / 10, 3 * Real.pi / 10, 4 * Real.pi / 10}
noncomputable abbrev sV : Multiset ℝ := {Real.pi / 10, 3 * Real.pi / 10, 6 * Real.pi / 10}
noncomputable abbrev tVI : Multiset ℝ := {Real.pi / 10, Real.pi / 10, 8 * Real.pi / 10}
noncomputable abbrev sVI : Multiset ℝ := {Real.pi / 10, 2 * Real.pi / 10, 7 * Real.pi / 10}
noncomputable abbrev tVII : Multiset ℝ := {Real.pi / 4, Real.pi / 4, Real.pi / 2}
noncomputable abbrev sA : Multiset ℝ := {Real.pi / 8, Real.pi / 4, 5 * Real.pi / 8}
noncomputable abbrev sB : Multiset ℝ := {Real.pi / 4, Real.pi / 3, 5 * Real.pi / 12}
noncomputable abbrev sC : Multiset ℝ := {Real.pi / 12, Real.pi / 4, 2 * Real.pi / 3}

theorem mem3 {x a b c : ℝ} : x ∈ ({a, b, c} : Multiset ℝ) ↔ x = a ∨ x = b ∨ x = c := by simp

theorem ms_ne {x : ℝ} {A B : Multiset ℝ} (hA : x ∈ A) (hB : x ∉ B) : A ≠ B := fun h => hB (h ▸ hA)

theorem ne_IV_V : tIV ≠ tV := ms_ne (x := Real.pi / 6) (by simp) (by rw [mem3]; have := Real.pi_pos; rintro (h | h | h) <;> linarith)
theorem ne_IV_VI : tIV ≠ tVI := ms_ne (x := Real.pi / 6) (by simp) (by rw [mem3]; have := Real.pi_pos; rintro (h | h | h) <;> linarith)
theorem ne_IV_VII : tIV ≠ tVII := ms_ne (x := Real.pi / 6) (by simp) (by rw [mem3]; have := Real.pi_pos; rintro (h | h | h) <;> linarith)
theorem ne_V_VI : tV ≠ tVI := ms_ne (x := 3 * Real.pi / 10) (by simp) (by rw [mem3]; have := Real.pi_pos; rintro (h | h | h) <;> linarith)
theorem ne_V_VII : tV ≠ tVII := ms_ne (x := 3 * Real.pi / 10) (by simp) (by rw [mem3]; have := Real.pi_pos; rintro (h | h | h) <;> linarith)
theorem ne_VI_VII : tVI ≠ tVII := ms_ne (x := Real.pi / 10) (by simp) (by rw [mem3]; have := Real.pi_pos; rintro (h | h | h) <;> linarith)

theorem shape_cases (D : SimRD N) (T : Tri) (hreg : D.region = T.carrier) (hrat : ∀ k, Rt (T.angleAt k))
    (hne : ∃ k, T.angleAt k ≠ Real.pi / 3) :
    shape D.model = shape T ∨
    (∃ (α : ℝ) (j₁ j₂ : Fin 3), j₁ ≠ j₂ ∧ T.angleAt j₁ = α ∧ T.angleAt j₂ = α ∧
      shape D.model = {α, Real.pi / 2 - α, Real.pi / 2}) ∨
    (shape T = tIV ∧ shape D.model = sIV) ∨ (shape T = tV ∧ shape D.model = sV) ∨ (shape T = tVI ∧ shape D.model = sVI) ∨
    (shape T = tVII ∧ (shape D.model = sA ∨ shape D.model = sB ∨ shape D.model = sC)) := by
  have hmr := model_rational D T hreg hrat hne
  obtain ⟨σ, ρ, h⟩ := Erdos634.Draft.LaczFormal.T51i10.thm51_similar D T hreg hmr
  have hsm : shape D.model = {D.model.angleAt (σ 0), D.model.angleAt (σ 1), D.model.angleAt (σ 2)} := shape_perm D.model σ
  have hsT : shape T = {T.angleAt (ρ 0), T.angleAt (ρ 1), T.angleAt (ρ 2)} := shape_perm T ρ
  have hsum := sum_perm3 D.model σ
  have hne' : ¬ (T.angleAt (ρ 0) = Real.pi / 3 ∧ T.angleAt (ρ 1) = Real.pi / 3 ∧ T.angleAt (ρ 2) = Real.pi / 3) := by
    rintro ⟨e0, e1, e2⟩
    obtain ⟨k, hk⟩ := hne
    apply hk
    have : ∀ i, T.angleAt (ρ i) = Real.pi / 3 := by intro i; fin_cases i <;> assumption
    simpa using this (ρ.symm k)
  unfold Erdos634.Draft.LaczFormal4.T51d.Out51 at h
  rcases h with h | ⟨hg, h⟩ | ⟨h, -⟩ | ⟨ha, hb, hg, h⟩ | ⟨ha, hb, hg, h⟩ | ⟨ha, hb, hg, h⟩ | ⟨hc, h⟩
  · left; rw [hsm, hsT]; exact (T3_ms h).symm
  · right; left
    obtain ⟨i, j, hij, hi, hj⟩ := T3_twice (fun k => T.angleAt (ρ k)) h
    refine ⟨_, ρ i, ρ j, ρ.injective.ne hij, hi, hj, ?_⟩
    have hb : D.model.angleAt (σ 1) = Real.pi / 2 - D.model.angleAt (σ 0) := by linarith
    rw [hsm, hb, hg]
  · exfalso; exact hne' (T3_eq h)
  · right; right; left
    refine ⟨by rw [hsT]; exact T3_ms h, ?_⟩
    rw [hsm, ha, hb, hg]
  · right; right; right; left
    refine ⟨by rw [hsT]; exact T3_ms h, ?_⟩
    rw [hsm, ha, hb, hg]
  · right; right; right; right; left
    refine ⟨by rw [hsT]; exact T3_ms h, ?_⟩
    rw [hsm, ha, hb, hg]
  · right; right; right; right; right
    refine ⟨by rw [hsT]; exact T3_ms h, ?_⟩
    rcases hc with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩
    · left; rw [hsm, a, b, c]
    · right; left; rw [hsm, a, b, c]
    · right; right; rw [hsm, a, b, c]

end Erdos634.Draft.LaczFormal.T51i13

#print axioms Erdos634.Draft.LaczFormal.T51i13.shape_cases
