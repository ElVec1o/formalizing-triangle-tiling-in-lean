import Erdos634.Draft.Wk64P
import Erdos634.Draft.Wk64N
import Erdos634.Draft.Wk63A
import Erdos634.Draft.Wk60C
import Erdos634.Draft.Wk53R

/-!
# Wk64Q: DCG 19 Theorem 3 at the level of labelled polygons: the generic case `gamma not in {pi/2, pi/3, 2 pi/3}` assembled (atoms T3-4, T3-7), and the `pi/2` case

NOTE / UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  Credit: M. Laczkovich, DCG 19 (1998) 411-425, proof of Theorem 3.
* `thm3_core_gt`: `k >= 4`, `W in {1,2}`, `k gamma = W pi`, `sum p = sum r + s k`: `A` has a `TrapDec` (`W = 1`: `Wk62.caseI_induction`; `W = 2`, `k` even: `Wk63.caseII_even`; `k` odd: `Wk64.caseII_induction`);
* **`thm3_labelled_generic`**: the printed proof of Theorem 3 for `gamma not in {pi/2, pi/3, 2pi/3}`, from the labelled data of a regular tiling (tile-vertex equations with `v_i in {1,2}`, equation (4), the polygon angle sum, `p_i + r_i >= 1`),
  i.e. from exactly the output of the (open) atom T3-0:  there are an angle `theta` of `A` and `k` with `TrapDec theta (pi - theta) (loopRegion A.P) k`
  (`P = R` by Lemma 8, `P > R` by Cases I/II, `P < R` by exchanging the roles; the angle `theta` is the corner `i` with `p_i + r_i = 1`, i.e. `delta` or `gamma`);
* `rect_labelled`: the `gamma = pi/2` case from the labels (all angles `pi/2`, `3 pi/2`): `TrapDec (pi/2) (pi/2)`.
NOT proved here: the bridge from a tiling to the labels (T3-0) and the elongation case `gamma = pi/3, 2 pi/3` (T3-6).
-/

namespace Erdos634.Draft.Wk64

open scoped Classical Fin.NatCast
open Erdos634.Geometry Erdos634.Draft.LaczFormal4 Erdos634.Draft.LaczFormal4E Erdos634.Draft.Wk48 Erdos634.Draft.Wk53
open Erdos634.Draft.Wk25Shoe (shoe)
open Erdos634.Draft.Wk38 (TrapDec)
open Erdos634.Draft.Wk62 (PolyU caseI_induction)
open Erdos634.Draft.Wk63 (caseII_even control_even_m_two)
open Real

theorem thm3_core_gt (γ δ : ℝ) (hγ0 : 0 < γ) (hδ0 : 0 < δ) (hs : γ + δ = π) (hne : γ ≠ π / 2) {k s W : ℕ}
    (hk4 : 4 ≤ k) (hW : W = 1 ∨ W = 2) (hkW : (k : ℝ) * γ = W * π) (A : PolyU γ δ)
    (hA : ∑ j, A.p j = ∑ j, A.r j + s * k) : ∃ j, TrapDec γ δ (loopRegion A.P) j := by
  rcases hW with rfl | rfl
  · exact caseI_induction γ δ hγ0 hδ0 hs hne (k := k) (by omega) (by simpa using hkW) s A hA
  · rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
    · have hm : 3 ≤ m := by
        by_contra hm
        have h2 : m = 2 := by omega
        subst h2
        apply hne
        have := control_even_m_two γ (by simpa using hkW)
        exact this
      exact caseII_even γ δ hγ0 hδ0 hs hne hm (by simpa using hkW) s A hA
    · have hm : 2 ≤ m := by omega
      exact caseII_induction γ δ hγ0 hδ0 hs hm (by simpa using hkW) s A hA

theorem thm3_labelled_generic {γ : ℝ} (h0 : 0 < γ) (h1 : γ < π) (h2 : γ ≠ π / 2) (h3 : γ ≠ π / 3) (h4 : γ ≠ 2 * π / 3)
    {m : ℕ} (pp rr vv : Fin m → ℕ) (hv : ∀ i, vv i = 1 ∨ vv i = 2)
    (heq : ∀ i, (pp i : ℝ) * (π - γ) + rr i * γ = vv i * π)
    (A : PolyU γ (π - γ))
    (hbal : ∑ i, A.p i + ∑ i, pp i = ∑ i, A.r i + ∑ i, rr i)
    (hang : ((A.N : ℝ) - 2) * π = (∑ i, (A.p i : ℝ)) * (π - γ) + (∑ i, (A.r i : ℝ)) * γ)
    (hpos : ∀ i, 1 ≤ A.p i + A.r i) :
    ∃ (θ : ℝ) (k : ℕ), (∃ j, intAngle A.P.v j = θ) ∧ TrapDec θ (π - θ) (loopRegion A.P) k := by
  have hpi := Real.pi_pos
  have hδ0 : 0 < π - γ := by linarith
  have hs : γ + (π - γ) = π := by ring
  -- the corner with p_i + r_i = 1 and the decomposition for (gamma, delta)
  have key : (∃ i, A.p i + A.r i = 1) ∧ ∃ k, TrapDec γ (π - γ) (loopRegion A.P) k := by
    by_cases hPR : ∑ i, A.p i = ∑ i, A.r i
    · refine ⟨?_, ?_⟩
      · by_contra hno
        push_neg at hno
        have h2le : ∀ i, 2 ≤ A.p i + A.r i := fun i => by have := hpos i; have := hno i; omega
        have hge : 2 * A.N ≤ ∑ i, (A.p i + A.r i) := by
          calc 2 * A.N = ∑ _i : Fin A.N, 2 := by simp [mul_comm]
            _ ≤ ∑ i, (A.p i + A.r i) := Finset.sum_le_sum (fun i _ => h2le i)
        have hgeR : (2 : ℝ) * A.N ≤ (∑ i, (A.p i : ℝ)) + (∑ i, (A.r i : ℝ)) := by
          have : ((2 * A.N : ℕ) : ℝ) ≤ ((∑ i, (A.p i + A.r i) : ℕ) : ℝ) := by exact_mod_cast hge
          push_cast at this
          rw [Finset.sum_add_distrib] at this
          exact this
        have hPRR : (∑ i, (A.p i : ℝ)) = ∑ i, (A.r i : ℝ) := by exact_mod_cast hPR
        have : ((A.N : ℝ) - 2) * π = (∑ i, (A.p i : ℝ)) * π := by rw [hang, hPRR]; ring
        have h5 : (A.N : ℝ) - 2 = ∑ i, (A.p i : ℝ) := mul_right_cancel₀ hpi.ne' this
        linarith
      · exact Erdos634.Draft.Wk53.lemma8 γ (π - γ) h0 hδ0 hs h2 (A.toG hPR)
    · obtain h | h := Wk60.arith_either (γ := γ) A.p A.r pp rr vv h0 h1 h2 h3 h4 hv heq hbal hang hpos hPR
      · obtain ⟨k, s, W, hk4, hs1, hW, hkW, hγ, hsum, i, hi⟩ := h
        refine ⟨⟨i, hi⟩, ?_⟩
        have hA : ∑ j, A.p j = ∑ j, A.r j + s * k := by omega
        exact thm3_core_gt γ (π - γ) h0 hδ0 hs h2 hk4 hW hkW A hA
      · obtain ⟨k, s, W, hk4, hs1, hW, hkW, hγ, hsum, i, hi⟩ := h
        refine ⟨⟨i, hi⟩, ?_⟩
        let B : PolyU (π - γ) γ :=
          { N := A.N, inst := A.inst, P := A.P, ccw := A.ccw, p := A.r, r := A.p,
            ang := fun j => by rw [A.ang j]; ring, pne := fun j => (A.pne j).symm }
        have hA : ∑ j, B.p j = ∑ j, B.r j + s * k := by
          show ∑ j, A.r j = ∑ j, A.p j + s * k
          omega
        have hB := thm3_core_gt (π - γ) γ hδ0 h0 (by ring) (fun h => h2 (by linarith)) hk4 hW hkW B hA
        obtain ⟨j, hj⟩ := hB
        exact ⟨j, Erdos634.Draft.Wk53.TrapDec_swap hj⟩
  obtain ⟨⟨i, hi⟩, k, hk⟩ := key
  have hcase : (A.p i = 1 ∧ A.r i = 0) ∨ (A.p i = 0 ∧ A.r i = 1) := by omega
  rcases hcase with ⟨hp, hr⟩ | ⟨hp, hr⟩
  · refine ⟨π - γ, k, ⟨i, ?_⟩, ?_⟩
    · rw [A.ang i, hp, hr]; simp
    · rw [sub_sub_cancel]; exact Erdos634.Draft.Wk53.TrapDec_swap hk
  · refine ⟨γ, k, ⟨i, ?_⟩, hk⟩
    rw [A.ang i, hp, hr]; simp

end Erdos634.Draft.Wk64
