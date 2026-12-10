import Erdos634.Draft.Wk62N

/-!
# Wk62O: DCG 19 Theorem 3, Case I: the successor polygon `A'` as a labelled polygon, and the induction on `Phi / k` (atom T3-4, Case I)

NOTE / UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  Credit: M. Laczkovich, DCG 19 (1998) 411-425, proof of Theorem 3, Case I.
* `caseI_step`: for `k gamma = pi`, `k >= 3`, `gamma + delta = pi` and every labelled polygon `A : PolyU gamma delta` there is `A' : PolyU gamma delta` (`A` minus a small fan polygon `C` on its side `[v_{n-1}, v_0]`)
  with `sum p' = sum p + (k + 1)`, `sum r' = sum r + (2 k + 1)` and `TrapDec (Reg A') j -> TrapDec (Reg A) (j + k)`.
* `caseI_induction`: if `sum p = sum r + s k` (`gamma != pi/2`, `0 < gamma, delta`) then `A` has a `TrapDec` (induction on `s`; the base `s = 0` is `Wk53.lemma8`).
Only the Case I successor; Case II (the spiral fan `D`, `k gamma = 2 pi`) and the choice of `k`, `s` from the tiling (T3-1, T3-0) are other atoms.
-/

namespace Erdos634.Draft.Wk62

open scoped Classical Fin.NatCast
open Erdos634.Geometry Erdos634.Draft.LaczFormal4 Erdos634.Draft.LaczFormal4E Erdos634.Draft.Wk48 Erdos634.Draft.Wk53
open Erdos634.Draft.Wk25Shoe (shoe)
open Erdos634.Draft.Wk38 (TrapDec)
open Erdos634.Draft.Wk61 (FanDat extVL)

theorem caseI_step (γ δ : ℝ) (hγ0 : 0 < γ) (hs : γ + δ = Real.pi) {k : ℕ} (hk : 3 ≤ k) (hkγ : (k : ℝ) * γ = Real.pi)
    (A : PolyU γ δ) :
    ∃ A' : PolyU γ δ, ∑ j, A'.p j = ∑ j, A.p j + (k + 1) ∧ ∑ j, A'.r j = ∑ j, A.r j + (2 * k + 1) ∧
      ∀ j : ℕ, TrapDec γ δ (loopRegion A'.P) j → TrapDec γ δ (loopRegion A.P) (j + k) := by
  have h : FanDat k γ 1 1 := ⟨hk, hkγ, one_pos, one_pos⟩
  have hn3 : 3 ≤ A.N := A.P.three_le
  obtain ⟨s, hs0, u, hu, O, d, hd, hv0, hvn, hb, hrb, P', hP', hccw', hshoe, htr⟩ := trapDec_fan_surgery A.P A.ccw h δ
  have h' := scaleFD h hs0
  have hg : ∀ j : Fin (A.N + k + 2), P'.v j = extVL A.P (chainW h' hu O) j.val := fun j => congrFun hP' j
  have hang : ∀ j : Fin (A.N + k + 2), intAngle P'.v j = (pext A.N A.p j.val : ℝ) * δ + (rext A.N k A.r j.val : ℝ) * γ := by
    rintro ⟨i, hi⟩
    show intAngle P'.v ⟨i, hi⟩ = (pext A.N A.p i : ℝ) * δ + (rext A.N k A.r i : ℝ) * γ
    rcases (by omega : i < A.N ∨ i = A.N ∨ (A.N + 1 ≤ i ∧ i ≤ A.N + k) ∨ i = A.N + k + 1) with h1 | h2 | ⟨h3, h4⟩ | h5
    · rw [ang_old A.P hn3 h' hu O hd hv0 hvn hb hrb P'.v hg h1, A.ang ⟨i, h1⟩]
      unfold pext rext
      rw [if_pos h1, if_pos h1, lnat_lt A.p h1, lnat_lt A.r h1]
    · subst h2
      rw [ang_Qn A.P hn3 h' hu O hv0 hvn hrb P'.v hg]
      unfold pext rext
      rw [if_neg (by omega), if_pos rfl, if_neg (by omega), if_pos rfl]
      push_cast; ring
    · obtain ⟨j, rfl⟩ : ∃ j, i = A.N + j := ⟨i - A.N, by omega⟩
      rw [ang_mid A.P hn3 h' hu O P'.v hg (j := j) (by omega) (by omega)]
      unfold pext rext
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
      push_cast; linarith
    · subst h5
      rw [ang_P2 A.P hn3 h' hu O hv0 hb P'.v hg]
      unfold pext rext
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      push_cast; linarith
  let A' : PolyU γ δ :=
    { N := A.N + k + 2
      inst := inferInstance
      P := P'
      ccw := hccw'
      p := fun j => pext A.N A.p j.val
      r := fun j => rext A.N k A.r j.val
      ang := hang
      pne := fun j => pext_ne_rext A.N k A.p A.r A.pne j.isLt }
  refine ⟨A', sum_pext A.N k A.p, sum_rext A.N k A.r, ?_⟩
  intro j hj
  exact htr j hj

theorem caseI_induction (γ δ : ℝ) (hγ0 : 0 < γ) (hδ0 : 0 < δ) (hs : γ + δ = Real.pi) (hne : γ ≠ Real.pi / 2)
    {k : ℕ} (hk : 3 ≤ k) (hkγ : (k : ℝ) * γ = Real.pi) :
    ∀ s : ℕ, ∀ A : PolyU γ δ, ∑ j, A.p j = ∑ j, A.r j + s * k → ∃ j, TrapDec γ δ (loopRegion A.P) j := by
  intro s
  induction s with
  | zero =>
    intro A hA
    simp only [zero_mul, add_zero] at hA
    exact lemma8 γ δ hγ0 hδ0 hs hne (A.toG hA)
  | succ s ih =>
    intro A hA
    obtain ⟨A', hp, hr, htr⟩ := caseI_step γ δ hγ0 hs hk hkγ A
    have : ∑ j, A'.p j = ∑ j, A'.r j + s * k := by
      rw [hp, hr]
      have : (s + 1) * k = s * k + k := by ring
      rw [this] at hA
      omega
    obtain ⟨j, hj⟩ := ih A' this
    exact ⟨j + k, htr j hj⟩

end Erdos634.Draft.Wk62
