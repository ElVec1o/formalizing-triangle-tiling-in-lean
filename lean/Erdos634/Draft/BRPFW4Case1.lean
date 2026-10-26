import Mathlib
import Erdos634.Draft.BRPFW4T0
import Erdos634.Draft.BRPFW4Mixed5
import Erdos634.Draft.BRPFW4Bridge7a

/-!
Credit: Michael Beeson and Rosu (Lemma 34, Case 1), Laczkovich, Bonfioli, Zhang, Paliy, Herdt.
# BRPF W4 S6: Lemma 34, Case 1 (the run starts with `alpha` at its western end), frame form  (NOTE/UNAUDITED)
`l34_case1`: a run of `n < f` consecutive `c` tiles (any orientations) starting at `x` on the side, with `T_1 = Delta_{x,0}`, stopped at `V`, and stopped at `x` -- either `x = 0` is the western
vertex of the side and the printed end hypothesis holds there (`hend`), or `0 < x < L` and the tile before `x` has `gamma` at its right end `x` (`hB`) -- cannot exist.
-/

open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Erdos634.Draft.BRPFW4

open Erdos634.Geometry Erdos634.CertCoord Erdos634.Draft.SideRun Set Erdos634.Draft.SideRunG Erdos634.MarchInduction
  Erdos634.MarchSlots Erdos634.BaseBetaTargetCoord

variable {N : ℕ} {D : CongruentDissection N} {e f : ℕ} {α β γ L ax ay : ℝ}

set_option maxHeartbeats 3000000 in
theorem l34_case1 (S : SetupG D e f α β γ L ax ay) {x : ℝ} {n : ℕ} (hn1 : 1 ≤ n) (hnk : n < f)
    (hcr : ∀ i : ℕ, i < n → ∃ (t : Fin N) (kk mm : Fin 3), kk ≠ mm ∧
      (D.tile t).pts kk = lpG (e : ℝ) (f : ℝ) 1 x (i : ℝ) 0 ∧
      (D.tile t).pts mm = lpG (e : ℝ) (f : ℝ) 1 x ((i : ℝ) + 1) 0)
    (hmem : ∀ i : ℕ, i ≤ n → lpG (e : ℝ) (f : ℝ) 1 x (i : ℝ) 0 ∈ D.target.carrier)
    (hmemx : ∀ i : ℕ, i ≤ n → 0 ≤ x + (i : ℝ) * (f : ℝ) ^ 2 ∧ x + (i : ℝ) * (f : ℝ) ^ 2 ≤ L)
    (hT1 : UTG D (e : ℝ) (f : ℝ) 1 x 0 0)
    (hnoγ : ∀ (t : Fin N) (kk : Fin 3), (D.tile t).pts kk ∈ Set.range D.target.pts →
      (D.tile t).localAngle ((D.tile t).pts kk) ≠ γ)
    (hstop : lpG (e : ℝ) (f : ℝ) 1 x (n : ℝ) 0 ∈ Set.range D.target.pts ∨
      ∃ (t' : Fin N) (kk mm : Fin 3), kk ≠ mm ∧ (D.tile t').pts kk = lpG (e : ℝ) (f : ℝ) 1 x (n : ℝ) 0 ∧
        (D.tile t').pts mm 1 = 0 ∧ (D.tile t').pts mm ≠ lpG (e : ℝ) (f : ℝ) 1 x (n : ℝ) 0 ∧
        (D.tile t').localAngle (lpG (e : ℝ) (f : ℝ) 1 x (n : ℝ) 0) = γ)
    (hstart : (x = 0 ∧ ∀ (i₀ : Fin N) (E W : Plane), HasV D i₀ (mkPt 0 0) E W →
        dist W (mkPt 0 0) = (f : ℝ) ^ 2 - (e : ℝ) ^ 2 → E = mkPt ((f : ℝ) ^ 2) 0 →
        (D.tile i₀).localAngle (mkPt 0 0) = α →
        ∃ T' : Fin N, T' ≠ i₀ ∧ ∃ (X Y : Plane) (t : ℝ), 0 < t ∧ HasV D T' (mkPt 0 0) X Y ∧
          X = mkPt 0 0 + t • (W - mkPt 0 0) ∧
          (dist X (mkPt 0 0) = (e : ℝ) * f ∨ dist X (mkPt 0 0) = (f : ℝ) ^ 2)) ∨
      (0 < x ∧ ∃ (tB : Fin N) (kB mB : Fin 3) (x' : ℝ), kB ≠ mB ∧ x' < x ∧ (D.tile tB).pts kB = mkPt x 0 ∧
        (D.tile tB).pts mB = mkPt x' 0 ∧ (D.tile tB).localAngle (mkPt x 0) = γ)) : False := by
  have hu := S.e0
  have huv := S.hef'
  have hc : (0 : ℝ) < (f : ℝ) ^ 2 := S.c_pos
  have hh := hhG_pos hu huv
  have C : CtxBase D e f α β γ L ax ay 1 x := ⟨S, Or.inl rfl⟩
  obtain ⟨hQnv, -⟩ := run_qnv S n hmem hmemx
  have hVnv : (∃ (t' : Fin N) (kk mm : Fin 3), kk ≠ mm ∧ (D.tile t').pts kk = lpG (e : ℝ) (f : ℝ) 1 x (n : ℝ) 0 ∧
        (D.tile t').pts mm 1 = 0 ∧ (D.tile t').pts mm ≠ lpG (e : ℝ) (f : ℝ) 1 x (n : ℝ) 0 ∧
        (D.tile t').localAngle (lpG (e : ℝ) (f : ℝ) 1 x (n : ℝ) 0) = γ) →
      lpG (e : ℝ) (f : ℝ) 1 x (n : ℝ) 0 ∉ Set.range D.target.pts := by
    rintro ⟨t', kk, mm, hkm, hk, -, -, hang⟩ hr
    exact hnoγ t' kk (by rw [hk]; exact hr) (by rw [hk]; exact hang)
  have hx1 := hmemx 1 (by omega)
  have hxL : x < L := by push_cast at hx1; nlinarith [hx1.2]
  have hmem0 : lpG (e : ℝ) (f : ℝ) 1 x 0 0 ∈ D.target.carrier := by simpa using hmem 0 (by omega)
  rcases hstart with ⟨hx0, hend⟩ | ⟨hx0, hB⟩
  · subst hx0
    obtain ⟨ed, kk, mm, t, hne, hk, ht, hm, hd, hle, i0, hlt⟩ := T0_of_endhyp S hT1 hend
    have hch : ∀ j : ℕ, 1 ≤ j → lpG (e : ℝ) (f : ℝ) 1 0 0 (j : ℝ) ∈ D.target.carrier →
        openSegment ℝ (lpG (e : ℝ) (f : ℝ) 1 0 0 0) (lpG (e : ℝ) (f : ℝ) 1 0 0 (j : ℝ)) ⊆ interior D.target.carrier := by
      intro j hj hjm
      have hjR : (0 : ℝ) < j := by exact_mod_cast (by omega : 0 < j)
      refine S.interior_seg hmem0 hjm (Or.inr ?_) ?_ (Or.inl ?_)
      · rw [lpG_snd]; exact mul_pos hjR hh
      · right
        by_contra hneg
        push_neg at hneg
        have hge := (S.mem hjm).2.1
        have hgQ : gA ax ay (lpG (e : ℝ) (f : ℝ) 1 0 0 (j : ℝ)) = 0 := le_antisymm hneg hge
        have hYmem := (S.pts_mem ed i0).2.1
        have hFY := hlt
        rw [FXG_apply'] at hFY
        unfold lvG at hFY
        unfold gA at hgQ hYmem
        rw [lpG_fst, lpG_snd] at hgQ
        have hFY' : hhG (e : ℝ) (f : ℝ) * ((D.tile ed).pts i0) 0 + (uuG (e : ℝ) (f : ℝ) - (f : ℝ) ^ 2) * ((D.tile ed).pts i0) 1 < 0 := by
          simpa using hFY
        have hgQ' : ay * ((j : ℝ) * ((f : ℝ) ^ 2 - uuG (e : ℝ) (f : ℝ))) = ax * ((j : ℝ) * hhG (e : ℝ) (f : ℝ)) := by
          have : ay * (0 + 1 * (((0 : ℝ) + (j : ℝ)) * (f : ℝ) ^ 2 - (j : ℝ) * uuG (e : ℝ) (f : ℝ)))
              - ax * ((j : ℝ) * hhG (e : ℝ) (f : ℝ)) = 0 := hgQ
          linarith
        have hay := S.hay
        have key : (j : ℝ) * (hhG (e : ℝ) (f : ℝ) * (ay * ((D.tile ed).pts i0) 0 - ax * ((D.tile ed).pts i0) 1)) =
            ay * ((j : ℝ) * (hhG (e : ℝ) (f : ℝ) * ((D.tile ed).pts i0) 0 + (uuG (e : ℝ) (f : ℝ) - (f : ℝ) ^ 2) * ((D.tile ed).pts i0) 1)) := by
          have hz : ax * ((j : ℝ) * hhG (e : ℝ) (f : ℝ)) = ay * ((j : ℝ) * ((f : ℝ) ^ 2 - uuG (e : ℝ) (f : ℝ))) := hgQ'.symm
          linear_combination (-(((D.tile ed).pts i0) 1)) * hz
        have h1 : 0 ≤ (j : ℝ) * (hhG (e : ℝ) (f : ℝ) * (ay * ((D.tile ed).pts i0) 0 - ax * ((D.tile ed).pts i0) 1)) :=
          mul_nonneg hjR.le (mul_nonneg hh.le hYmem)
        have h2 : ay * ((j : ℝ) * (hhG (e : ℝ) (f : ℝ) * ((D.tile ed).pts i0) 0 + (uuG (e : ℝ) (f : ℝ) - (f : ℝ) ^ 2) * ((D.tile ed).pts i0) 1)) < 0 :=
          mul_neg_of_pos_of_neg hay (mul_neg_of_pos_of_neg hjR hFY')
        linarith
      · rw [lpG_zero, gB_mk]
        have h1L := (hmemx 1 (by omega)).2
        push_cast at h1L
        nlinarith [S.hay]
    exact lemma33_interiorG2 C hn1 hnk hT1 hcr hQnv hch ⟨ed, kk, mm, t, hne, hk, ht, hm, hd, hle⟩ hVnv hnoγ hstop
  · obtain ⟨ed, kk, mm, t, hne, hk, ht, hm, hd, hle⟩ := T0_of_prev_gamma S hx0 hxL hT1 hB
    have hch : ∀ j : ℕ, 1 ≤ j → lpG (e : ℝ) (f : ℝ) 1 x 0 (j : ℝ) ∈ D.target.carrier →
        openSegment ℝ (lpG (e : ℝ) (f : ℝ) 1 x 0 0) (lpG (e : ℝ) (f : ℝ) 1 x 0 (j : ℝ)) ⊆ interior D.target.carrier := by
      intro j hj hjm
      have hjR : (0 : ℝ) < j := by exact_mod_cast (by omega : 0 < j)
      refine S.interior_seg hmem0 hjm (Or.inr ?_) (Or.inl ?_) (Or.inl ?_)
      · rw [lpG_snd]; exact mul_pos hjR hh
      · rw [lpG_zero, gA_mk]; nlinarith [S.hay]
      · rw [lpG_zero, gB_mk]; nlinarith [S.hay]
    exact lemma33_interiorG2 C hn1 hnk hT1 hcr hQnv hch ⟨ed, kk, mm, t, hne, hk, ht, hm, hd, hle⟩ hVnv hnoγ hstop

end Erdos634.Draft.BRPFW4
