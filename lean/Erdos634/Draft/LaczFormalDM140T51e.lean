-- Draft/LaczFormalDM140T51e.lean -- Laczkovich (Discrete Math. 140 (1995)) Thm 5.1: the two survivors (4,6,14)/24, (4,2,18)/24.
--   The printed proof cites the RECTANGLE argument of Combinatorica 10 (1990) pp. 299-300 ("the same argument applies").  Reading that
--   argument (internal working notes): it is a CONJUGATE-TILING COUNT (k = 5): the conjugate tile has angles
--   (4,18,2)/24, every interior/side vertex has BOTH sums in {pi, 2 pi}, which leaves the vertex vectors (0,1,3),(1,1,1),(2,2,2),(3,2,0),(5,0,2),
--   (6,0,0),(7,1,1),(12,0,0), all with 2p - 3q + r >= 0 (print: "<", but (0,1,3),(1,1,1),(2,2,2),(3,2,0) have equality).  Since sum over all
--   vertices of (2p-3q+r) = 0, the corner total must have 2p-3q+r <= 0; with both corner sums = pi this forces corner total (1,1,1), i.e.
--   the target is a permutation of the model (case (i)).  For a rectangle the 4 corners force (12,0,0) and the strictness is not needed.
--   Here: the whole argument is formalized (`E_kill_conj`, `survivor_A`, `survivor_B`, `thm51_survivors_dead_of_conj`), CONDITIONAL on the
--   conjugate vertex data `TriConjData` for a triangle target with similar pieces, which is NOT in Lean (ingredients C1-C5 of THM51_PLAN).
--   STATUS (header refreshed 2026-10-24, comment-only): the remark above that `TriConjData` is 'NOT in Lean' is OUTDATED.  The conjugate data (ingredients C1-C5) were
--   built in LaczFormalDM140T51f1..f9 and h1..h6, and the survivors are discharged without that hypothesis; the final unconditional printed-form statement is `T51p.thm51_similar_printed` (Draft/LaczFormalDM140T51p0.lean; also `T51n.thm51_similar_exact`).  This file is an intermediate conditional step.
-- NOTE, UNAUDITED.  Credit: Laczkovich (Discrete Math. 140 (1995) Thm 5.1; Combinatorica 10 (1990) Thm 23), Beeson-Zhang.
import Erdos634.Draft.LaczFormalDM140T51b
import Erdos634.Draft.LaczFormalBZPhi1

open scoped BigOperators Classical
open Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal.RG Erdos634.TilePlacement

namespace Erdos634.Draft.LaczFormal.T51e

variable {N : ℕ}

/-- **Conjugate vertex data** (the content of "the conjugate tiling belonging to `k`" for a triangle target `T` and similar pieces), in the
form used by Laczkovich's count: for conjugate model numerators `a'` (slot order of `σ`), every tile vertex that is not a corner of `T` has
conjugate angle sum `n` or `2n` (units of `pi/n`), and the three corners of `T` have conjugate angle sums `u''_j` with `∑ u'' = n`.
(Audit CH4 N3, 2026-10-26: STALE 'not proved' wording; it IS derived, `T51f8.triConjData_of_geometry` and f9, h3, i2.) -/
def TriConjData (D : SimRD N) (T : Tri) (σ : Equiv.Perm (Fin 3)) (n : ℕ) (a' : Fin 3 → ℕ) : Prop :=
  ∀ idx : Fin N → Equiv.Perm (Fin 3), (∀ i v, D.model.angleAt (idx i v) = (D.tile i).angleAt v) →
    (∀ X, (∃ j k, (D.tile j).pts k = X) → (∀ j, X ≠ T.pts j) →
      (∑ i, a' i * scnt D idx X (σ i) = n ∨ ∑ i, a' i * scnt D idx X (σ i) = 2 * n)) ∧
    ∃ u'' : Fin 3 → ℕ, ∑ j, u'' j = n ∧ ∀ j, ∑ i, a' i * scnt D idx (T.pts j) (σ i) = u'' j

/-- **Condition (E) with conjugate vertex data, similar pieces, triangle target.**  If `Y` satisfies cert1 (every vertex vector admissible for the
model AND for the conjugate model has `Y·c ≥ 0`) and cert2 (`∑ Y ≤ 0`), then there are corner vectors `f_j` (model sums `u_j`, conjugate sums `u'_j`
with `∑ u' = n`) whose total has `Y·(f_0+f_1+f_2) ≤ 0`. -/
theorem E_kill_conj (D : SimRD N) (T : Tri) (hreg : D.region = T.carrier) (n : ℕ) (hn : 0 < n) (a a' u : Fin 3 → ℕ) (Y : Fin 3 → ℤ)
    (σ σt : Equiv.Perm (Fin 3))
    (hm : ∀ i, D.model.angleAt (σ i) = a i * Real.pi / n)
    (ht : ∀ j, T.angleAt (σt j) = u j * Real.pi / n)
    (hconj : TriConjData D T σ n a')
    (cert1 : ∀ c : Fin 3 → ℕ, (∑ i, a i * c i = n ∨ ∑ i, a i * c i = 2 * n) →
      (∑ i, a' i * c i = n ∨ ∑ i, a' i * c i = 2 * n) → 0 ≤ ∑ i, Y i * (c i : ℤ))
    (cert2 : ∑ i, Y i ≤ 0) :
    ∃ (f : Fin 3 → Fin 3 → ℕ) (u' : Fin 3 → ℕ), (∀ j, ∑ i, a i * f j i = u j) ∧ (∀ j, ∑ i, a' i * f j i = u' j) ∧
      ∑ j, u' j = n ∧ ∑ j, ∑ i, Y i * (f j i : ℤ) ≤ 0 := by
  have hpi := Real.pi_pos
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨P, hPc, τ, hτ, hτv⟩ := exists_convpoly_of_tri' T
  have hreg' : D.region = P.carrier := hreg.trans hPc.symm
  haveI : HasFansC D.toRegionDissection := hasFansC_poly _ P hreg'
  obtain ⟨idx, hidxA⟩ := D.exists_idx
  set V := vtxSet D.toRegionDissection with hV
  set cor : Fin 3 → Plane := fun k => P.v (k + 1) with hcor
  have hcorV : ∀ k, cor k ∈ V := fun k =>
    mem_vtxSet.mpr (poly_vertex_is_tile_vertex D.toRegionDissection P hreg' (k + 1))
  have hinj0 : Function.Injective cor := convpoly3_inj P
  have hcorA : ∀ k, sAsum D idx (cor k) = T.angleAt (τ (k + 1)) := fun k => by
    rw [hcor]; simp only
    rw [scorner_A D P hreg' idx hidxA k (poly_vertex_is_tile_vertex D.toRegionDissection P hreg' (k + 1)), hτ]
  set ρ : Equiv.Perm (Fin 3) := (Equiv.addRight (1 : Fin 3)).trans τ with hρ
  have hρA : ∀ i, sAsum D idx (cor i) = T.angleAt (ρ i) := fun i => by
    rw [hcorA i]; rfl
  have hcorT : ∀ i, cor i = T.pts (ρ i) := fun i => by
    simp only [hcor]; rw [hτv]; rfl
  set cor' : Fin 3 → Plane := fun j => cor (ρ.symm (σt j)) with hcor'
  have hinj : Function.Injective cor' := hinj0.comp (ρ.symm.injective.comp σt.injective)
  have hcorT' : ∀ j, cor' j = T.pts (σt j) := fun j => by
    simp only [hcor']; rw [hcorT, Equiv.apply_symm_apply]
  have hcA' : ∀ j, sAsum D idx (cor' j) = u j * Real.pi / n := fun j => by
    simp only [hcor']
    rw [hρA, Equiv.apply_symm_apply, ht j]
  set c : Plane → Fin 3 → ℕ := fun X i => scnt D idx X (σ i) with hc
  have hconv : ∀ X, sAsum D idx X = ((∑ i, a i * c X i : ℕ) : ℝ) * Real.pi / n := by
    intro X
    unfold sAsum
    rw [← Equiv.sum_comp σ (fun l => (scnt D idx X l : ℝ) * D.model.angleAt l)]
    push_cast
    rw [Finset.sum_mul, Finset.sum_div]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [hm i]; simp only [hc]; ring
  have hcast : ∀ (X K : ℕ), (X : ℝ) * Real.pi / n = K * Real.pi → X = K * n := by
    intro X K h
    have : (X : ℝ) = K * n := by
      field_simp at h
      nlinarith
    exact_mod_cast this
  obtain ⟨hconjV, u'', hu''s, hu''⟩ := hconj idx hidxA
  have hcornerU : ∀ j, ∑ i, a i * c (cor' j) i = u j := fun j => by
    have h := hcA' j
    rw [hconv] at h
    have hX : ((∑ i, a i * c (cor' j) i : ℕ) : ℝ) = (u j : ℝ) := by
      field_simp at h
      exact h
    exact_mod_cast hX
  by_cases hle : ∑ j, ∑ i, Y i * (c (cor' j) i : ℤ) ≤ 0
  · refine ⟨fun j => c (cor' j), fun j => u'' (σt j), hcornerU, fun j => ?_, ?_, hle⟩
    · have := hu'' (σt j)
      rw [← hcorT' j] at this
      exact this
    · rw [Equiv.sum_comp σt u'']; exact hu''s
  · exfalso
    push_neg at hle
    refine LaczFormal.lp_core V c Y N cor' hinj (fun j => hcorV _) (fun i => ssum_cnt_vtx D idx (σ i)) ?_ cert2 hle
    intro X hX hnc
    have hvert : ∃ j k, (D.tile j).pts k = X := mem_vtxSet.mp hX
    refine cert1 (c X) ?_ ?_
    · have key : sAsum D idx X = Real.pi ∨ sAsum D idx X = 2 * Real.pi := by
        rcases svertex_A D P hreg' idx hidxA hvert with ⟨-, h | h⟩ | ⟨-, h | ⟨k, hk, -⟩⟩
        · exact Or.inr h
        · exact Or.inl h
        · exact Or.inl h
        · exfalso
          exact absurd (by simp [hcor', hk, hcor]) (hnc (σt.symm (ρ k)))
      rw [hconv X] at key
      rcases key with h | h
      · left
        have := hcast (∑ i, a i * c X i) 1 (by rw [h]; simp); simpa using this
      · right
        have := hcast (∑ i, a i * c X i) 2 (by rw [h]; push_cast; ring); simpa [mul_comm] using this
    · refine hconjV X hvert (fun j hj => ?_)
      have : ∃ j', X = cor' j' := ⟨σt.symm j, by rw [hcorT']; simpa using hj⟩
      obtain ⟨j', hj'⟩ := this
      exact hnc j' hj'

/-! ### The arithmetic of the two survivors -/

/-- Admissible vertex vectors for `(4,6,14)/24` with conjugate `(4,18,2)/24`: `2p - 3q + r >= 0` (the print's inequality, with `<=` not `<`). -/
theorem cert1_A : ∀ c : Fin 3 → ℕ,
    (∑ i, (![4, 6, 14] : Fin 3 → ℕ) i * c i = 24 ∨ ∑ i, (![4, 6, 14] : Fin 3 → ℕ) i * c i = 2 * 24) →
    (∑ i, (![4, 18, 2] : Fin 3 → ℕ) i * c i = 24 ∨ ∑ i, (![4, 18, 2] : Fin 3 → ℕ) i * c i = 2 * 24) →
    0 ≤ ∑ i, (![2, -3, 1] : Fin 3 → ℤ) i * (c i : ℤ) := by
  intro c h1 h2
  simp only [Fin.sum_univ_three] at h1 h2 ⊢
  simp at h1 h2 ⊢
  omega

/-- Same for `(4,2,18)/24` with conjugate `(4,14,6)/24`: `2p + q - 3r >= 0`. -/
theorem cert1_B : ∀ c : Fin 3 → ℕ,
    (∑ i, (![4, 2, 18] : Fin 3 → ℕ) i * c i = 24 ∨ ∑ i, (![4, 2, 18] : Fin 3 → ℕ) i * c i = 2 * 24) →
    (∑ i, (![4, 14, 6] : Fin 3 → ℕ) i * c i = 24 ∨ ∑ i, (![4, 14, 6] : Fin 3 → ℕ) i * c i = 2 * 24) →
    0 ≤ ∑ i, (![2, 1, -3] : Fin 3 → ℤ) i * (c i : ℤ) := by
  intro c h1 h2
  simp only [Fin.sum_univ_three] at h1 h2 ⊢
  simp at h1 h2 ⊢
  omega

/-- Corner step for `(4,6,14)/24`: corner vectors with model sums `u`, conjugate sums `u'` (total 24), total `2p-3q+r <= 0`, all `u_j > 0`,
force `u` to be a permutation of `(4,6,14)`. -/
theorem corner_A (f : Fin 3 → Fin 3 → ℕ) (u u' : Fin 3 → ℕ) (hup : ∀ j, 0 < u j) (hus : ∑ j, u j = 24)
    (h1 : ∀ j, ∑ i, (![4, 6, 14] : Fin 3 → ℕ) i * f j i = u j) (h2 : ∀ j, ∑ i, (![4, 18, 2] : Fin 3 → ℕ) i * f j i = u' j)
    (hs' : ∑ j, u' j = 24) (hY : ∑ j, ∑ i, (![2, -3, 1] : Fin 3 → ℤ) i * (f j i : ℤ) ≤ 0) :
    (u 0 = 4 ∧ u 1 = 6 ∧ u 2 = 14) ∨ (u 0 = 4 ∧ u 1 = 14 ∧ u 2 = 6) ∨ (u 0 = 6 ∧ u 1 = 4 ∧ u 2 = 14) ∨
    (u 0 = 6 ∧ u 1 = 14 ∧ u 2 = 4) ∨ (u 0 = 14 ∧ u 1 = 4 ∧ u 2 = 6) ∨ (u 0 = 14 ∧ u 1 = 6 ∧ u 2 = 4) := by
  have a0 := h1 0; have a1 := h1 1; have a2 := h1 2
  have b0 := h2 0; have b1 := h2 1; have b2 := h2 2
  have p0 := hup 0; have p1 := hup 1; have p2 := hup 2
  simp only [Fin.sum_univ_three] at a0 a1 a2 b0 b1 b2 hus hs' hY
  simp at a0 a1 a2 b0 b1 b2 hY
  have hQ : f 0 1 + f 1 1 + f 2 1 = f 0 2 + f 1 2 + f 2 2 := by omega
  have hc0 : f 0 0 + f 1 0 + f 2 0 ≤ 6 := by omega
  have hc1 : f 0 1 + f 1 1 + f 2 1 ≤ 2 := by omega
  have hc2 : f 0 2 + f 1 2 + f 2 2 ≤ 2 := by omega
  rcases Nat.lt_or_ge (f 0 1 + f 1 1 + f 2 1) 1 with hq | hq
  · omega
  · have hq1 : f 0 1 + f 1 1 + f 2 1 = 1 := by omega
    have hr1 : f 0 2 + f 1 2 + f 2 2 = 1 := by omega
    have hp1 : f 0 0 + f 1 0 + f 2 0 = 1 := by omega
    have b : ∀ j i, f j i ≤ 1 := fun j i => by
      fin_cases j <;> fin_cases i <;> simp <;> omega
    have x00 := b 0 0; have x01 := b 0 1; have x02 := b 0 2
    have x10 := b 1 0; have x11 := b 1 1; have x12 := b 1 2
    have x20 := b 2 0; have x21 := b 2 1; have x22 := b 2 2
    generalize f 0 0 = y00 at *
    generalize f 0 1 = y01 at *
    generalize f 0 2 = y02 at *
    generalize f 1 0 = y10 at *
    generalize f 1 1 = y11 at *
    generalize f 1 2 = y12 at *
    generalize f 2 0 = y20 at *
    generalize f 2 1 = y21 at *
    generalize f 2 2 = y22 at *
    interval_cases y00 <;> interval_cases y01 <;> interval_cases y02 <;> interval_cases y10 <;> interval_cases y11 <;>
      interval_cases y12 <;> interval_cases y20 <;> interval_cases y21 <;> interval_cases y22 <;> omega

/-- Corner step for `(4,2,18)/24`. -/
theorem corner_B (f : Fin 3 → Fin 3 → ℕ) (u u' : Fin 3 → ℕ) (hup : ∀ j, 0 < u j) (hus : ∑ j, u j = 24)
    (h1 : ∀ j, ∑ i, (![4, 2, 18] : Fin 3 → ℕ) i * f j i = u j) (h2 : ∀ j, ∑ i, (![4, 14, 6] : Fin 3 → ℕ) i * f j i = u' j)
    (hs' : ∑ j, u' j = 24) (hY : ∑ j, ∑ i, (![2, 1, -3] : Fin 3 → ℤ) i * (f j i : ℤ) ≤ 0) :
    (u 0 = 4 ∧ u 1 = 2 ∧ u 2 = 18) ∨ (u 0 = 4 ∧ u 1 = 18 ∧ u 2 = 2) ∨ (u 0 = 2 ∧ u 1 = 4 ∧ u 2 = 18) ∨
    (u 0 = 2 ∧ u 1 = 18 ∧ u 2 = 4) ∨ (u 0 = 18 ∧ u 1 = 4 ∧ u 2 = 2) ∨ (u 0 = 18 ∧ u 1 = 2 ∧ u 2 = 4) := by
  have a0 := h1 0; have a1 := h1 1; have a2 := h1 2
  have b0 := h2 0; have b1 := h2 1; have b2 := h2 2
  have p0 := hup 0; have p1 := hup 1; have p2 := hup 2
  simp only [Fin.sum_univ_three] at a0 a1 a2 b0 b1 b2 hus hs' hY
  simp at a0 a1 a2 b0 b1 b2 hY
  have hQ : f 0 1 + f 1 1 + f 2 1 = f 0 2 + f 1 2 + f 2 2 := by omega
  have hc0 : f 0 0 + f 1 0 + f 2 0 ≤ 6 := by omega
  have hc1 : f 0 1 + f 1 1 + f 2 1 ≤ 2 := by omega
  have hc2 : f 0 2 + f 1 2 + f 2 2 ≤ 2 := by omega
  rcases Nat.lt_or_ge (f 0 1 + f 1 1 + f 2 1) 1 with hq | hq
  · omega
  · have hq1 : f 0 1 + f 1 1 + f 2 1 = 1 := by omega
    have hr1 : f 0 2 + f 1 2 + f 2 2 = 1 := by omega
    have hp1 : f 0 0 + f 1 0 + f 2 0 = 1 := by omega
    have b : ∀ j i, f j i ≤ 1 := fun j i => by
      fin_cases j <;> fin_cases i <;> simp <;> omega
    have x00 := b 0 0; have x01 := b 0 1; have x02 := b 0 2
    have x10 := b 1 0; have x11 := b 1 1; have x12 := b 1 2
    have x20 := b 2 0; have x21 := b 2 1; have x22 := b 2 2
    generalize f 0 0 = y00 at *
    generalize f 0 1 = y01 at *
    generalize f 0 2 = y02 at *
    generalize f 1 0 = y10 at *
    generalize f 1 1 = y11 at *
    generalize f 1 2 = y12 at *
    generalize f 2 0 = y20 at *
    generalize f 2 1 = y21 at *
    generalize f 2 2 = y22 at *
    interval_cases y00 <;> interval_cases y01 <;> interval_cases y02 <;> interval_cases y10 <;> interval_cases y11 <;>
      interval_cases y12 <;> interval_cases y20 <;> interval_cases y21 <;> interval_cases y22 <;> omega

/-- **Survivor (4,6,14)/24, conditional on the conjugate vertex data:** the target is a permutation of the model (case (i)). -/
theorem survivor_A (D : SimRD N) (T : Tri) (hreg : D.region = T.carrier) (σ σt : Equiv.Perm (Fin 3)) (u : Fin 3 → ℕ)
    (hm : ∀ i, D.model.angleAt (σ i) = (![4, 6, 14] : Fin 3 → ℕ) i * Real.pi / 24)
    (ht : ∀ j, T.angleAt (σt j) = u j * Real.pi / 24) (hu : ∑ j, u j = 24)
    (hconj : TriConjData D T σ 24 ![4, 18, 2]) :
    (u 0 = 4 ∧ u 1 = 6 ∧ u 2 = 14) ∨ (u 0 = 4 ∧ u 1 = 14 ∧ u 2 = 6) ∨ (u 0 = 6 ∧ u 1 = 4 ∧ u 2 = 14) ∨
    (u 0 = 6 ∧ u 1 = 14 ∧ u 2 = 4) ∨ (u 0 = 14 ∧ u 1 = 4 ∧ u 2 = 6) ∨ (u 0 = 14 ∧ u 1 = 6 ∧ u 2 = 4) := by
  obtain ⟨f, u', h1, h2, hs', hY⟩ := E_kill_conj D T hreg 24 (by norm_num) _ _ u ![2, -3, 1] σ σt hm ht hconj cert1_A
    (by simp [Fin.sum_univ_three])
  have hup : ∀ j, 0 < u j := fun j => by
    have := Erdos634.Geometry.Tri.angleAt_pos'' T (σt j)
    rw [ht j] at this
    have h0 : (0 : ℝ) < (u j : ℝ) := by
      by_contra hh
      have h00 : (u j : ℝ) ≤ 0 := not_lt.mp hh
      have := mul_nonpos_of_nonpos_of_nonneg h00 Real.pi_pos.le
      linarith
    exact_mod_cast h0
  exact corner_A f u u' hup hu h1 h2 hs' hY

/-- **Survivor (4,2,18)/24, conditional on the conjugate vertex data** (including targets with an angle `>= 18 pi/24`): case (i) only. -/
theorem survivor_B (D : SimRD N) (T : Tri) (hreg : D.region = T.carrier) (σ σt : Equiv.Perm (Fin 3)) (u : Fin 3 → ℕ)
    (hm : ∀ i, D.model.angleAt (σ i) = (![4, 2, 18] : Fin 3 → ℕ) i * Real.pi / 24)
    (ht : ∀ j, T.angleAt (σt j) = u j * Real.pi / 24) (hu : ∑ j, u j = 24)
    (hconj : TriConjData D T σ 24 ![4, 14, 6]) :
    (u 0 = 4 ∧ u 1 = 2 ∧ u 2 = 18) ∨ (u 0 = 4 ∧ u 1 = 18 ∧ u 2 = 2) ∨ (u 0 = 2 ∧ u 1 = 4 ∧ u 2 = 18) ∨
    (u 0 = 2 ∧ u 1 = 18 ∧ u 2 = 4) ∨ (u 0 = 18 ∧ u 1 = 4 ∧ u 2 = 2) ∨ (u 0 = 18 ∧ u 1 = 2 ∧ u 2 = 4) := by
  obtain ⟨f, u', h1, h2, hs', hY⟩ := E_kill_conj D T hreg 24 (by norm_num) _ _ u ![2, 1, -3] σ σt hm ht hconj cert1_B
    (by simp [Fin.sum_univ_three])
  have hup : ∀ j, 0 < u j := fun j => by
    have := Erdos634.Geometry.Tri.angleAt_pos'' T (σt j)
    rw [ht j] at this
    have h0 : (0 : ℝ) < (u j : ℝ) := by
      by_contra hh
      have h00 : (u j : ℝ) ≤ 0 := not_lt.mp hh
      have := mul_nonpos_of_nonpos_of_nonneg h00 Real.pi_pos.le
      linarith
    exact_mod_cast h0
  exact corner_B f u u' hup hu h1 h2 hs' hY

/-- **`thm51_survivors_dead` (conditional form).**  The exact residual of `T51b.Residual51b`, with the (permutation-of-model) case (i) removed
(for (i) the tile itself tiles `T`, so it is not a survivor), is impossible given the conjugate vertex data:
no similar dissection of a triangle with model `(4,6,14)/24` or `(4,2,18)/24` has a target that is not a permutation of the model. -/
theorem thm51_survivors_dead_of_conj (D : SimRD N) (T : Tri) (hreg : D.region = T.carrier) (σ σt : Equiv.Perm (Fin 3)) (u : Fin 3 → ℕ)
    (ht : ∀ j, T.angleAt (σt j) = u j * Real.pi / 24) (hu : ∑ j, u j = 24)
    (hnot : ∀ m : Fin 3 → ℕ, (m = ![4, 6, 14] ∨ m = ![4, 2, 18]) → ¬ (∃ ρ : Equiv.Perm (Fin 3), ∀ j, u j = m (ρ j))) :
    ((∀ i, D.model.angleAt (σ i) = (![4, 6, 14] : Fin 3 → ℕ) i * Real.pi / 24) → TriConjData D T σ 24 ![4, 18, 2] → False) ∧
    ((∀ i, D.model.angleAt (σ i) = (![4, 2, 18] : Fin 3 → ℕ) i * Real.pi / 24) → TriConjData D T σ 24 ![4, 14, 6] → False) := by
  constructor
  · intro hm hc
    have h := survivor_A D T hreg σ σt u hm ht hu hc
    apply hnot ![4, 6, 14] (Or.inl rfl)
    rcases h with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
    · exact ⟨1, fun j => by fin_cases j <;> simp [h0, h1, h2]⟩
    · exact ⟨Equiv.swap 1 2, fun j => by fin_cases j <;> simp [h0, h1, h2, Equiv.swap_apply_def]⟩
    · exact ⟨Equiv.swap 0 1, fun j => by fin_cases j <;> simp [h0, h1, h2, Equiv.swap_apply_def]⟩
    · exact ⟨Equiv.swap 0 1 * Equiv.swap 1 2, fun j => by fin_cases j <;> simp [h0, h1, h2, Equiv.swap_apply_def]⟩
    · exact ⟨Equiv.swap 1 2 * Equiv.swap 0 1, fun j => by fin_cases j <;> simp [h0, h1, h2, Equiv.swap_apply_def]⟩
    · exact ⟨Equiv.swap 0 2, fun j => by fin_cases j <;> simp [h0, h1, h2, Equiv.swap_apply_def]⟩
  · intro hm hc
    have h := survivor_B D T hreg σ σt u hm ht hu hc
    apply hnot ![4, 2, 18] (Or.inr rfl)
    rcases h with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
    · exact ⟨1, fun j => by fin_cases j <;> simp [h0, h1, h2]⟩
    · exact ⟨Equiv.swap 1 2, fun j => by fin_cases j <;> simp [h0, h1, h2, Equiv.swap_apply_def]⟩
    · exact ⟨Equiv.swap 0 1, fun j => by fin_cases j <;> simp [h0, h1, h2, Equiv.swap_apply_def]⟩
    · exact ⟨Equiv.swap 0 1 * Equiv.swap 1 2, fun j => by fin_cases j <;> simp [h0, h1, h2, Equiv.swap_apply_def]⟩
    · exact ⟨Equiv.swap 1 2 * Equiv.swap 0 1, fun j => by fin_cases j <;> simp [h0, h1, h2, Equiv.swap_apply_def]⟩
    · exact ⟨Equiv.swap 0 2, fun j => by fin_cases j <;> simp [h0, h1, h2, Equiv.swap_apply_def]⟩

end Erdos634.Draft.LaczFormal.T51e

#print axioms Erdos634.Draft.LaczFormal.T51e.thm51_survivors_dead_of_conj
