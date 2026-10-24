import Mathlib
import Erdos634.Draft.BeesonOther633H
import Erdos634.Draft.LaczFormalT6
import Erdos634.Draft.LaczFormalDM140T51i15
import Erdos634.Draft.ZhangRat9Printed
import Erdos634.Draft.BeesonMap34b
import Erdos634.Draft.LaczFormal4e
import Erdos634.Draft.LaczFormalL2a
import Erdos634.Draft.BeesonMap25b
import Erdos634.Draft.LaczFormalL8Wit

/-!
# Erdos 633 (Beeson-Laczkovich-Zhang, arXiv 2604.03609 v3): discharging the cited hypotheses of `thm1_forward`

NOTE, UNAUDITED.  Credit: Beeson, Laczkovich, Zhang (2604.03609, Beeson-Zhang), Laczkovich (DM 140 (1995) Thm 5.3), Snover-Waiveris-Williams (1991, the printed Thm 6),
Herdt, Rosu, Paliy.  Formalization debt, not progress on the /goal outcomes.

Identification of the cited results (read from the paper): Thm 5 = Laczkovich 1995 Thm 5.3 / 2012 (commensurable angles, non-isosceles => reptiling),
Thm 6 = Snover-Waiveris-Williams 1991 (reptile counts; the paper cites it as [20], NOT as Laczkovich), Thm 8 = Beeson-Zhang [4, Thm 1.2] = Zhang's Theorem 1,
Thm 11 = Laczkovich 1995 Thm 4.1 (already derived), "Thm 4 of [1]" = Beeson 1206.2229.

DISCHARGED here, for a `CongruentDissection N` (the paper's tilings: congruent tiles, reflections allowed, N free):
* Thm 6 (`thm6_bridge`): from `LaczFormal.reptile_SWW`.  Printed/formal differences: the formal conclusion is about `RightLegs D A B` (sides of the model) and
  `TileAngles`; the printed one is about the target `T`; for a reptiling they are the same shape, bridged through the angle permutation.
* Thm 5 (`thm5_bridge`): from `lemma1a` and `T51i15.thm53_full` (clause c(T) = 1 for non-isosceles T).  Difference: the printed Thm 5 says "the tiling is a reptiling"
  (tile similar to T); the formal route is c(T) = 1 plus `self_mem_cSet`, giving equal shapes.  Needs T not equilateral and not isosceles (here: scalene, from `hniso`).
* Thm 8 (`comm_of_zhang`): from `ZhangRat9Printed.zhang_thm1_printed` (three printed hypotheses: not commensurable angles, not similar, not right).  Difference:
  the printed conclusion is commensurable SIDES; `BeesonOther633A.Comm alpha beta` is the law-of-sines form (sin ratios rational); bridged by `oppLen_eq`.
  The "R not right" hypothesis is derived from `3a+2b = pi` or `3a+3b = pi` with positive angles inside `nonreptile_cong`.

NOT discharged: Beeson 1206.2229 Thm 4 (`hThm4`, `N + m^2 = 2 k^2` for the tile with 3a+2b = pi): no Lean statement of it exists in the project.
`thm1_forward_cong` needs only that hypothesis.
-/

open Real Erdos634.Geometry Erdos634.Draft.TheoremPConditional Erdos634.Draft.LaczFormal
open Erdos634.Draft.BeesonOther633A Erdos634.Draft.BeesonOther633B Erdos634.Draft.BeesonOther633C Erdos634.Draft.BeesonOther633F Erdos634.Draft.BeesonOther633G
open Erdos634.Draft.BeesonOther633H

namespace Erdos634.Draft.BeesonOther633I

/-! ### List permutations versus `Equiv.Perm (Fin 3)` -/

theorem pair_perm {x y u v : ℝ} (h : [x, y].Perm [u, v]) : (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by
  have hx : x ∈ [u, v] := h.subset (by simp)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · left; exact ⟨rfl, by simpa using (List.singleton_perm.mp ((List.perm_cons _).mp h))⟩
  · right; refine ⟨rfl, ?_⟩
    have := (List.perm_cons x).mp (h.trans (List.Perm.swap _ _ _))
    simpa using (List.singleton_perm.mp this)

theorem exists_perm3 (i j k : Fin 3) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ∃ σ : Equiv.Perm (Fin 3), σ 0 = i ∧ σ 1 = j ∧ σ 2 = k := by
  revert i j k; decide

theorem perm_equiv {a b : Fin 3 → ℝ} (h : [a 0, a 1, a 2].Perm [b 0, b 1, b 2]) :
    ∃ σ : Equiv.Perm (Fin 3), ∀ k, a k = b (σ k) := by
  suffices H : ∃ i j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ a 0 = b i ∧ a 1 = b j ∧ a 2 = b k by
    obtain ⟨i, j, k, hij, hik, hjk, e0, e1, e2⟩ := H
    obtain ⟨σ, s0, s1, s2⟩ := exists_perm3 i j k hij hik hjk
    refine ⟨σ, fun m => ?_⟩
    fin_cases m
    · simpa [s0] using e0
    · simpa [s1] using e1
    · simpa [s2] using e2
  have hx : a 0 ∈ [b 0, b 1, b 2] := h.subset (by simp)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with h0 | h0 | h0
  · rw [h0] at h
    have h2 := (List.perm_cons _).mp h
    rcases pair_perm h2 with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact ⟨0, 1, 2, by decide, by decide, by decide, h0, e1, e2⟩
    · exact ⟨0, 2, 1, by decide, by decide, by decide, h0, e1, e2⟩
  · rw [h0] at h
    have h' : [b 1, b 0, b 2].Perm [b 0, b 1, b 2] := List.Perm.swap (b 0) (b 1) [b 2]
    have h2 := (List.perm_cons (b 1)).mp (h.trans h'.symm)
    rcases pair_perm h2 with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact ⟨1, 0, 2, by decide, by decide, by decide, h0, e1, e2⟩
    · exact ⟨1, 2, 0, by decide, by decide, by decide, h0, e1, e2⟩
  · rw [h0] at h
    have h' : [b 2, b 0, b 1].Perm [b 0, b 1, b 2] :=
      (List.Perm.swap (b 0) (b 2) [b 1]).trans (List.Perm.cons (b 0) (List.Perm.swap (b 1) (b 2) []))
    have h2 := (List.perm_cons (b 2)).mp (h.trans h'.symm)
    rcases pair_perm h2 with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact ⟨2, 0, 1, by decide, by decide, by decide, h0, e1, e2⟩
    · exact ⟨2, 1, 0, by decide, by decide, by decide, h0, e1, e2⟩

/-- Reindexing a triple by a permutation gives a list permutation. -/
theorem perm_reindex (f : Fin 3 → ℝ) (σ : Equiv.Perm (Fin 3)) :
    [f (σ 0), f (σ 1), f (σ 2)].Perm [f 0, f 1, f 2] := by
  have := Equiv.Perm.ofFn_comp_perm σ f
  simpa [List.ofFn_succ] using this

variable {N : ℕ}

theorem perm_of_sim (D : CongruentDissection N) (h : SimilarTM D) :
    [D.target.angleAt 0, D.target.angleAt 1, D.target.angleAt 2].Perm
      [D.model.angleAt 0, D.model.angleAt 1, D.model.angleAt 2] := by
  obtain ⟨σ, hσ⟩ := Erdos634.BeesonMap34.angSim_of_similarTM h
  have := perm_reindex D.model.angleAt σ
  rw [hσ 0, hσ 1, hσ 2] at this
  exact this

theorem sim_of_perm (D : CongruentDissection N)
    (h : [D.target.angleAt 0, D.target.angleAt 1, D.target.angleAt 2].Perm
      [D.model.angleAt 0, D.model.angleAt 1, D.model.angleAt 2]) : SimilarTM D := by
  obtain ⟨σ, hσ⟩ := perm_equiv (a := D.target.angleAt) (b := D.model.angleAt) h
  exact Erdos634.BeesonMap34.similarTM_of_angSim ⟨σ, fun k => (hσ k).symm⟩

/-- the three model angles in the order `i, j, k` (all distinct) sum to `pi`. -/
theorem sum_ijk (T : Tri) (i j k : Fin 3) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    T.angleAt i + T.angleAt j + T.angleAt k = π := by
  obtain ⟨σ, s0, s1, s2⟩ := exists_perm3 i j k hij hik hjk
  have h := Equiv.sum_comp σ (fun m => T.angleAt m)
  rw [Fin.sum_univ_three, Fin.sum_univ_three, s0, s1, s2] at h
  linarith [Erdos634.Draft.LaczFormal.angleAt_sum T]

/-! ### Thm 6 (Snover-Waiveris-Williams) -/

theorem thm6_bridge (D : CongruentDissection N) (hN : ¬ IsSquare N)
    (hrep : [D.target.angleAt 0, D.target.angleAt 1, D.target.angleAt 2].Perm
      [D.model.angleAt 0, D.model.angleAt 1, D.model.angleAt 2]) :
    Thm6Out N [D.target.angleAt 0, D.target.angleAt 1, D.target.angleAt 2] := by
  rcases reptile_SWW D (sim_of_perm D hrep) with h | ⟨A, B, hAB, hRL⟩ | ⟨⟨m, hm⟩, hTA⟩
  · exact Or.inl h
  · right; left
    obtain ⟨i, j, k, hij, hik, hjk, hk, hl⟩ := hRL
    have pi' := Erdos634.Geometry.Row3.RP.oppLen_pos D.model i
    have pj' := Erdos634.Geometry.Row3.RP.oppLen_pos D.model j
    have hA : 0 < A := by
      rcases Nat.eq_zero_or_pos A with h0 | h0
      · exfalso
        subst h0
        have : (B : ℝ) = 0 := by
          have : D.model.oppLen i * B = 0 := by simpa using hl
          rcases mul_eq_zero.mp this with h | h
          · exact absurd h pi'.ne'
          · exact h
        have hB0 : B = 0 := by exact_mod_cast this
        subst hB0
        exact hN ⟨0, by simpa using hAB⟩
      · exact h0
    have hB : 0 < B := by
      rcases Nat.eq_zero_or_pos B with h0 | h0
      · exfalso
        subst h0
        have : (A : ℝ) = 0 := by
          have : D.model.oppLen j * A = 0 := by simpa using hl.symm
          rcases mul_eq_zero.mp this with h | h
          · exact absurd h pj'.ne'
          · exact h
        exact absurd (by exact_mod_cast this : A = 0) hA.ne'
      · exact h0
    refine ⟨A, B, hAB, hA, hB, D.model.angleAt i, D.model.angleAt j, ?_, ?_⟩
    · obtain ⟨σ, s0, s1, s2⟩ := exists_perm3 i j k hij hik hjk
      have h1 := perm_reindex D.model.angleAt σ
      rw [s0, s1, s2, hk] at h1
      exact h1.trans hrep.symm
    · have hsum := sum_ijk D.model i j k hij hik hjk
      rw [hk] at hsum
      have hj : D.model.angleAt j = π / 2 - D.model.angleAt i := by linarith
      have hsi : 0 < sin (D.model.angleAt i) := Erdos634.Draft.LaczFormal.Thm21.sin_angleAt_pos D.model i
      have hsj : 0 < sin (D.model.angleAt j) := Erdos634.Draft.LaczFormal.Thm21.sin_angleAt_pos D.model j
      have hcos : cos (D.model.angleAt i) = sin (D.model.angleAt j) := by
        rw [hj, Real.sin_pi_div_two_sub]
      rw [Real.tan_eq_sin_div_cos, hcos]
      have ei := Erdos634.Geometry.A1Field.oppLen_eq D.model i
      have ej := Erdos634.Geometry.A1Field.oppLen_eq D.model j
      have hc := Erdos634.Geometry.A1Field.circD_pos D.model
      have hB' : (0 : ℝ) < B := by exact_mod_cast hB
      rw [div_eq_div_iff hsj.ne' hB'.ne']
      rw [ei, ej] at hl
      apply mul_left_cancel₀ hc.ne'
      linear_combination hl
  · right; right
    refine ⟨m, hm, ?_⟩
    obtain ⟨σ, h0, h1, h2⟩ := hTA
    have h := perm_reindex D.model.angleAt σ
    rw [h0, h1, h2] at h
    exact ((List.Perm.cons (π / 6) (List.Perm.swap (π / 3) (π / 2) [])).trans h).trans hrep.symm

/-! ### Thm 5 (Laczkovich 1995 Thm 5.3, via c(T) = 1) -/

theorem thm5_bridge (D : CongruentDissection N)
    (hniso : ∀ i j, i ≠ j → D.target.angleAt i ≠ D.target.angleAt j)
    (hall : ∀ l, ∃ q : ℚ, D.model.angleAt l = q * π) :
    [D.target.angleAt 0, D.target.angleAt 1, D.target.angleAt 2].Perm
      [D.model.angleAt 0, D.model.angleAt 1, D.model.angleAt 2] := by
  have hcm : CommAngles D.model := (commAngles_iff _).mpr hall
  have hct := lemma1a D hcm
  have hne : ∃ k, D.target.angleAt k ≠ π / 3 := by
    by_contra hcon
    push Not at hcon
    exact hniso 0 1 (by decide) ((hcon 0).trans (hcon 1).symm)
  have h1 := (Erdos634.Draft.LaczFormal.T51i15.thm53_full D.target hct hne).2.2.2.2.1 hniso
  unfold Erdos634.Laczkovich9.cT at h1
  obtain ⟨a, ha⟩ := Set.ncard_eq_one.mp h1
  have m1 := Erdos634.Laczkovich9.self_mem_cSet D.target
  have m2 : Erdos634.Laczkovich9.shape D.model ∈ Erdos634.Laczkovich9.cSet D.target := ⟨N, D, rfl, rfl⟩
  rw [ha, Set.mem_singleton_iff] at m1 m2
  have hs : Erdos634.Laczkovich9.shape D.target = Erdos634.Laczkovich9.shape D.model := m1.trans m2.symm
  have hs' : ((([D.target.angleAt 0, D.target.angleAt 1, D.target.angleAt 2] : List ℝ) : Multiset ℝ)) =
      (([D.model.angleAt 0, D.model.angleAt 1, D.model.angleAt 2] : List ℝ) : Multiset ℝ) := hs
  exact Multiset.coe_eq_coe.mp hs'

/-! ### Thm 8 (Beeson-Zhang 1.2 = Zhang Thm 1) -/

theorem comm_of_zhang (D : CongruentDissection N) (α β : ℝ)
    (hp : [α, β, π - α - β].Perm [D.model.angleAt 0, D.model.angleAt 1, D.model.angleAt 2])
    (hirr : ¬ ∃ q : ℚ, α = q * π)
    (hnr : ¬ [D.target.angleAt 0, D.target.angleAt 1, D.target.angleAt 2].Perm
      [D.model.angleAt 0, D.model.angleAt 1, D.model.angleAt 2])
    (hR : α ≠ π / 2 ∧ β ≠ π / 2 ∧ π - α - β ≠ π / 2) : Comm α β := by
  have hp' : [(![α, β, π - α - β] : Fin 3 → ℝ) 0, (![α, β, π - α - β] : Fin 3 → ℝ) 1,
      (![α, β, π - α - β] : Fin 3 → ℝ) 2].Perm [D.model.angleAt 0, D.model.angleAt 1, D.model.angleAt 2] := hp
  obtain ⟨σ, hσ⟩ := perm_equiv hp'
  have e0 : α = D.model.angleAt (σ 0) := hσ 0
  have e1 : β = D.model.angleAt (σ 1) := hσ 1
  have e2 : π - α - β = D.model.angleAt (σ 2) := hσ 2
  have hnc : ¬ ∀ k, ∃ r : ℚ, D.model.angleAt k = (r : ℝ) * π := by
    intro h
    obtain ⟨r, hr⟩ := h (σ 0)
    exact hirr ⟨r, e0.trans hr⟩
  have hns : ¬ SimilarTM D := fun hs => hnr (perm_of_sim D hs)
  have hnoright : ∀ k, D.model.angleAt k ≠ π / 2 := by
    intro k
    obtain ⟨m, rfl⟩ := σ.surjective k
    fin_cases m
    · exact fun h => hR.1 (e0.trans h)
    · exact fun h => hR.2.1 (e1.trans h)
    · exact fun h => hR.2.2 (e2.trans h)
  have hZ := Erdos634.Draft.ZhangRat9Printed.zhang_thm1_printed D hnc hns hnoright
  have hc := Erdos634.Geometry.A1Field.circD_pos D.model
  have hs2 : 0 < sin (π - α - β) := by
    rw [e2]; exact Erdos634.Draft.LaczFormal.Thm21.sin_angleAt_pos D.model (σ 2)
  have key : ∀ x y : Fin 3, ∃ q : ℚ, (q : ℝ) = sin (D.model.angleAt x) / sin (D.model.angleAt y) := by
    intro x y
    obtain ⟨p, q, hp0, hq0, hpq⟩ := hZ x y
    have ex := Erdos634.Geometry.A1Field.oppLen_eq D.model x
    have ey := Erdos634.Geometry.A1Field.oppLen_eq D.model y
    have hsy : 0 < sin (D.model.angleAt y) := Erdos634.Draft.LaczFormal.Thm21.sin_angleAt_pos D.model y
    refine ⟨(q : ℚ) / p, ?_⟩
    have hp0' : (0 : ℝ) < p := by exact_mod_cast hp0
    rw [ex, ey] at hpq
    push_cast
    rw [div_eq_div_iff hp0'.ne' hsy.ne']
    apply mul_left_cancel₀ hc.ne'
    linear_combination -hpq
  refine ⟨?_, ?_⟩
  · obtain ⟨q, hq⟩ := key (σ 0) (σ 2)
    exact ⟨q, by rw [hq, ← e0, ← e2]⟩
  · obtain ⟨q, hq⟩ := key (σ 1) (σ 2)
    exact ⟨q, by rw [hq, ← e1, ← e2]⟩

/-! ### Non-reptile case and Theorem 1 (forward) for congruent dissections: Thm 5, 6, 8 discharged -/

/-- The statement of `Beeson 1206.2229 Thm 4` used by the paper (the only remaining cited hypothesis), for the dissection `D`. -/
def Thm4Hyp (D : CongruentDissection N) : Prop :=
  ∀ α β : ℝ, 3 * α + 2 * β = π →
    [α, β, π - α - β].Perm [D.model.angleAt 0, D.model.angleAt 1, D.model.angleAt 2] →
    [D.target.angleAt 0, D.target.angleAt 1, D.target.angleAt 2].Perm [2 * α, β, α + β] →
    ∃ m k : ℤ, k ≠ 0 ∧ 2 * sin (α / 2) = (m : ℝ) / k ∧ (N : ℤ) + m ^ 2 = 2 * k ^ 2

theorem nonreptile_cong (D : CongruentDissection N) (hN : ¬ IsSquare N)
    (hniso : ∀ i j, i ≠ j → D.target.angleAt i ≠ D.target.angleAt j)
    (hThm4 : Thm4Hyp D)
    (hnr : ¬ [D.target.angleAt 0, D.target.angleAt 1, D.target.angleAt 2].Perm
      [D.model.angleAt 0, D.model.angleAt 1, D.model.angleAt 2]) :
    ∃ A B C : ℝ, [A, B, C].Perm [D.target.angleAt 0, D.target.angleAt 1, D.target.angleAt 2] ∧
      (C4 A B C ∨ C5 A B C ∨ C6 A B C ∨ C7 A B C ∨ C8 A B C) := by
  rcases thm11 (Erdos634.Draft.LaczFormal4.toSimRD D.toRegion) D.target rfl hniso
      (fun hall => thm5_bridge D hniso hall) with h | ⟨α, β, hirr, hinc, sh, hp⟩
  · exact absurd h hnr
  have hp : [α, β, π - α - β].Perm [D.model.angleAt 0, D.model.angleAt 1, D.model.angleAt 2] := hp
  have mem : ∀ x ∈ [α, β, π - α - β], 0 < x := by
    intro x hx
    have := hp.subset hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with h | h | h <;> rw [h] <;> exact Erdos634.MarchFlank.cornerAngle_pos D.model _
  have hα : 0 < α := mem α (by simp)
  have hβ : 0 < β := mem β (by simp)
  have hγ : 0 < π - α - β := mem _ (by simp)
  have hrelAny : 3 * α + 2 * β = π ∨ 3 * α + 3 * β = π := by
    rcases sh with ⟨hr, -⟩ | ⟨hr, -⟩
    exacts [Or.inl hr, Or.inr hr]
  have hR : α ≠ π / 2 ∧ β ≠ π / 2 ∧ π - α - β ≠ π / 2 := by
    rcases hrelAny with hr | hr
    · refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> linarith
    · refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> linarith
  have hComm := comm_of_zhang D α β hp hirr hnr hR
  rcases sh with ⟨hrel, h | h⟩ | ⟨hrel, h | h | h | h⟩
  · obtain ⟨⟨q1, h1⟩, ⟨q2, h2⟩⟩ := hComm
    have hsγ : 0 < sin (π - α - β) := Real.sin_pos_of_pos_of_lt_pi hγ (by linarith)
    have hsa : (q1 : ℝ) * sin (π - α - β) = 1 * sin α := by rw [h1]; field_simp
    have hsb : (q2 : ℝ) * sin (π - α - β) = 1 * sin β := by rw [h2]; field_simp
    obtain ⟨s, hs⟩ := (prop9 hα hβ one_pos hrel hsa hsb).mp ⟨⟨q1, by simp⟩, ⟨q2, by simp⟩⟩
    exact ⟨α, 2 * α, 2 * β, h.symm, Or.inr (Or.inr (Or.inl ⟨rfl, s, hs.symm⟩))⟩
  · obtain ⟨m, k, hk, hmk, hN4⟩ := hThm4 α β hrel hp h
    refine ⟨2 * α, β, α + β, h.symm, Or.inr (Or.inr (Or.inr (Or.inl ⟨by ring, m, k, hk, ?_, ?_⟩)))⟩
    · rw [show 2 * α / 4 = α / 2 by ring]; exact hmk
    · rintro ⟨r, hr⟩
      apply hN
      have h2 : ((r.natAbs * r.natAbs : ℕ) : ℤ) = N := by
        push_cast; rw [abs_mul_abs_self]; linarith
      exact ⟨r.natAbs, by exact_mod_cast h2.symm⟩
  all_goals
    have hs3 : α + β = π / 3 := by linarith
    have c1 := (prop10_comm_iff (Or.inl hs3)).mp hComm
    have c2 := (prop10_cond_iff hα (by linarith)).mp c1
  · exact ⟨α, 2 * α, 3 * β, h.symm, Or.inr (Or.inl ⟨rfl, c2⟩)⟩
  · exact ⟨α, 2 * β, 2 * α + β, h.symm, Or.inr (Or.inr (Or.inr (Or.inr ⟨by ring, c2⟩)))⟩
  · exact ⟨α, α + 2 * β, α + β,
      ((List.Perm.cons α (List.Perm.swap (α + β) (α + 2 * β) [])).trans h.symm),
      Or.inl ⟨hs3, c2⟩⟩
  · obtain ⟨⟨p, hpp⟩, ⟨q, hqq⟩⟩ := c1
    refine ⟨2 * α, 2 * β, α + β, h.symm, Or.inl ⟨hs3, p / q, ?_⟩⟩
    rw [show 2 * α / 2 = α by ring, Real.tan_eq_sin_div_cos]
    push_cast
    rw [hpp, hqq, mul_div_assoc]

/-- **Theorem 1, left to right, for a congruent dissection of `T = D.target` into `N` non-square tiles.**  The ONLY cited hypothesis left is Beeson 1206.2229 Thm 4
(`Thm4Hyp D`); the printed Thms 5, 6 and 8 are proved from Lean theorems (`thm5_bridge`, `thm6_bridge`, `comm_of_zhang`). -/
theorem thm1_forward_cong (D : CongruentDissection N) (hN : ¬ IsSquare N) (hThm4 : Thm4Hyp D) :
    ThmOneRHS D.target := by
  by_cases hniso : ∀ i j, i ≠ j → D.target.angleAt i ≠ D.target.angleAt j
  · by_cases hrep : [D.target.angleAt 0, D.target.angleAt 1, D.target.angleAt 2].Perm
        [D.model.angleAt 0, D.model.angleAt 1, D.model.angleAt 2]
    · obtain ⟨A, B, C, hp, h⟩ := reptile_forward (thm6_bridge D hN hrep) hN
      exact ⟨A, B, C, hp, by rcases h with h | h; exacts [Or.inr (Or.inl h), Or.inr (Or.inr (Or.inl h))]⟩
    · obtain ⟨A, B, C, hp, h⟩ := nonreptile_cong D hN hniso hThm4 hrep
      exact ⟨A, B, C, hp, by
        rcases h with h | h | h | h | h
        exacts [Or.inr (Or.inr (Or.inr (Or.inl h))), Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))),
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))), Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))),
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))]⟩
  · push Not at hniso
    obtain ⟨i, j, hij, he⟩ := hniso
    obtain ⟨A, B, C, hp, h⟩ := iso_perm D.target hij he
    exact ⟨A, B, C, hp, Or.inl h⟩

/-! ### Controls on real dissection objects -/

/-- Thm 6 bridge on a real reptiling: the N = 2 dissection of the right isosceles triangle (non-square N, similar). -/
theorem thm6_ctl : ∃ (N : ℕ) (D : CongruentDissection N), ¬ IsSquare N ∧ SimilarTM D ∧
    Thm6Out N [D.target.angleAt 0, D.target.angleAt 1, D.target.angleAt 2] := by
  obtain ⟨N, D, hs, hN⟩ := similar_witness_TT2
  exact ⟨N, D, hN, hs, thm6_bridge D hN (perm_of_sim D hs)⟩

/-- 143 (tile (3,5,7), target (39,49,55), Group 2 / case (4)): `Thm4Hyp` holds VACUOUSLY (the tile has an angle 2 pi / 3, which is incompatible with 3a+2b = pi),
so `thm1_forward_cong` applies unconditionally, and the conclusion `ThmOneRHS` is obtained on the real 143 object. -/
theorem thm1_143 : ∃ D : CongruentDissection 143, ThmOneRHS D.target := by
  obtain ⟨D, α, τ, hdata, -, -, -, -, -, -⟩ := Erdos634.Draft.BeesonMap25b.hyp_143
  have hN : ¬ IsSquare 143 := by
    rintro ⟨r, hr⟩
    have : r ≤ 12 := by nlinarith
    interval_cases r <;> omega
  refine ⟨D, thm1_forward_cong D hN ?_⟩
  intro a b hrel hp _
  exfalso
  obtain ⟨σ, -, -, -, -, h2, -⟩ := hdata
  have hpos : ∀ x ∈ [a, b, π - a - b], 0 < x := by
    intro x hx
    have := hp.subset hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with h | h | h <;> rw [h] <;> exact Erdos634.MarchFlank.cornerAngle_pos D.model _
  have ha : 0 < a := hpos a (by simp)
  have hb : 0 < b := hpos b (by simp)
  have hm : D.model.angleAt (σ 2) ∈ [D.model.angleAt 0, D.model.angleAt 1, D.model.angleAt 2] := by
    generalize σ 2 = m
    fin_cases m <;> simp
  have := hp.symm.subset hm
  rw [h2] at this
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with h | h | h <;> linarith [Real.pi_pos]

#print axioms pair_perm
#print axioms perm_equiv
#print axioms thm6_bridge
#print axioms thm5_bridge
#print axioms comm_of_zhang
#print axioms nonreptile_cong
#print axioms thm1_forward_cong
#print axioms thm6_ctl
#print axioms thm1_143

end Erdos634.Draft.BeesonOther633I
