import Erdos634.Draft.BeesonFan8Count
import Erdos634.Draft.BeesonFan7Hnob

/-!
# SpokeLabels 8, part 8: `hnob` of Beeson-Rosu Lemma 31, Case 1c, for `P` not a vertex of the target

NOTE, UNAUDITED.  Credit: Michael Beeson (arXiv 1206.2229 v4, Lemma 8), Beeson-Rosu Lemma 31 Case 1c, Zhang, Laczkovich, Paliy.
Formalization debt, not progress on the /goal outcomes.

CORRECTION of the earlier outline (PRINTED_ISSUES.md FAN7 entry): the gamma tile at `P` that makes the vertex figure (1,1,1) is Tile 0, supplied by printed fact (A)
(`fact_A` with `X = P`), NOT a chain tile; `hPgamma_31` only says the chain tiles in `PR` have no gamma at `P`.  The printed proof says: Tile 2 with its b edge on PR would
have alpha at P as Tile 1 does; at a point interior to AC, Tile 0 has gamma there and the remaining angle `pi - gamma - 2 alpha = beta - alpha` is not a nonnegative combination of alpha, beta.

* `no_two_alpha`: a non-corner frontier point `P` with a gamma tile (`gamma > pi/2`, `alpha/beta` irrational) carries at most one alpha tile.
* `hnob_noncorner`: the hypothesis `hnob` of `case1c_close` / `case1c_multiple` for `P` not a vertex of the target and a gamma tile `t0` at `P`.
NOT here: the corner case `P` a vertex of the target (then `Q` is the other corner of `AC` and `AC` is the single c edge `PQ`, contradicting printed (v)); that step is a one-line use of (v)
once (v) is stated as a hypothesis (no tile edge from corner to corner).
-/

open Erdos634.Geometry Erdos634.BeesonMap22a Erdos634.Draft.LaczFormal.Graph

namespace Erdos634.Draft.BeesonFan

variable {N : ℕ}

theorem no_two_alpha (D : CongruentDissection N) {P : Plane} (hP : P ∈ frontier D.target.carrier)
    (hv : P ∉ Set.range D.target.pts) (t0 ta tb : Fin N) (h0 : (D.tile t0).localAngle P = mA D 2)
    (hab : ta ≠ tb) (ha : (D.tile ta).localAngle P = mA D 0) (hb : (D.tile tb).localAngle P = mA D 0)
    (hγ : Real.pi / 2 < mA D 2) (hirr : ¬ ∃ q : ℚ, mA D 0 = (q : ℝ) * mA D 1) : False := by
  classical
  have hα : 0 < mA D 0 := Erdos634.MarchFlank.cornerAngle_pos D.model 0
  have hβ : 0 < mA D 1 := Erdos634.MarchFlank.cornerAngle_pos D.model 1
  have hγp : 0 < mA D 2 := Erdos634.MarchFlank.cornerAngle_pos D.model 2
  have hsum := mA_sum D
  have hpi := Real.pi_pos
  set S : Finset (Fin N) := Finset.univ.filter (fun i => 0 < (D.tile i).localAngle P) with hS
  have hmemS : ∀ i, i ∈ S ↔ 0 < (D.tile i).localAngle P := by intro i; simp [hS]
  have hzero : ∀ i, i ∉ S → (D.tile i).localAngle P = 0 := by
    intro i hi
    have := Tri.localAngle_nonneg (D.tile i) P
    have h' : ¬ 0 < (D.tile i).localAngle P := fun h => hi ((hmemS i).mpr h)
    linarith [not_lt.mp h']
  have htot : ∑ i ∈ S, (D.tile i).localAngle P = Real.pi := by
    have := D.sum_localAngle_eq P
    rw [D.target.localAngle_frontier hP hv] at this
    rw [← this]
    exact Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => hzero i hi)
  have hval : ∀ i ∈ S, (D.tile i).localAngle P = mA D 0 ∨ (D.tile i).localAngle P = mA D 1 ∨ (D.tile i).localAngle P = mA D 2 := by
    intro i hi
    have hpos := (hmemS i).mp hi
    have hle : (D.tile i).localAngle P ≤ Real.pi := by
      rw [← htot]
      exact Finset.single_le_sum (f := fun i => (D.tile i).localAngle P) (fun j _ => Tri.localAngle_nonneg _ _) hi
    rcases tile_localAngle_cases D i P with h | h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · exfalso
      by_cases hi1 : i = ta
      · subst hi1; rw [ha] at h; linarith
      · have := Erdos634.BeesonFan6.pair_le_pi_frontier D.toDissection hP hi1
        rw [h, ha] at this; linarith
    · exfalso; linarith
    · exfalso; linarith
  have ht0S : t0 ∈ S := (hmemS _).mpr (by rw [h0]; exact hγp)
  have haS : ta ∈ S := (hmemS _).mpr (by rw [ha]; exact hα)
  have hbS : tb ∈ S := (hmemS _).mpr (by rw [hb]; exact hα)
  have ha0 : ta ≠ t0 := fun e => by subst e; rw [h0] at ha; linarith
  have hb0 : tb ≠ t0 := fun e => by subst e; rw [h0] at hb; linarith
  set R : Finset (Fin N) := ((S.erase t0).erase ta).erase tb with hR
  have hRsub : R ⊆ S := fun i hi => Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hi))
  obtain ⟨x, y, z, hxs, -⟩ := sum_counts R (fun i => (D.tile i).localAngle P) (mA D 0) (mA D 1) (mA D 2)
    (fun i hi => hval i (hRsub hi))
  have hbmem : tb ∈ (S.erase t0).erase ta := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_erase.mpr ⟨hb0, hbS⟩⟩
  have hamem : ta ∈ S.erase t0 := Finset.mem_erase.mpr ⟨ha0, haS⟩
  have h1 := Finset.add_sum_erase (S.erase t0) (fun i => (D.tile i).localAngle P) hamem
  have h2 := Finset.add_sum_erase ((S.erase t0).erase ta) (fun i => (D.tile i).localAngle P) hbmem
  have h3 := Finset.add_sum_erase S (fun i => (D.tile i).localAngle P) ht0S
  simp only at h1 h2 h3
  rw [← hR] at h2
  rw [ha] at h1; rw [hb] at h2; rw [h0] at h3
  have hRsum : ∑ i ∈ R, (D.tile i).localAngle P = mA D 1 - mA D 0 := by linarith
  rw [hRsum] at hxs
  have hz0 : z = 0 := by
    by_contra hz
    have hz1 : (1 : ℝ) ≤ z := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hz
    have hx0 : (0 : ℝ) ≤ x := Nat.cast_nonneg x
    have hy0 : (0 : ℝ) ≤ y := Nat.cast_nonneg y
    nlinarith [mul_nonneg hx0 hα.le, mul_nonneg hy0 hβ.le]
  subst hz0
  simp only [Nat.cast_zero, zero_mul, add_zero] at hxs
  -- (x + 1) alpha = (1 - y) beta
  have hy1 : (y : ℝ) ≠ 1 := by
    intro h; rw [h] at hxs
    nlinarith [mul_nonneg (Nat.cast_nonneg x : (0 : ℝ) ≤ x) hα.le]
  apply hirr
  refine ⟨((1 : ℚ) - y) / ((x : ℚ) + 1), ?_⟩
  push_cast
  have hx1 : ((x : ℝ) + 1) ≠ 0 := by positivity
  field_simp
  nlinarith [hxs]

/-- **`hnob` for `P` not a vertex of the target.**  `t0` is Tile 0 (gamma at `P`); `hPγ` is the conclusion of `hPgamma_31`; `hba`, `hbc` say `b != a, c`. -/
theorem hnob_noncorner (D : CongruentDissection N) (i₁ : Fin N) (k₁ : Fin 3) (f : Plane →ₗ[ℝ] ℝ) (c : ℝ) (hf : f ≠ 0)
    (hle1 : ∀ j, f ((D.tile i₁).pts j) ≤ c)
    (hb : dist ((D.tile i₁).pts k₁) ((D.tile i₁).pts (k₁ + 1)) = dist (D.model.pts 0) (D.model.pts 2))
    (hba : dist (D.model.pts 0) (D.model.pts 2) ≠ dist (D.model.pts 1) (D.model.pts 2))
    (hbc : dist (D.model.pts 0) (D.model.pts 2) ≠ dist (D.model.pts 0) (D.model.pts 1))
    (hPfr : (D.tile i₁).pts k₁ ∈ frontier D.target.carrier) (hPnc : (D.tile i₁).pts k₁ ∉ Set.range D.target.pts)
    (hγR : (D.tile i₁).localAngle ((D.tile i₁).pts (k₁ + 1)) = mA D 2)
    (t0 : Fin N) (h0 : (D.tile t0).localAngle ((D.tile i₁).pts k₁) = mA D 2)
    (hγ : Real.pi / 2 < mA D 2) (hirr : ¬ ∃ q : ℚ, mA D 0 = (q : ℝ) * mA D 1)
    (hPγ : ∀ e ∈ D.lineChain (-f) (-c), (D.tile e.1).edge e.2 ⊆ segment ℝ ((D.tile i₁).pts k₁) ((D.tile i₁).pts (k₁ + 1)) →
      (D.tile e.1).localAngle ((D.tile i₁).pts k₁) ≠ mA D 2) :
    ∀ e ∈ D.lineChain (-f) (-c),
      (D.tile e.1).edge e.2 ⊆ segment ℝ ((D.tile i₁).pts k₁) ((D.tile i₁).pts (k₁ + 1)) →
      dist ((D.tile e.1).pts e.2) ((D.tile e.1).pts (e.2 + 1)) ≠ dist (D.model.pts 0) (D.model.pts 2) := by
  intro e he hseg hdist
  have hα : 0 < mA D 0 := Erdos634.MarchFlank.cornerAngle_pos D.model 0
  have hsum := mA_sum D
  have hβ : 0 < mA D 1 := Erdos634.MarchFlank.cornerAngle_pos D.model 1
  have hα2 : mA D 0 ≠ mA D 2 := fun h => by linarith
  have hπ := Real.pi_pos
  have hα2 : mA D 0 ≠ mA D 2 := fun h => by linarith
  have hPR : (D.tile i₁).pts k₁ ≠ (D.tile i₁).pts (k₁ + 1) := fun h =>
    fin3_ne_one k₁ ((D.tile i₁).indep.injective h).symm
  obtain ⟨hPe, -, -⟩ := hnob_angles D e.1 e.2 hPR hb hba hbc hα2 hseg hdist (hPγ e he hseg)
  have h1 := b_edge_angles D i₁ k₁ (k₁ + 1) (fin3_ne_one k₁).symm hb hba hbc
  have hαP : (D.tile i₁).localAngle ((D.tile i₁).pts k₁) = mA D 0 := by
    rcases h1 with ⟨u, -⟩ | ⟨-, v⟩
    · exact u
    · exfalso; rw [hγR] at v; exact hα2 v.symm
  have hne := Erdos634.BeesonFan6.chain_ne_tile1 D.toDissection i₁ f c hf hle1 he
  exact no_two_alpha D hPfr hPnc t0 e.1 i₁ h0 hne hPe hαP hγ hirr

end Erdos634.Draft.BeesonFan

#print axioms Erdos634.Draft.BeesonFan.no_two_alpha
#print axioms Erdos634.Draft.BeesonFan.hnob_noncorner
