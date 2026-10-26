import Mathlib
import Erdos634.Draft.BRPFW4L34c6
import Erdos634.Draft.BRPFW4L34Final

/-!
Credit: Michael Beeson and Rosu (arXiv 2607.23453 v3, Lemma 34), Laczkovich, Bonfioli, Zhang, Paliy, Herdt.
# BRPFOwn4a: the COUNTS form of printed Lemma 34 (edge decomposition of the whole side with at least `k` `c` edges)  (NOTE/UNAUDITED)
`printedL34_counts`: the counts form of printed Lemma 34 (the edge decomposition of the whole side has `x` edges `a`, `y` edges `b`, `z` edges `c` with `z >= k` or the printed alternative), from `printedL34_counts_of_cases` (Cases 1-3 as in `printedL34_of_cases`, which lives in `BRPFW4L34c7`) and the chain counts `chain_counts_eq`.  Proof idea as in `printedL34_of_cases`: normalise the side, take the typed chain, and treat the three end cases.
-/

open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Erdos634.Draft.BRPFW4

open Erdos634.Geometry Erdos634.CertCoord Erdos634.Draft.SideRun Set Erdos634.Draft.SideRunG Erdos634.MarchInduction
  Erdos634.MarchSlots Erdos634.BaseBetaTargetCoord Erdos634.Draft.W2E1 Erdos634.Draft.APrimeSeat1


section chaincount
variable {N : ℕ} {D : CongruentDissection N} {m k : ℕ} {α β γ L ax ay : ℝ} {mm : ℕ} {X : ℕ → ℝ} {tile : ℕ → Fin N} {τ : ℕ → Ty}

theorem chain_sum (Ch : ChainG D m k L mm X tile τ) :
    X mm = ∑ i ∈ Finset.range mm, (τ i).lenG (m : ℝ) (k : ℝ) := by
  have : ∀ n, n ≤ mm → X n = ∑ i ∈ Finset.range n, (τ i).lenG (m : ℝ) (k : ℝ) := by
    intro n
    induction n with
    | zero => intro _; simp [Ch.hX0]
    | succ n ih =>
      intro hn
      rw [Finset.sum_range_succ, ← ih (by omega)]
      exact Ch.hstep n (by omega)
  exact this mm le_rfl

/-- counts of the three classes of letters of the chain: `x a + y b + z c = L` -/
theorem chain_counts_eq (Ch : ChainG D m k L mm X tile τ) :
    ∃ x y z : ℕ, (x : ℝ) * ((m : ℝ) * k) + (y : ℝ) * ((k : ℝ) ^ 2 - (m : ℝ) ^ 2) + (z : ℝ) * (k : ℝ) ^ 2 = L ∧
      z = ((Finset.range mm).filter (fun i => τ i = Ty.C1 ∨ τ i = Ty.C2)).card := by
  refine ⟨((Finset.range mm).filter (fun i => τ i = Ty.A1 ∨ τ i = Ty.A2)).card,
    ((Finset.range mm).filter (fun i => τ i = Ty.B1 ∨ τ i = Ty.B2)).card,
    ((Finset.range mm).filter (fun i => τ i = Ty.C1 ∨ τ i = Ty.C2)).card, ?_, rfl⟩
  have hs := chain_sum Ch
  rw [Ch.hXm] at hs
  rw [hs]
  have key : ∀ i, (τ i).lenG (m : ℝ) (k : ℝ) =
      (if (τ i = Ty.A1 ∨ τ i = Ty.A2) then ((m : ℝ) * k) else 0) +
      (if (τ i = Ty.B1 ∨ τ i = Ty.B2) then ((k : ℝ) ^ 2 - (m : ℝ) ^ 2) else 0) +
      (if (τ i = Ty.C1 ∨ τ i = Ty.C2) then (k : ℝ) ^ 2 else 0) := by
    intro i
    cases h : τ i <;> simp [Ty.lenG]
  rw [Finset.sum_congr rfl (fun i _ => key i), Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.sum_filter, ← Finset.sum_filter, ← Finset.sum_filter]
  simp [Finset.sum_const, nsmul_eq_mul]
  ring

theorem chain_counts (S : SetupG D m k α β γ L ax ay) (Ch : ChainG D m k L mm X tile τ) {a h : ℕ}
    (hle : a + h ≤ mm) (hC : ∀ i, i < h → τ (a + i) = Ty.C1 ∨ τ (a + i) = Ty.C2) (hk : k ≤ h) :
    ∃ x y z : ℕ, (x : ℝ) * ((m : ℝ) * k) + (y : ℝ) * ((k : ℝ) ^ 2 - (m : ℝ) ^ 2) + (z : ℝ) * (k : ℝ) ^ 2 = L ∧ k ≤ z := by
  obtain ⟨x, y, z, hs, hz⟩ := chain_counts_eq Ch
  refine ⟨x, y, z, hs, ?_⟩
  rw [hz]
  have hsub : Finset.Ico a (a + h) ⊆ (Finset.range mm).filter (fun i => τ i = Ty.C1 ∨ τ i = Ty.C2) := by
    intro i hi
    rw [Finset.mem_Ico] at hi
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, ?_⟩
    have := hC (i - a) (by omega)
    rwa [show a + (i - a) = i by omega] at this
  have := Finset.card_le_card hsub
  simp at this
  omega

end chaincount

theorem printedL34_counts_of_cases (H1 : L34Case1) (H3 : L34Case3) {N : ℕ} (D₀ : CongruentDissection N) (k m : ℕ) (P0 e : Plane) (L : ℝ)
    (hm1 : 1 ≤ m) (hmk : m < k) (hco : Nat.Coprime m k)
    (hMod : Erdos634.Draft.FDBBaseBetaE1.HasSides D₀.model ((m : ℝ) * k) ((k : ℝ) ^ 2 - (m : ℝ) ^ 2) ((k : ℝ) ^ 2))
    (hirr : ¬ (∃ q : ℚ, alphaT m k = (q : ℝ) * Real.pi))
    (hnoγ : ∀ t (i : Fin 3), (D₀.tile t).pts i ∈ Set.range D₀.target.pts → (D₀.tile t).localAngle ((D₀.tile t).pts i) ≠ gammaT m k)
    (he : ‖e‖ = 1) (hP0 : P0 ∈ Set.range D₀.target.pts) (hP1 : P0 + L • e ∈ Set.range D₀.target.pts) (hL : 0 < L)
    (hnorth : ∀ y ∈ D₀.target.carrier, 0 ≤ cross e (y - P0)) (hEW : L34EndW D₀ k m P0 e) (hEE : L34EndE D₀ k m P0 e L) :
    ∃ x y z : ℕ, (x : ℝ) * ((m : ℝ) * k) + (y : ℝ) * ((k : ℝ) ^ 2 - (m : ℝ) ^ 2) + (z : ℝ) * (k : ℝ) ^ 2 = L ∧ k ≤ z := by
  have H2 := case2_of_case1 H1
  have hyp : L34Hyp D₀ k m P0 e L := ⟨hMod, hirr, hnoγ, he, hP0, hP1, hL, hnorth⟩
  have hEndW : L34EndW D₀ k m P0 e := hEW
  have hEndE : L34EndE D₀ k m P0 e L := hEE
  obtain ⟨D, g, ax, ay, S, hD, hgl, hgc, hv1, hv2⟩ := frame34 m k hm1 hmk hco D₀ hMod he hL hP0 hP1 hnorth
  have hγeq : gammaT m k = 2 * modelAlpha (m : ℝ) (k : ℝ) + modelBeta (m : ℝ) (k : ℝ) := by
    have := S.hA.hrel; unfold gammaT alphaT betaT; linarith
  have hαeq : alphaT m k = modelAlpha (m : ℝ) (k : ℝ) := rfl
  have hβeq : betaT m k = modelBeta (m : ℝ) (k : ℝ) := rfl
  have hng : ∀ t (i : Fin 3), (D.tile t).pts i ∈ Set.range D.target.pts →
      (D.tile t).localAngle ((D.tile t).pts i) ≠ 2 * modelAlpha (m : ℝ) (k : ℝ) + modelBeta (m : ℝ) (k : ℝ) := by
    intro t i hmem
    have hmem' : (D₀.tile t).pts i ∈ Set.range D₀.target.pts := hv2 _ (by rw [← hD t i]; exact hmem)
    rw [localAngle_transport g hD t i, ← hγeq]; exact hnoγ t i hmem'
  obtain ⟨mm, X, tile, τ, Ch⟩ := S.exists_chainG
  have hfirst : (tyOE (τ 0)).l ≠ Ang.ga := by
    intro hga
    obtain ⟨k0, m0, j0, -, -, -, hk0, -, -, -⟩ := Ch.htile 0 Ch.hm0
    have hmem : (D.tile (tile 0)).pts k0 ∈ Set.range D.target.pts := by
      rw [hk0, Ch.hX0, S.tgt]; exact ⟨0, Tg_pts0 S.hL S.hay⟩
    have h1 := hng _ k0 hmem
    rw [hk0, Ch.hX0] at h1
    apply h1
    have := (baseTile_angles S (Ch.htile 0 Ch.hm0)).1
    rw [Ch.hX0, hga] at this; exact this
  have hlast : (tyOE (τ (mm - 1))).r ≠ Ang.ga := by
    intro hga
    obtain ⟨k0, m0, j0, -, -, -, hk0, hm0, -, -⟩ := Ch.htile (mm - 1) (by have := Ch.hm0; omega)
    have hprev := Ch.prev Ch.hm0 le_rfl
    have hmem : (D.tile (tile (mm - 1))).pts m0 ∈ Set.range D.target.pts := by
      rw [hm0, hprev, Ch.hXm, S.tgt]; exact ⟨1, Tg_pts1 S.hL S.hay⟩
    have h1 := hng _ m0 hmem
    rw [hm0, hprev, Ch.hXm] at h1
    apply h1
    have := (baseTile_angles S (Ch.htile (mm - 1) (by have := Ch.hm0; omega))).2
    rw [hprev, Ch.hXm, hga] at this; exact this
  obtain ⟨a, h, hh, hle, hC, hstart, hend⟩ := chain_pig S Ch hfirst hlast
  have hXle : X (a + h) ≤ L := by
    rcases Nat.lt_or_ge (a + h) mm with h1 | h1
    · exact (Ch.lt_L S h1).le
    · have : a + h = mm := by omega
      rw [this, Ch.hXm]
  have hXa : 0 ≤ X a := Ch.nonneg S (by omega)
  have hXh := block_X Ch hle hC h le_rfl
  have hun : X a + (h : ℝ) * (k : ℝ) ^ 2 ≤ L := by rw [← hXh]; exact hXle
  by_cases hk : k ≤ h
  · exact chain_counts S Ch hle hC hk
  · exfalso
    have hhk : h < k := by omega
    have hrun := block_run S hD hgl hgc Ch hle hC
    have hstS := block_stopStart S hD hgl hgc Ch hle hC hP0 rfl hstart
    have hstE := block_stopEnd S hD hgl hgc Ch hle hC hP1 rfl hend
    rw [← hγeq] at hstS hstE
    have hang1 := block_ang1 S hD hgl hgc Ch hle hC hh
    have hang2 := block_ang2 S hD hgl hgc Ch hle hC hh
    have hCa := hC 0 hh
    have hCz := hC (h - 1) (by omega)
    simp only [add_zero] at hCa
    rcases hCa with ha | ha
    · -- Case 1
      rw [ha] at hang1
      exact H1 N D₀ k m P0 e L hm1 hmk hco hyp hEndW (X a) h (fun i => tile (a + i)) hh hhk hXa hun hrun hstS hstE
        (hang1.trans (by rfl))
    · rcases hCz with hz | hz
      · -- Case 3: first tile beta at the west end, last tile beta at the east end
        rw [ha] at hang1
        rw [hz] at hang2
        exact H3 N D₀ k m P0 e L hm1 hmk hco hyp hEndW hEndE (X a) h (fun i => tile (a + i)) hh hhk hXa hun hrun hstS hstE
          (hang1.trans (by rfl)) (hang2.trans (by rfl))
      · -- Case 2: last tile alpha at the east end
        rw [hz] at hang2
        exact H2 N D₀ k m P0 e L hm1 hmk hco hyp hEndE (X a) h (fun i => tile (a + i)) hh hhk hXa hun hrun hstS hstE
          (hang2.trans (by rfl))

/-- **Printed Lemma 34, counts form** (unconditional, from `l34Case1`, `l34Case3`): a side of `T` with both ends vertices and the printed end hypotheses has an edge decomposition `x a + y b + z c = L` with at least `k` `c` edges -/
theorem printedL34_counts {N : ℕ} (D₀ : CongruentDissection N) (k m : ℕ) (P0 e : Plane) (L : ℝ)
    (hm1 : 1 ≤ m) (hmk : m < k) (hco : Nat.Coprime m k)
    (hMod : Erdos634.Draft.FDBBaseBetaE1.HasSides D₀.model ((m : ℝ) * k) ((k : ℝ) ^ 2 - (m : ℝ) ^ 2) ((k : ℝ) ^ 2))
    (hirr : ¬ (∃ q : ℚ, alphaT m k = (q : ℝ) * Real.pi))
    (hnoγ : ∀ t (i : Fin 3), (D₀.tile t).pts i ∈ Set.range D₀.target.pts → (D₀.tile t).localAngle ((D₀.tile t).pts i) ≠ gammaT m k)
    (he : ‖e‖ = 1) (hP0 : P0 ∈ Set.range D₀.target.pts) (hP1 : P0 + L • e ∈ Set.range D₀.target.pts) (hL : 0 < L)
    (hnorth : ∀ y ∈ D₀.target.carrier, 0 ≤ cross e (y - P0)) (hEW : L34EndW D₀ k m P0 e) (hEE : L34EndE D₀ k m P0 e L) :
    ∃ x y z : ℕ, (x : ℝ) * ((m : ℝ) * k) + (y : ℝ) * ((k : ℝ) ^ 2 - (m : ℝ) ^ 2) + (z : ℝ) * (k : ℝ) ^ 2 = L ∧ k ≤ z :=
  printedL34_counts_of_cases l34Case1 l34Case3 D₀ k m P0 e L hm1 hmk hco hMod hirr hnoγ he hP0 hP1 hL hnorth hEW hEE

end Erdos634.Draft.BRPFW4

#print axioms Erdos634.Draft.BRPFW4.printedL34_counts
#print axioms Erdos634.Draft.BRPFW4.printedL34_counts_of_cases
