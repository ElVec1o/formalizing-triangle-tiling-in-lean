import Mathlib
import Erdos634.Draft.BRPFW4L34c6
import Erdos634.Draft.BRPFOwn4a
import Erdos634.Draft.BRPFW4L34Final

/-!
Credit: Michael Beeson and Rosu (arXiv 2607.23453 v3, Lemma 34), Laczkovich, Bonfioli, Zhang, Paliy, Herdt.
# BRPFOwn4f: the counts form of printed Lemma 34 WITH the end tiles of the side (for the corner-tile argument of Theorem 37)  (NOTE/UNAUDITED)
`SideEnd` and `printedL34_counts_ends`: the counts form of printed Lemma 34 (`BRPFOwn4a.printedL34_counts`) together with the END TILES of the side at both ends (a tile at `U` along `e` whose edge is a letter counted by `x`, `y` or `z`), from `printedL34_counts_ends_of_cases`, `chain_counts_ends`, `letter_end`.  (`printedL34_of_cases` itself lives in `BRPFW4L34c7`; this file does not prove it.)
-/

open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Erdos634.Draft.BRPFW4

open Erdos634.Geometry Erdos634.CertCoord Erdos634.Draft.SideRun Set Erdos634.Draft.SideRunG Erdos634.MarchInduction
  Erdos634.MarchSlots Erdos634.BaseBetaTargetCoord Erdos634.Draft.W2E1 Erdos634.Draft.APrimeSeat1



/-- the end tile of a side: a tile with a vertex at `U` and an edge from `U` along `e` of length `ℓ`, a letter counted by `x`, `y` or `z` -/
def SideEnd {N : ℕ} (D₀ : CongruentDissection N) (k m : ℕ) (U e : Plane) (x y z : ℕ) : Prop :=
  ∃ (t : Fin N) (ℓ : ℝ) (W : Plane), HasV D₀ t U (U + ℓ • e) W ∧
    ((ℓ = (m : ℝ) * k ∧ 1 ≤ x) ∨ (ℓ = (k : ℝ) ^ 2 - (m : ℝ) ^ 2 ∧ 1 ≤ y) ∨ (ℓ = (k : ℝ) ^ 2 ∧ 1 ≤ z))

section chainends
variable {N : ℕ} {D₀ D : CongruentDissection N} {g : Plane ≃ᵢ Plane} {m k : ℕ} {P0 e : Plane} {α β γ L ax ay : ℝ}
  {mm : ℕ} {X : ℕ → ℝ} {tile : ℕ → Fin N} {τ : ℕ → Ty}

theorem chain_counts_eq3 (Ch : ChainG D m k L mm X tile τ) :
    ∃ x y z : ℕ, (x : ℝ) * ((m : ℝ) * k) + (y : ℝ) * ((k : ℝ) ^ 2 - (m : ℝ) ^ 2) + (z : ℝ) * (k : ℝ) ^ 2 = L ∧
      x = ((Finset.range mm).filter (fun i => τ i = Ty.A1 ∨ τ i = Ty.A2)).card ∧
      y = ((Finset.range mm).filter (fun i => τ i = Ty.B1 ∨ τ i = Ty.B2)).card ∧
      z = ((Finset.range mm).filter (fun i => τ i = Ty.C1 ∨ τ i = Ty.C2)).card := by
  refine ⟨((Finset.range mm).filter (fun i => τ i = Ty.A1 ∨ τ i = Ty.A2)).card,
    ((Finset.range mm).filter (fun i => τ i = Ty.B1 ∨ τ i = Ty.B2)).card,
    ((Finset.range mm).filter (fun i => τ i = Ty.C1 ∨ τ i = Ty.C2)).card, ?_, rfl, rfl, rfl⟩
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

theorem letter_end (Ch : ChainG D m k L mm X tile τ) {x y z : ℕ}
    (hx : x = ((Finset.range mm).filter (fun i => τ i = Ty.A1 ∨ τ i = Ty.A2)).card)
    (hy : y = ((Finset.range mm).filter (fun i => τ i = Ty.B1 ∨ τ i = Ty.B2)).card)
    (hz : z = ((Finset.range mm).filter (fun i => τ i = Ty.C1 ∨ τ i = Ty.C2)).card) {j : ℕ} (hj : j < mm) :
    ((τ j).lenG (m : ℝ) (k : ℝ) = (m : ℝ) * k ∧ 1 ≤ x) ∨ ((τ j).lenG (m : ℝ) (k : ℝ) = (k : ℝ) ^ 2 - (m : ℝ) ^ 2 ∧ 1 ≤ y) ∨
      ((τ j).lenG (m : ℝ) (k : ℝ) = (k : ℝ) ^ 2 ∧ 1 ≤ z) := by
  have hmem : ∀ (P : Ty → Prop) [DecidablePred P], P (τ j) → 1 ≤ ((Finset.range mm).filter (fun i => P (τ i))).card := by
    intro P _ hP
    exact Finset.card_pos.mpr ⟨j, by simp [Finset.mem_filter, hj, hP]⟩
  cases h : τ j
  · left; refine ⟨by simp [Ty.lenG], ?_⟩; rw [hx]; exact hmem (fun t => t = Ty.A1 ∨ t = Ty.A2) (by simp [h])
  · left; refine ⟨by simp [Ty.lenG], ?_⟩; rw [hx]; exact hmem (fun t => t = Ty.A1 ∨ t = Ty.A2) (by simp [h])
  · right; left; refine ⟨by simp [Ty.lenG], ?_⟩; rw [hy]; exact hmem (fun t => t = Ty.B1 ∨ t = Ty.B2) (by simp [h])
  · right; left; refine ⟨by simp [Ty.lenG], ?_⟩; rw [hy]; exact hmem (fun t => t = Ty.B1 ∨ t = Ty.B2) (by simp [h])
  · right; right; refine ⟨by simp [Ty.lenG], ?_⟩; rw [hz]; exact hmem (fun t => t = Ty.C1 ∨ t = Ty.C2) (by simp [h])
  · right; right; refine ⟨by simp [Ty.lenG], ?_⟩; rw [hz]; exact hmem (fun t => t = Ty.C1 ∨ t = Ty.C2) (by simp [h])

theorem chain_counts_ends (S : SetupG D m k α β γ L ax ay)
    (hD : ∀ i m', (D.tile i).pts m' = g ((D₀.tile i).pts m'))
    (hgl : ∀ s : ℝ, g (P0 + s • e) = CertCoord.mkPt s 0) (hgc : ∀ z : Plane, (g (P0 + z)) 1 = cross e z)
    (Ch : ChainG D m k L mm X tile τ) {a h : ℕ}
    (hle : a + h ≤ mm) (hC : ∀ i, i < h → τ (a + i) = Ty.C1 ∨ τ (a + i) = Ty.C2) (hk : k ≤ h) :
    ∃ x y z : ℕ, (x : ℝ) * ((m : ℝ) * k) + (y : ℝ) * ((k : ℝ) ^ 2 - (m : ℝ) ^ 2) + (z : ℝ) * (k : ℝ) ^ 2 = L ∧ k ≤ z ∧
      SideEnd D₀ k m P0 e x y z ∧ SideEnd D₀ k m (P0 + L • e) (-e) x y z := by
  obtain ⟨x, y, z, hs, hx, hy, hz⟩ := chain_counts_eq3 Ch
  have hzk : k ≤ z := by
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
  have hm0 := Ch.hm0
  refine ⟨x, y, z, hs, hzk, ?_, ?_⟩
  · obtain ⟨⟨W₀, hV0, -⟩, -, -⟩ := chain_tile_data S hD hgl hgc Ch (j := 0) hm0
    refine ⟨tile 0, (τ 0).lenG (m : ℝ) (k : ℝ), W₀, ?_, letter_end Ch hx hy hz hm0⟩
    rw [Ch.hX0, zero_smul, add_zero, zero_add] at hV0
    exact hV0
  · obtain ⟨⟨W₀, hV0, -⟩, -, -⟩ := chain_tile_data S hD hgl hgc Ch (j := mm - 1) (by omega)
    have hprev := Ch.prev hm0 le_rfl
    rw [hprev, Ch.hXm] at hV0
    refine ⟨tile (mm - 1), (τ (mm - 1)).lenG (m : ℝ) (k : ℝ), W₀, ?_, letter_end Ch hx hy hz (by omega)⟩
    have h1 := hV0.swap
    have e1 : P0 + X (mm - 1) • e = (P0 + L • e) + ((τ (mm - 1)).lenG (m : ℝ) (k : ℝ)) • (-e) := by
      have hX : X (mm - 1) = L - (τ (mm - 1)).lenG (m : ℝ) (k : ℝ) := by
        have := hprev; rw [Ch.hXm] at this; linarith
      rw [hX]; module
    rw [e1] at h1
    exact h1

end chainends

theorem printedL34_counts_ends_of_cases (H1 : L34Case1) (H3 : L34Case3) {N : ℕ} (D₀ : CongruentDissection N) (k m : ℕ) (P0 e : Plane) (L : ℝ)
    (hm1 : 1 ≤ m) (hmk : m < k) (hco : Nat.Coprime m k)
    (hMod : Erdos634.Draft.FDBBaseBetaE1.HasSides D₀.model ((m : ℝ) * k) ((k : ℝ) ^ 2 - (m : ℝ) ^ 2) ((k : ℝ) ^ 2))
    (hirr : ¬ (∃ q : ℚ, alphaT m k = (q : ℝ) * Real.pi))
    (hnoγ : ∀ t (i : Fin 3), (D₀.tile t).pts i ∈ Set.range D₀.target.pts → (D₀.tile t).localAngle ((D₀.tile t).pts i) ≠ gammaT m k)
    (he : ‖e‖ = 1) (hP0 : P0 ∈ Set.range D₀.target.pts) (hP1 : P0 + L • e ∈ Set.range D₀.target.pts) (hL : 0 < L)
    (hnorth : ∀ y ∈ D₀.target.carrier, 0 ≤ cross e (y - P0)) (hEW : L34EndW D₀ k m P0 e) (hEE : L34EndE D₀ k m P0 e L) :
    ∃ x y z : ℕ, (x : ℝ) * ((m : ℝ) * k) + (y : ℝ) * ((k : ℝ) ^ 2 - (m : ℝ) ^ 2) + (z : ℝ) * (k : ℝ) ^ 2 = L ∧ k ≤ z ∧
      SideEnd D₀ k m P0 e x y z ∧ SideEnd D₀ k m (P0 + L • e) (-e) x y z := by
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
  · exact chain_counts_ends S hD hgl hgc Ch hle hC hk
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


theorem printedL34_counts_ends {N : ℕ} (D₀ : CongruentDissection N) (k m : ℕ) (P0 e : Plane) (L : ℝ)
    (hm1 : 1 ≤ m) (hmk : m < k) (hco : Nat.Coprime m k)
    (hMod : Erdos634.Draft.FDBBaseBetaE1.HasSides D₀.model ((m : ℝ) * k) ((k : ℝ) ^ 2 - (m : ℝ) ^ 2) ((k : ℝ) ^ 2))
    (hirr : ¬ (∃ q : ℚ, alphaT m k = (q : ℝ) * Real.pi))
    (hnoγ : ∀ t (i : Fin 3), (D₀.tile t).pts i ∈ Set.range D₀.target.pts → (D₀.tile t).localAngle ((D₀.tile t).pts i) ≠ gammaT m k)
    (he : ‖e‖ = 1) (hP0 : P0 ∈ Set.range D₀.target.pts) (hP1 : P0 + L • e ∈ Set.range D₀.target.pts) (hL : 0 < L)
    (hnorth : ∀ y ∈ D₀.target.carrier, 0 ≤ cross e (y - P0)) (hEW : L34EndW D₀ k m P0 e) (hEE : L34EndE D₀ k m P0 e L) :
    ∃ x y z : ℕ, (x : ℝ) * ((m : ℝ) * k) + (y : ℝ) * ((k : ℝ) ^ 2 - (m : ℝ) ^ 2) + (z : ℝ) * (k : ℝ) ^ 2 = L ∧ k ≤ z ∧
      SideEnd D₀ k m P0 e x y z ∧ SideEnd D₀ k m (P0 + L • e) (-e) x y z :=
  printedL34_counts_ends_of_cases l34Case1 l34Case3 D₀ k m P0 e L hm1 hmk hco hMod hirr hnoγ he hP0 hP1 hL hnorth hEW hEE

end Erdos634.Draft.BRPFW4

#print axioms Erdos634.Draft.BRPFW4.printedL34_counts_ends
