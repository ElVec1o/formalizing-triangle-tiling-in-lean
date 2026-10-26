import Mathlib
import Erdos634.Draft.BRPFW4Sec3
import Erdos634.Draft.BRPFW4Case1P

/-!
Credit: Michael Beeson and Rosu (Lemma 34, Case 3: the sector `alpha + 2 beta` is filled by three tiles), Laczkovich, Bonfioli, Zhang, Paliy, Herdt.
# BRPF W4 S6: counting the tiles of a sector by angle value  (NOTE/UNAUDITED)
-/

open scoped Classical

namespace Erdos634.Draft.BRPFW4

open Erdos634.Geometry Erdos634.CertCoord Erdos634.Draft.SideRun Set Erdos634.Draft.SideRunG Erdos634.MarchInduction
  Erdos634.MarchSlots Erdos634.BaseBetaTargetCoord

theorem count_values {ι : Type*} (T : Finset ι) (g : ι → ℝ) {A B C : ℝ} (hA : A ≠ 0) (hB : B ≠ 0) (hC : C ≠ 0)
    (hAB : A ≠ B) (hAC : A ≠ C) (hBC : B ≠ C) (h : ∀ e ∈ T, g e = 0 ∨ g e = A ∨ g e = B ∨ g e = C) :
    ∑ e ∈ T, g e = ((T.filter (fun e => g e = A)).card : ℝ) * A + ((T.filter (fun e => g e = B)).card : ℝ) * B +
      ((T.filter (fun e => g e = C)).card : ℝ) * C := by
  have key : ∀ V : ℝ, ∑ e ∈ T, (if g e = V then V else 0) = ((T.filter (fun e => g e = V)).card : ℝ) * V := by
    intro V
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hpt : ∀ e ∈ T, g e = (if g e = A then A else 0) + (if g e = B then B else 0) + (if g e = C then C else 0) := by
    intro e he
    rcases h e he with h0 | h1 | h2 | h3
    · rw [h0]; simp [Ne.symm hA, Ne.symm hB, Ne.symm hC]
    · rw [h1]; simp [hAB, hAC]
    · rw [h2]; simp [Ne.symm hAB, hBC]
    · rw [h3]; simp [Ne.symm hAC, Ne.symm hBC]
  rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_add_distrib, key, key, key]

variable {N : ℕ} {D : CongruentDissection N} {e f : ℕ} {α β γ L ax ay : ℝ}

/-- **The sector `alpha + 2 beta`** (Lemma 34, Case 3): at a frontier non-vertex point where two distinct tiles show `alpha`, the other tiles with a nonzero angle are exactly three,
with angles `alpha, beta, beta`. -/
theorem sector_three (S : SetupG D e f α β γ L ax ay) {P : Plane}
    (hp : P ∈ frontier D.target.carrier) (hv : P ∉ Set.range D.target.pts) {tE tW : Fin N} (hne : tE ≠ tW)
    (hE : (D.tile tE).localAngle P = α) (hW : (D.tile tW).localAngle P = α) :
    ∃ G1 G2 G3 : Fin N, G1 ≠ G2 ∧ G1 ≠ G3 ∧ G2 ≠ G3 ∧ G1 ≠ tE ∧ G1 ≠ tW ∧ G2 ≠ tE ∧ G2 ≠ tW ∧ G3 ≠ tE ∧ G3 ≠ tW ∧
      (D.tile G1).localAngle P = α ∧ (D.tile G2).localAngle P = β ∧ (D.tile G3).localAngle P = β ∧
      ∀ i : Fin N, i ≠ tE → i ≠ tW → i ≠ G1 → i ≠ G2 → i ≠ G3 → (D.tile i).localAngle P = 0 := by
  have hrel := S.hA.hrel
  have hγdef := S.hA.hγdef
  have hαpos := S.hA.hα
  have hβpos := S.hA.hβ
  have htot := Erdos634.PinPlumbing.pin_angle_sum D.toDissection hp hv
  set S0 : Finset (Fin N) := {tE, tW} with hS0
  have hs0 : ∑ i ∈ S0, (D.tile i).localAngle P = 2 * α := by
    rw [hS0, Finset.sum_pair hne, hE, hW]; ring
  set Tc : Finset (Fin N) := Finset.univ \ S0 with hTc
  have hsumT : ∑ i ∈ Tc, (D.tile i).localAngle P = α + 2 * β := by
    have := Finset.sum_sdiff (Finset.subset_univ S0) (f := fun i => (D.tile i).localAngle P)
    simp only at this
    rw [htot, hs0] at this
    linarith
  have hnn : ∀ i, 0 ≤ (D.tile i).localAngle P := fun i => (D.tile i).localAngle_nonneg P
  have hcases : ∀ i ∈ Tc, (D.tile i).localAngle P = 0 ∨ (D.tile i).localAngle P = α ∨ (D.tile i).localAngle P = β ∨
      (D.tile i).localAngle P = γ := by
    intro i hi
    have hle := Finset.single_le_sum (fun m _ => hnn m) hi
    exact local_cases D.toDissection D.model (fun j => (D.tiles_congruent j).symm) S.hM.hα' S.hM.hβ' S.hM.hγ' P i
      (by rw [hsumT] at hle; linarith [Real.pi_pos])
  have hγpos : 0 < γ := by rw [hγdef]; linarith
  have hcount := count_values Tc (fun i => (D.tile i).localAngle P) hαpos.ne' hβpos.ne' hγpos.ne' S.hA.hαβ
    (alpha_ne_gamma S) (beta_ne_gamma S) hcases
  rw [hsumT] at hcount
  have hX := (atoms_sector hrel hγdef S.hA.hirr (Tc.filter (fun i => (D.tile i).localAngle P = α)).card
    (Tc.filter (fun i => (D.tile i).localAngle P = β)).card (Tc.filter (fun i => (D.tile i).localAngle P = γ)).card).2.2.2
    hcount.symm
  obtain ⟨hX1, hY2, hZ0⟩ := hX
  obtain ⟨G1, hG1⟩ := Finset.card_eq_one.mp hX1
  obtain ⟨G2, G3, h23, hG23⟩ := Finset.card_eq_two.mp hY2
  have m1 : G1 ∈ Tc.filter (fun i => (D.tile i).localAngle P = α) := by rw [hG1]; simp
  have m2 : G2 ∈ Tc.filter (fun i => (D.tile i).localAngle P = β) := by rw [hG23]; simp
  have m3 : G3 ∈ Tc.filter (fun i => (D.tile i).localAngle P = β) := by rw [hG23]; simp
  rw [Finset.mem_filter] at m1 m2 m3
  have notS : ∀ i ∈ Tc, i ≠ tE ∧ i ≠ tW := by
    intro i hi
    have : i ∉ S0 := (Finset.mem_sdiff.mp hi).2
    simp [hS0] at this
    exact this
  have hαβ := S.hA.hαβ
  refine ⟨G1, G2, G3, ?_, ?_, h23, (notS _ m1.1).1, (notS _ m1.1).2, (notS _ m2.1).1, (notS _ m2.1).2,
    (notS _ m3.1).1, (notS _ m3.1).2, m1.2, m2.2, m3.2, ?_⟩
  · intro h; rw [← h] at m2; exact hαβ (m1.2.symm.trans m2.2)
  · intro h; rw [← h] at m3; exact hαβ (m1.2.symm.trans m3.2)
  · intro i h1 h2 h3 h4 h5
    by_contra hne0
    have hiT : i ∈ Tc := by simp [hTc, hS0, h1, h2]
    rcases hcases i hiT with h0 | hα' | hβ' | hγ'
    · exact hne0 h0
    · have : i ∈ Tc.filter (fun i => (D.tile i).localAngle P = α) := by simp [hiT, hα']
      rw [hG1] at this; simp at this; exact h3 this
    · have : i ∈ Tc.filter (fun i => (D.tile i).localAngle P = β) := by simp [hiT, hβ']
      rw [hG23] at this; simp at this
      rcases this with h | h
      · exact h4 h
      · exact h5 h
    · have : i ∈ Tc.filter (fun i => (D.tile i).localAngle P = γ) := by simp [hiT, hγ']
      rw [Finset.card_eq_zero.mp hZ0] at this; simp at this

/-- a tile with a nonzero angle `< pi` at `P` has `P` as a vertex -/
theorem vertex_of_angle {i : Fin N} {P : Plane} (h0 : (D.tile i).localAngle P ≠ 0) (hlt : (D.tile i).localAngle P < Real.pi) :
    ∃ k : Fin 3, (D.tile i).pts k = P := by
  rcases Erdos634.PinPlumbing.localAngle_cases (D.tile i) P with ⟨j, hj, -⟩ | h | h | h
  · exact ⟨j, hj.symm⟩
  · exfalso; rw [h] at hlt; linarith [Real.pi_pos]
  · exfalso; rw [h] at hlt; exact lt_irrefl _ hlt
  · exact absurd h h0

theorem wedge_edges (T : Erdos634.Geometry.Tri) (k : Fin 3) (hy : ∀ j, 0 ≤ (T.pts j) 1) (hP : (T.pts k) 1 = 0) :
    ∃ lo hi : ℝ, lo < hi ∧ hi - lo = cornerAngle (T.pts (k + 1)) (T.pts k) (T.pts (k + 2)) ∧ 0 ≤ lo ∧ hi ≤ Real.pi ∧
      (∃ jl jh : Fin 3, jl ≠ k ∧ jh ≠ k ∧ jl ≠ jh ∧ pol (T.pts jl - T.pts k) = lo ∧ pol (T.pts jh - T.pts k) = hi) ∧
      ∀ φ : ℝ, 0 < φ → φ < Real.pi →
        ((0 < ((T.basis.coord (k + 1)).linear (mkPt (Real.cos φ) (Real.sin φ))) ∧
          0 < ((T.basis.coord (k + 2)).linear (mkPt (Real.cos φ) (Real.sin φ)))) ↔ (lo < φ ∧ φ < hi)) := by
  obtain ⟨lo, hi, h1, h2, h3, h4, h5, h6⟩ := wedge_iff T k hy hP
  have n1 : ∀ k : Fin 3, k + 1 ≠ k := by decide
  have n2 : ∀ k : Fin 3, k + 2 ≠ k := by decide
  have n3 : ∀ k : Fin 3, k + 1 ≠ k + 2 := by decide
  refine ⟨lo, hi, h1, h2, h3, h4, ?_, h6⟩
  rcases h5 with ⟨c1, c2⟩ | ⟨c1, c2⟩
  · exact ⟨k + 1, k + 2, n1 k, n2 k, n3 k, c1, c2⟩
  · exact ⟨k + 2, k + 1, n2 k, n1 k, (n3 k).symm, c2, c1⟩

theorem wedge_disj (D : Dissection N) {i j : Fin N} (hij : i ≠ j) {ki kj : Fin 3} {P : Plane}
    (hki : (D.tile i).pts ki = P) (hkj : (D.tile j).pts kj = P) {lo1 hi1 lo2 hi2 : ℝ}
    (h01 : 0 ≤ lo1) (hπ1 : hi1 ≤ Real.pi) (h02 : 0 ≤ lo2) (hπ2 : hi2 ≤ Real.pi) (hlt1 : lo1 < hi1) (hlt2 : lo2 < hi2)
    (hf1 : ∀ φ : ℝ, 0 < φ → φ < Real.pi →
      ((0 < (((D.tile i).basis.coord (ki + 1)).linear (mkPt (Real.cos φ) (Real.sin φ))) ∧
        0 < (((D.tile i).basis.coord (ki + 2)).linear (mkPt (Real.cos φ) (Real.sin φ)))) ↔ (lo1 < φ ∧ φ < hi1)))
    (hf2 : ∀ φ : ℝ, 0 < φ → φ < Real.pi →
      ((0 < (((D.tile j).basis.coord (kj + 1)).linear (mkPt (Real.cos φ) (Real.sin φ))) ∧
        0 < (((D.tile j).basis.coord (kj + 2)).linear (mkPt (Real.cos φ) (Real.sin φ)))) ↔ (lo2 < φ ∧ φ < hi2))) :
    hi1 ≤ lo2 ∨ hi2 ≤ lo1 := by
  refine disj_of_no_common ?_ hlt1 hlt2
  rintro ⟨φ, a, b, c, d⟩
  have h0 : 0 < φ := by linarith
  have hπ : φ < Real.pi := by linarith
  have g1 := (hf1 φ h0 hπ).mpr ⟨a, b⟩
  have g2 := (hf2 φ h0 hπ).mpr ⟨c, d⟩
  exact Erdos634.MarchOverlap.Dissection.wedge_disjoint_at_vertex D hij (by rw [hki, hkj]) _ ⟨g1.1, g1.2, g2.1, g2.2⟩

set_option maxHeartbeats 3000000 in
/-- **The outer tiles of the sector `alpha + 2 beta`** (Lemma 34, Case 3): at the interior point `x` of the side, with `Delta_{x,0}` a tile and a tile `tW` with its `alpha` angle at its right end `x`, either the tile
next to the ray along the `b` edge of `Delta_{x,0}` has `beta` there (east case, polar data of its two edges at `x`), or the tile next to the ray along the `b` edge of `tW` does (west case). -/
theorem sector_outer (S : SetupG D e f α β γ L ax ay) {x : ℝ} (hx0 : 0 < x) (hxL : x < L)
    (hA : UTG D (e : ℝ) (f : ℝ) 1 x 0 0)
    (hW : ∃ (tW : Fin N) (kW mW : Fin 3), kW ≠ mW ∧ (D.tile tW).pts kW = mkPt x 0 ∧
      (D.tile tW).pts mW = mkPt (x - (f : ℝ) ^ 2) 0 ∧ (D.tile tW).localAngle (mkPt x 0) = α) :
    (∃ (G : Fin N) (kk jG jG' : Fin 3), jG ≠ kk ∧ jG' ≠ kk ∧ jG ≠ jG' ∧ (D.tile G).pts kk = mkPt x 0 ∧
      pol ((D.tile G).pts jG - mkPt x 0) = α ∧ α < pol ((D.tile G).pts jG' - mkPt x 0) ∧
      (D.tile G).localAngle (mkPt x 0) = β) ∨
    (∃ (G : Fin N) (kk jG jG' : Fin 3), jG ≠ kk ∧ jG' ≠ kk ∧ jG ≠ jG' ∧ (D.tile G).pts kk = mkPt x 0 ∧
      pol ((D.tile G).pts jG - mkPt x 0) = Real.pi - α ∧ pol ((D.tile G).pts jG' - mkPt x 0) < Real.pi - α ∧
      (D.tile G).localAngle (mkPt x 0) = β) := by
  have hu := S.e0
  have huv := S.hef'
  have hεε : (1 : ℝ) ^ 2 = 1 := by norm_num
  have hrel := S.hA.hrel
  have hαpos := S.hA.hα
  have hβpos := S.hA.hβ
  have hγdef := S.hA.hγdef
  have hh := hhG_pos hu huv
  have hc : (0 : ℝ) < (f : ℝ) ^ 2 := S.c_pos
  obtain ⟨hp, hv⟩ := S.base_frontier hx0 hxL
  have hP0 : lpG (e : ℝ) (f : ℝ) 1 x 0 0 = mkPt x 0 := lpG_zero _ _ _ _
  have hP1 : (mkPt x 0 : Plane) 1 = 0 := by simp
  have hyall : ∀ (i : Fin N) (j : Fin 3), 0 ≤ ((D.tile i).pts j) 1 := fun i j => (S.pts_mem i j).1
  have hαπ : α < Real.pi := by linarith
  have hβπ : β < Real.pi := by linarith
  obtain ⟨tE, hAV⟩ := hA
  obtain ⟨tW, kW, mW, hkmW, hkW, hmW, hWang⟩ := hW
  have aE : (D.tile tE).localAngle (mkPt x 0) = α := by rw [← hP0]; exact (U_anglesG S hεε hAV).1
  have hB' : lpG (e : ℝ) (f : ℝ) 1 x (0 + 1) 0 = mkPt (x + (f : ℝ) ^ 2) 0 := by
    rw [base_lp]; exact mkPt_congr (by ring) rfl
  have hne : tE ≠ tW := by
    intro h
    have := tile_ne_of_vertex (t' := tW) (t := tE) hAV (P := mkPt (x - (f : ℝ) ^ 2) 0) ?_ ?_ ?_ ⟨mW, hmW⟩
    · exact this h.symm
    · rw [hP0]; intro h'; have := (mkPt_inj h').1; linarith
    · rw [hB']; intro h'; have := (mkPt_inj h').1; linarith
    · intro h'
      have := congrArg (fun p : Plane => p 1) h'
      simp only [mkPt_one, lpG_snd] at this
      nlinarith
  obtain ⟨G1, G2, G3, h12, h13, h23, g1E, g1W, g2E, g2W, g3E, g3W, a1, a2, a3, hzero⟩ :=
    sector_three S hp hv hne aE hWang
  -- wedge data of a tile with a vertex at `P`
  have Wd : ∀ (G : Fin N) (k : Fin 3), (D.tile G).pts k = mkPt x 0 → ∃ lo hi : ℝ, lo < hi ∧
      hi - lo = (D.tile G).localAngle (mkPt x 0) ∧ 0 ≤ lo ∧ hi ≤ Real.pi ∧
      (∃ jl jh : Fin 3, jl ≠ k ∧ jh ≠ k ∧ jl ≠ jh ∧ pol ((D.tile G).pts jl - mkPt x 0) = lo ∧
        pol ((D.tile G).pts jh - mkPt x 0) = hi) ∧
      ∀ φ : ℝ, 0 < φ → φ < Real.pi →
        ((0 < (((D.tile G).basis.coord (k + 1)).linear (mkPt (Real.cos φ) (Real.sin φ))) ∧
          0 < (((D.tile G).basis.coord (k + 2)).linear (mkPt (Real.cos φ) (Real.sin φ)))) ↔ (lo < φ ∧ φ < hi)) := by
    intro G k hk
    obtain ⟨lo, hi, h1, h2, h3, h4, ⟨jl, jh, c1, c2, c3, c4, c5⟩, h6⟩ := wedge_edges (D.tile G) k (hyall G) (by rw [hk]; exact hP1)
    refine ⟨lo, hi, h1, ?_, h3, h4, ⟨jl, jh, c1, c2, c3, ?_, ?_⟩, h6⟩
    · rw [h2, ← Tri.localAngle_vertex, hk]
    · rw [← hk]; exact c4
    · rw [← hk]; exact c5
  have hcov3 : ∀ a b c d : Fin 3, a ≠ b → a ≠ c → b ≠ c → d ≠ a → d = b ∨ d = c := by decide
  -- the wedge of `Delta_{x,0}` is `(0, alpha)`
  obtain ⟨kA, mA, jA, hkmA, hkjA, hmjA, hkA, hmA, hjA⟩ := hAV
  have hkA' : (D.tile tE).pts kA = mkPt x 0 := by rw [hkA, hP0]
  obtain ⟨loE, hiE, hltE, hwE, h0E, hπE, ⟨jlE, jhE, cE1, cE2, cE3, pE1, pE2⟩, hfE⟩ := Wd tE kA hkA'
  have hloE : loE = 0 := by
    have hz : pol ((D.tile tE).pts mA - mkPt x 0) = 0 := by
      rw [hmA, hB']
      have : (mkPt (x + (f : ℝ) ^ 2) 0 : Plane) - mkPt x 0 = mkPt ((f : ℝ) ^ 2) 0 := by
        refine plane_ext ?_ ?_ <;> simp
      rw [this]; exact pol_edge_zero (by simp) (by simp; exact hc)
    rcases hcov3 kA jlE jhE mA cE1.symm cE2.symm cE3 hkmA.symm with h | h
    · rw [h] at hz; linarith
    · rw [h] at hz; linarith
  have hhiE : hiE = α := by rw [aE] at hwE; linarith
  -- the wedge of `tW` is `(pi - alpha, pi)`
  obtain ⟨loW, hiW, hltW, hwW, h0W, hπW, ⟨jlW, jhW, cW1, cW2, cW3, pW1, pW2⟩, hfW⟩ := Wd tW kW hkW
  have hhiW : hiW = Real.pi := by
    have hz : pol ((D.tile tW).pts mW - mkPt x 0) = Real.pi := by
      rw [hmW]
      have : (mkPt (x - (f : ℝ) ^ 2) 0 : Plane) - mkPt x 0 = mkPt (-((f : ℝ) ^ 2)) 0 := by
        refine plane_ext ?_ ?_ <;> simp
      rw [this]; exact pol_edge_pi (by simp) (by simp; exact hc)
    rcases hcov3 kW jlW jhW mW cW1.symm cW2.symm cW3 hkmW.symm with h | h
    · rw [h] at hz; linarith
    · rw [h] at hz; linarith
  have hloW : loW = Real.pi - α := by rw [hWang] at hwW; linarith
  -- the three tiles
  have hk1 := vertex_of_angle (D := D) (P := mkPt x 0) (i := G1) (by rw [a1]; exact hαpos.ne') (by rw [a1]; exact hαπ)
  have hk2 := vertex_of_angle (D := D) (P := mkPt x 0) (i := G2) (by rw [a2]; exact hβpos.ne') (by rw [a2]; exact hβπ)
  have hk3 := vertex_of_angle (D := D) (P := mkPt x 0) (i := G3) (by rw [a3]; exact hβpos.ne') (by rw [a3]; exact hβπ)
  obtain ⟨k1, hk1⟩ := hk1
  obtain ⟨k2, hk2⟩ := hk2
  obtain ⟨k3, hk3⟩ := hk3
  obtain ⟨l1, u1, hl1, hw1, h01, hπ1, ⟨jl1, jh1, ee11, ee12, ee13, q11, q12⟩, hf1⟩ := Wd G1 k1 hk1
  obtain ⟨l2, u2, hl2, hw2, h02, hπ2, ⟨jl2, jh2, ee21, ee22, ee23, q21, q22⟩, hf2⟩ := Wd G2 k2 hk2
  obtain ⟨l3, u3, hl3, hw3, h03, hπ3, ⟨jl3, jh3, ee31, ee32, ee33, q31, q32⟩, hf3⟩ := Wd G3 k3 hk3
  rw [a1] at hw1; rw [a2] at hw2; rw [a3] at hw3
  -- disjointness
  have dEG : ∀ (G : Fin N) (k : Fin 3) (hk : (D.tile G).pts k = mkPt x 0) (lo hi : ℝ) (h0 : 0 ≤ lo) (hπ : hi ≤ Real.pi) (hlt : lo < hi)
      (hf : ∀ φ : ℝ, 0 < φ → φ < Real.pi →
        ((0 < (((D.tile G).basis.coord (k + 1)).linear (mkPt (Real.cos φ) (Real.sin φ))) ∧
          0 < (((D.tile G).basis.coord (k + 2)).linear (mkPt (Real.cos φ) (Real.sin φ)))) ↔ (lo < φ ∧ φ < hi))),
      G ≠ tE → G ≠ tW → α ≤ lo ∧ hi ≤ Real.pi - α := by
    intro G k hk lo hi h0 hπ hlt hf hGE hGW
    have d1 := wedge_disj D.toDissection (Ne.symm hGE) hkA' hk h0E hπE h0 hπ hltE hlt hfE hf
    have d2 := wedge_disj D.toDissection hGW hk hkW h0 hπ h0W hπW hlt hltW hf hfW
    constructor
    · rcases d1 with h | h <;> linarith
    · rcases d2 with h | h <;> linarith
  obtain ⟨b1l, b1h⟩ := dEG G1 k1 hk1 l1 u1 h01 hπ1 hl1 hf1 g1E g1W
  obtain ⟨b2l, b2h⟩ := dEG G2 k2 hk2 l2 u2 h02 hπ2 hl2 hf2 g2E g2W
  obtain ⟨b3l, b3h⟩ := dEG G3 k3 hk3 l3 u3 h03 hπ3 hl3 hf3 g3E g3W
  have d12 := wedge_disj D.toDissection h12 hk1 hk2 h01 hπ1 h02 hπ2 hl1 hl2 hf1 hf2
  have d13 := wedge_disj D.toDissection h13 hk1 hk3 h01 hπ1 h03 hπ3 hl1 hl3 hf1 hf3
  have d23 := wedge_disj D.toDissection h23 hk2 hk3 h02 hπ2 h03 hπ3 hl2 hl3 hf2 hf3
  obtain ⟨hlo, hhi⟩ := three_core b1l b2l b3l b1h b2h b3h hl1 hl2 hl3 d12 d13 d23 (by linarith)
  -- the outer tiles
  rcases hlo with h | h | h
  · -- the eastmost tile is `G1` (alpha): look at the westmost
    rcases hhi with h' | h' | h'
    · exfalso; linarith
    · exact Or.inr ⟨G2, k2, jh2, jl2, ee22, ee21, ee23.symm, hk2, by rw [q22, h'], by rw [q21]; linarith, a2⟩
    · exact Or.inr ⟨G3, k3, jh3, jl3, ee32, ee31, ee33.symm, hk3, by rw [q32, h'], by rw [q31]; linarith, a3⟩
  · exact Or.inl ⟨G2, k2, jl2, jh2, ee21, ee22, ee23, hk2, by rw [q21, h], by rw [q22]; linarith, a2⟩
  · exact Or.inl ⟨G3, k3, jl3, jh3, ee31, ee32, ee33, hk3, by rw [q31, h], by rw [q32]; linarith, a3⟩

end Erdos634.Draft.BRPFW4
