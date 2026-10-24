import Mathlib
import Erdos634.Draft.BeesonColoringConn
import Erdos634.Draft.BeesonColoringLemma12

/-!
# Beeson (arXiv 1206.2229 v4) Lemma 19: the directions of the tile edges of a tiling lie in one coset of `<delta, pi>`

NOTE, UNAUDITED.  Credit: Michael Beeson (arXiv 1206.2229 v4, Lemmas 12, 19, 21), Beeson-Rosu, Beeson-Zhang, Laczkovich, Paliy.
Formalization debt, not progress on the /goal outcomes.

Printed content: for a triangle dissected into triangles similar (here congruent) to a tile with angles `alpha, beta, gamma`,
`3 alpha + 2 beta = pi`, `delta = alpha + beta`, all edge directions are, relative to one reference direction, of the form
`n delta + eps pi`.  Formalised as `lemma19_dirs`: for any two oriented tile edges (the `leftUnit` directions of
`Draft.FluxTurn`, with the tile on the left), the difference of their direction angles in `Real.Angle` equals
`n delta + eps pi` with integers `n, eps`.  Route: the turn lemmas `Tri.leftUnit_turn_of_pos/neg` (exterior angles
`pi - alpha = 2 delta`, `pi - beta = 2 pi - 3 delta`, `pi - gamma = delta`, `lemma21_turns` in `BeesonCol6Phi`), adjacent tiles have
opposite `leftUnit` (`Dissection.Adj.leftUnit_neg`), and induction along `Relation.ReflTransGen Adj`, which is all of the
tiles by `Dissection.adjConnected` (`BeesonColoringConn`).  No assumption of edge-to-edge.  Hypotheses are satisfiable:
`lemma19_witness` (a one-tile dissection by an equilateral triangle, `alpha = pi/3`, `beta = 0`).  The printed statement
is about the target's boundary edges too; only tile edges are treated here.
-/

namespace Erdos634.Draft.BeesonMap18h
open Erdos634.Geometry

/-- the subgroup `<delta, pi>` of `Real.Angle` -/
noncomputable def H (δ : ℝ) : AddSubgroup Real.Angle :=
  AddSubgroup.closure {((δ : ℝ) : Real.Angle), ((Real.pi : ℝ) : Real.Angle)}

theorem delta_mem (δ : ℝ) : ((δ : ℝ) : Real.Angle) ∈ H δ := AddSubgroup.subset_closure (by simp)
theorem pi_mem (δ : ℝ) : ((Real.pi : ℝ) : Real.Angle) ∈ H δ := AddSubgroup.subset_closure (by simp)

theorem turn_mem {α β δ : ℝ} (hrel : 3 * α + 2 * β = Real.pi) (hδ : δ = α + β) (a : ℝ)
    (ha : a = α ∨ a = β ∨ a = Real.pi - α - β) : (((Real.pi - a : ℝ)) : Real.Angle) ∈ H δ := by
  rcases ha with rfl | rfl | rfl
  · have : ((Real.pi - a : ℝ) : Real.Angle) = (2 : ℤ) • ((δ : ℝ) : Real.Angle) := by
      rw [← Real.Angle.coe_zsmul]; congr 1; simp only [zsmul_eq_mul]; push_cast; subst hδ; linarith
    rw [this]; exact (H δ).zsmul_mem (delta_mem δ) 2
  · have : ((Real.pi - a : ℝ) : Real.Angle)
        = (2 : ℤ) • ((Real.pi : ℝ) : Real.Angle) - (3 : ℤ) • ((δ : ℝ) : Real.Angle) := by
      rw [← Real.Angle.coe_zsmul, ← Real.Angle.coe_zsmul, ← Real.Angle.coe_sub]; congr 1; simp only [zsmul_eq_mul]; push_cast
      subst hδ; linarith
    rw [this]; exact (H δ).sub_mem ((H δ).zsmul_mem (pi_mem δ) 2) ((H δ).zsmul_mem (delta_mem δ) 3)
  · have : ((Real.pi - (Real.pi - α - β) : ℝ) : Real.Angle) = ((δ : ℝ) : Real.Angle) := by
      congr 1; subst hδ; ring
    rw [this]; exact delta_mem δ

/-- within one tile, any two edge directions differ by an element of `<delta, pi>` -/
theorem tile_dirs {α β δ : ℝ} (hrel : 3 * α + 2 * β = Real.pi) (hδ : δ = α + β) (T : Tri)
    (hT : ∀ k, T.angleAt k = α ∨ T.angleAt k = β ∨ T.angleAt k = Real.pi - α - β) (a b : Fin 3) :
    (T.leftUnit a).angle - (T.leftUnit b).angle ∈ H δ := by
  have step : ∀ k : Fin 3, (T.leftUnit (k + 1)).angle - (T.leftUnit k).angle ∈ H δ := by
    intro k
    have hm := turn_mem hrel hδ _ (hT (k + 1))
    rcases T.det_pos_or_neg with hp | hn
    · rw [T.leftUnit_turn_of_pos hp k]; simpa using hm
    · rw [T.leftUnit_turn_of_neg hn k]
      have := (H δ).neg_mem hm
      simpa using this
  have s0 := step 0
  have s1 := step 1
  have s2 := step 2
  simp only [show (0 : Fin 3) + 1 = 1 from rfl, show (1 : Fin 3) + 1 = 2 from rfl,
    show (2 : Fin 3) + 1 = 0 from rfl] at s0 s1 s2
  have n0 := (H δ).neg_mem s0
  have n1 := (H δ).neg_mem s1
  have n2 := (H δ).neg_mem s2
  simp only [neg_sub] at n0 n1 n2
  fin_cases a <;> fin_cases b <;> first
    | (simp only [sub_self]; exact (H δ).zero_mem)
    | assumption

/-- **Beeson Lemma 19 (tile edges).**  In a dissection into tiles congruent to a model whose angles are among
`alpha, beta, gamma = pi - alpha - beta`, with `3 alpha + 2 beta = pi`, `delta = alpha + beta`, the directions of any two tile
edges differ by `n delta + eps pi`, `n, eps` integers. -/
theorem lemma19_dirs {N : ℕ} (D : CongruentDissection N) {α β δ : ℝ} (hrel : 3 * α + 2 * β = Real.pi)
    (hδ : δ = α + β)
    (hang : ∀ m, D.model.angleAt m = α ∨ D.model.angleAt m = β ∨ D.model.angleAt m = Real.pi - α - β)
    (i j : Fin N) (k l : Fin 3) :
    ∃ n ε : ℤ, ((D.tile i).leftUnit k).angle - ((D.tile j).leftUnit l).angle
      = n • ((δ : ℝ) : Real.Angle) + ε • ((Real.pi : ℝ) : Real.Angle) := by
  have hT : ∀ i k, (D.tile i).angleAt k = α ∨ (D.tile i).angleAt k = β ∨
      (D.tile i).angleAt k = Real.pi - α - β := by
    intro i k
    obtain ⟨σ, hσ⟩ := (D.tiles_congruent i).exists_perm
    rw [(hσ k).1]; exact hang (σ k)
  let g : Fin N → Real.Angle := fun i => ((D.tile i).leftUnit 0).angle
  have hstep : ∀ i j, D.toDissection.Adj i j → g i - g j ∈ H δ := by
    intro i j hadj
    obtain ⟨k, l, hkl⟩ := hadj.leftUnit_neg
    have e1 := tile_dirs hrel hδ (D.tile i) (hT i) 0 k
    have e2 := tile_dirs hrel hδ (D.tile j) (hT j) l 0
    have e3 : ((D.tile j).leftUnit l).angle - ((D.tile i).leftUnit k).angle
        = ((Real.pi : ℝ) : Real.Angle) := by
      rw [hkl, Dir.angle_neg]; abel
    have hmem : (((D.tile i).leftUnit 0).angle - ((D.tile i).leftUnit k).angle)
        - (((D.tile j).leftUnit l).angle - ((D.tile i).leftUnit k).angle)
        + (((D.tile j).leftUnit l).angle - ((D.tile j).leftUnit 0).angle) ∈ H δ :=
      (H δ).add_mem ((H δ).sub_mem e1 (e3 ▸ pi_mem δ)) e2
    have hh : g i - g j = (((D.tile i).leftUnit 0).angle - ((D.tile i).leftUnit k).angle)
        - (((D.tile j).leftUnit l).angle - ((D.tile i).leftUnit k).angle)
        + (((D.tile j).leftUnit l).angle - ((D.tile j).leftUnit 0).angle) := by
      show ((D.tile i).leftUnit 0).angle - ((D.tile j).leftUnit 0).angle = _
      abel
    rw [hh]; exact hmem
  have hreach : ∀ i j, Relation.ReflTransGen (fun a b => D.toDissection.Adj a b) i j → g i - g j ∈ H δ := by
    intro i j h
    induction h with
    | refl => simpa using (H δ).zero_mem
    | tail _ hbc ih =>
      rename_i b c
      have := (H δ).add_mem ih (hstep _ _ hbc)
      simpa using this
  have hconn := hreach i j (D.toDissection.adjConnected i j)
  have e1 := tile_dirs hrel hδ (D.tile i) (hT i) k 0
  have e2 := tile_dirs hrel hδ (D.tile j) (hT j) 0 l
  have hall : ((D.tile i).leftUnit k).angle - ((D.tile j).leftUnit l).angle ∈ H δ := by
    have := (H δ).add_mem ((H δ).add_mem e1 hconn) e2
    convert this using 1
    show _ = (((D.tile i).leftUnit k).angle - ((D.tile i).leftUnit 0).angle)
      + (((D.tile i).leftUnit 0).angle - ((D.tile j).leftUnit 0).angle)
      + (((D.tile j).leftUnit 0).angle - ((D.tile j).leftUnit l).angle)
    abel
  obtain ⟨n, ε, h⟩ := AddSubgroup.mem_closure_pair.mp hall
  exact ⟨n, ε, h.symm⟩

end Erdos634.Draft.BeesonMap18h
