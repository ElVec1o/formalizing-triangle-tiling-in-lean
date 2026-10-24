import Mathlib
import Erdos634.Draft.BeesonMap18h
import Erdos634.Draft.BeesonMap18hWit

/-!
# Beeson (arXiv 1206.2229 v4) Lemma 19 for SIMILAR tiles: no congruence, only the angle hypothesis on every tile

NOTE, UNAUDITED.  Credit: Michael Beeson (arXiv 1206.2229 v4, Lemmas 12, 19, 21), Beeson-Rosu, Beeson-Zhang, Zhang,
Laczkovich, Paliy.  Formalization debt, not progress on the /goal outcomes.

`lemma19_dirs_sim`: for ANY `Dissection N` (tiles arbitrary triangles, no congruence, no edge-to-edge) all of whose tiles have
angles among `alpha, beta, pi - alpha - beta` (with `3 alpha + 2 beta = pi`, `delta = alpha + beta`), any two tile edge
directions differ by `n delta + eps pi`.  This is exactly the printed Lemma 19 hypothesis for similar tiles (tiles of
different sizes allowed); the proof is that of `BeesonMap18h.lemma19_dirs` verbatim, which only used `angleAt`.
`lemma19_dirs_of_congruent` recovers the congruent version.  Witness: `lemma19_sim_witness` (one equilateral tile,
`alpha = pi/3`, `beta = 0`).  Target boundary edges are NOT covered (see NEXT_EASIEST_2026-10-24f.md).
-/

namespace Erdos634.Draft.BeesonMap18j
open Erdos634.Geometry Erdos634.Draft.BeesonMap18h

/-- **Beeson Lemma 19, similar tiles.** -/
theorem lemma19_dirs_sim {N : ℕ} (D : Dissection N) {α β δ : ℝ} (hrel : 3 * α + 2 * β = Real.pi)
    (hδ : δ = α + β)
    (hT : ∀ i k, (D.tile i).angleAt k = α ∨ (D.tile i).angleAt k = β ∨ (D.tile i).angleAt k = Real.pi - α - β)
    (i j : Fin N) (k l : Fin 3) :
    ∃ n ε : ℤ, ((D.tile i).leftUnit k).angle - ((D.tile j).leftUnit l).angle
      = n • ((δ : ℝ) : Real.Angle) + ε • ((Real.pi : ℝ) : Real.Angle) := by
  let g : Fin N → Real.Angle := fun i => ((D.tile i).leftUnit 0).angle
  have hstep : ∀ i j, D.Adj i j → g i - g j ∈ H δ := by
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
  have hreach : ∀ i j, Relation.ReflTransGen (fun a b => D.Adj a b) i j → g i - g j ∈ H δ := by
    intro i j h
    induction h with
    | refl => simpa using (H δ).zero_mem
    | tail _ hbc ih =>
      rename_i b c
      have := (H δ).add_mem ih (hstep _ _ hbc)
      simpa using this
  have hconn := hreach i j (D.adjConnected i j)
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


/-- the congruent case is a corollary -/
theorem lemma19_dirs_of_congruent {N : ℕ} (D : CongruentDissection N) {α β δ : ℝ} (hrel : 3 * α + 2 * β = Real.pi)
    (hδ : δ = α + β)
    (hang : ∀ m, D.model.angleAt m = α ∨ D.model.angleAt m = β ∨ D.model.angleAt m = Real.pi - α - β)
    (i j : Fin N) (k l : Fin 3) :
    ∃ n ε : ℤ, ((D.tile i).leftUnit k).angle - ((D.tile j).leftUnit l).angle
      = n • ((δ : ℝ) : Real.Angle) + ε • ((Real.pi : ℝ) : Real.Angle) := by
  refine lemma19_dirs_sim D.toDissection hrel hδ ?_ i j k l
  intro i k
  obtain ⟨σ, hσ⟩ := (D.tiles_congruent i).exists_perm
  rw [(hσ k).1]; exact hang (σ k)

/-- non-vacuity: the hypotheses hold for a one-tile dissection (equilateral, `alpha = pi/3`, `beta = 0`). -/
theorem lemma19_sim_witness :
    ∀ i j : Fin 1, ∀ k l : Fin 3, ∃ n ε : ℤ,
      ((witDiss.tile i).leftUnit k).angle - ((witDiss.tile j).leftUnit l).angle
        = n • ((Real.pi / 3 : ℝ) : Real.Angle) + ε • ((Real.pi : ℝ) : Real.Angle) :=
  fun i j k l => lemma19_dirs_sim witDiss.toDissection (α := Real.pi / 3) (β := 0) (δ := Real.pi / 3)
    (by ring) (by ring)
    (fun i m => Or.inl (by
      show (Erdos634.Laczkovich9z.qM).angleAt m = _
      exact Erdos634.Laczkovich9z.model_angle m)) i j k l

#print axioms lemma19_dirs_sim
#print axioms lemma19_sim_witness
end Erdos634.Draft.BeesonMap18j
