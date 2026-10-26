import Mathlib
import Erdos634.Draft.BRPFW4Atoms
import Erdos634.PinPlumbing
import Erdos634.CongruentAngles

/-!
# BRPF W4, session S2 (module C3, part 1): the residue tile at a point, for the paper's tile `(alpha, beta, gamma = 2 alpha + beta)`

NOTE, UNAUDITED.  Credit: Michael Beeson and Rosu (Lemmas 23, 32, 33: the tile `G_j` at the interior vertex `x(s-j, j)`), Laczkovich, Bonfioli, Zhang, Paliy, Herdt.
Mechanical port of `ThmDSector.residue_alpha_total/residue_alpha` (the `gamma = 2 alpha` tile) with the atoms `atoms_sector` (Lemma 23 for `3 alpha + 2 beta = pi`) in place of the rank-2 count `cnt_eq`.

`residue_alphaB_total`: if the tiles of a finite set `S` have local angles at `x` summing to `Theta - alpha`, and all tiles sum to `Theta`, every other tile with a nonzero angle at `x` has the angle `alpha`.
`residue_alphaB`: at an interior point of the target, tiles of `S` summing to `2 pi - alpha` leave exactly one further tile `G` (angle `alpha`), all the others have angle 0.
-/

open scoped Classical
open Erdos634.Geometry

namespace Erdos634.Draft.BRPFW4

variable {N : ℕ}

theorem local_cases (D : Dissection N) (model : Tri) (hcong : ∀ i, model.Congruent (D.tile i)) {α β γ : ℝ}
    (hA0 : cornerAngle (model.pts 1) (model.pts 0) (model.pts 2) = α)
    (hA1 : cornerAngle (model.pts 2) (model.pts 1) (model.pts 0) = β)
    (hA2 : cornerAngle (model.pts 0) (model.pts 2) (model.pts 1) = γ) (x : Plane) (i : Fin N)
    (hle : (D.tile i).localAngle x < Real.pi) :
    (D.tile i).localAngle x = 0 ∨ (D.tile i).localAngle x = α ∨ (D.tile i).localAngle x = β ∨
      (D.tile i).localAngle x = γ := by
  rcases Erdos634.PinPlumbing.localAngle_cases (D.tile i) x with ⟨j, hj, hval⟩ | h2pi | hpi' | h0
  · obtain ⟨k, hk⟩ := congruent_corner_angles (hcong i) j
    rw [hval, hk]
    fin_cases k
    · right; left; exact hA0
    · right; right; left; exact hA1
    · right; right; right; exact hA2
  · exfalso; rw [h2pi] at hle; linarith [Real.pi_pos]
  · exfalso; rw [hpi'] at hle; exact lt_irrefl _ hle
  · exact Or.inl h0

theorem residue_alphaB_total (D : Dissection N) (model : Tri) (hcong : ∀ i, model.Congruent (D.tile i)) {α β γ : ℝ}
    (h3 : 3 * α + 2 * β = Real.pi) (hγ : γ = 2 * α + β) (H1 : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi)
    (hα : 0 < α) (hβ : 0 < β)
    (hA0 : cornerAngle (model.pts 1) (model.pts 0) (model.pts 2) = α)
    (hA1 : cornerAngle (model.pts 2) (model.pts 1) (model.pts 0) = β)
    (hA2 : cornerAngle (model.pts 0) (model.pts 2) (model.pts 1) = γ) {x : Plane} {Θ : ℝ}
    (htot : ∑ i, (D.tile i).localAngle x = Θ)
    (S : Finset (Fin N)) (hS : ∑ i ∈ S, (D.tile i).localAngle x = Θ - α) :
    ∀ G : Fin N, G ∉ S → (D.tile G).localAngle x ≠ 0 → (D.tile G).localAngle x = α := by
  have hpi := Real.pi_pos
  set T : Finset (Fin N) := Finset.univ \ S with hT
  have hTsum : ∑ i ∈ T, (D.tile i).localAngle x = α := by
    have := Finset.sum_sdiff (Finset.subset_univ S) (f := fun i => (D.tile i).localAngle x)
    linarith
  have hnn : ∀ i, 0 ≤ (D.tile i).localAngle x := fun i => (D.tile i).localAngle_nonneg x
  have hle : ∀ i ∈ T, (D.tile i).localAngle x ≤ α := by
    intro i hi
    have := Finset.single_le_sum (fun m _ => hnn m) hi
    linarith
  have hcases : ∀ i ∈ T, (D.tile i).localAngle x = 0 ∨ (D.tile i).localAngle x = α ∨
      (D.tile i).localAngle x = β ∨ (D.tile i).localAngle x = γ := by
    intro i hi
    exact local_cases D model hcong hA0 hA1 hA2 x i (by have := hle i hi; linarith [show α < Real.pi by linarith])
  intro G hG hne
  have hGT : G ∈ T := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hG⟩
  have hrest : ∑ i ∈ T.erase G, (D.tile i).localAngle x = α - (D.tile G).localAngle x := by
    have := Finset.add_sum_erase T (fun i => (D.tile i).localAngle x) hGT
    linarith
  obtain ⟨X, Y, Z, hXYZ⟩ := Erdos634.PinPlumbing.sum_of_values_real (T.erase G) (fun i => (D.tile i).localAngle x)
    α β γ (fun i hi => hcases i (Finset.mem_of_mem_erase hi))
  rw [hrest] at hXYZ
  rcases hcases G hGT with h0 | hαv | hβv | hγv
  · exact absurd h0 hne
  · exact hαv
  · exfalso
    rw [hβv] at hXYZ
    have := (atoms_sector h3 hγ H1 X (Y + 1) Z).1 (by push_cast; linarith)
    omega
  · exfalso
    rw [hγv] at hXYZ
    have := (atoms_sector h3 hγ H1 X Y (Z + 1)).1 (by push_cast; linarith)
    omega

theorem residue_betaB_total (D : Dissection N) (model : Tri) (hcong : ∀ i, model.Congruent (D.tile i)) {α β γ : ℝ}
    (h3 : 3 * α + 2 * β = Real.pi) (hγ : γ = 2 * α + β) (H1 : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi)
    (hα : 0 < α) (hβ : 0 < β)
    (hA0 : cornerAngle (model.pts 1) (model.pts 0) (model.pts 2) = α)
    (hA1 : cornerAngle (model.pts 2) (model.pts 1) (model.pts 0) = β)
    (hA2 : cornerAngle (model.pts 0) (model.pts 2) (model.pts 1) = γ) {x : Plane} {Θ : ℝ}
    (htot : ∑ i, (D.tile i).localAngle x = Θ)
    (S : Finset (Fin N)) (hS : ∑ i ∈ S, (D.tile i).localAngle x = Θ - β) :
    ∀ G : Fin N, G ∉ S → (D.tile G).localAngle x ≠ 0 → (D.tile G).localAngle x = β := by
  have hpi := Real.pi_pos
  set T : Finset (Fin N) := Finset.univ \ S with hT
  have hTsum : ∑ i ∈ T, (D.tile i).localAngle x = β := by
    have := Finset.sum_sdiff (Finset.subset_univ S) (f := fun i => (D.tile i).localAngle x)
    linarith
  have hnn : ∀ i, 0 ≤ (D.tile i).localAngle x := fun i => (D.tile i).localAngle_nonneg x
  have hle : ∀ i ∈ T, (D.tile i).localAngle x ≤ β := by
    intro i hi
    have := Finset.single_le_sum (fun m _ => hnn m) hi
    linarith
  have hcases : ∀ i ∈ T, (D.tile i).localAngle x = 0 ∨ (D.tile i).localAngle x = α ∨
      (D.tile i).localAngle x = β ∨ (D.tile i).localAngle x = γ := by
    intro i hi
    exact local_cases D model hcong hA0 hA1 hA2 x i (by have := hle i hi; linarith [show β < Real.pi by linarith])
  intro G hG hne
  have hGT : G ∈ T := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hG⟩
  have hrest : ∑ i ∈ T.erase G, (D.tile i).localAngle x = β - (D.tile G).localAngle x := by
    have := Finset.add_sum_erase T (fun i => (D.tile i).localAngle x) hGT
    linarith
  obtain ⟨X, Y, Z, hXYZ⟩ := Erdos634.PinPlumbing.sum_of_values_real (T.erase G) (fun i => (D.tile i).localAngle x)
    α β γ (fun i hi => hcases i (Finset.mem_of_mem_erase hi))
  rw [hrest] at hXYZ
  rcases hcases G hGT with h0 | hαv | hβv | hγv
  · exact absurd h0 hne
  · exfalso
    rw [hαv] at hXYZ
    have := (atoms_sector h3 hγ H1 (X + 1) Y Z).2.1 (by push_cast; linarith)
    omega
  · exact hβv
  · exfalso
    rw [hγv] at hXYZ
    have := (atoms_sector h3 hγ H1 X Y (Z + 1)).2.1 (by push_cast; linarith)
    omega

theorem residue_alphaB (D : Dissection N) (model : Tri) (hcong : ∀ i, model.Congruent (D.tile i)) {α β γ : ℝ}
    (h3 : 3 * α + 2 * β = Real.pi) (hγ : γ = 2 * α + β) (H1 : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi)
    (hα : 0 < α) (hβ : 0 < β)
    (hA0 : cornerAngle (model.pts 1) (model.pts 0) (model.pts 2) = α)
    (hA1 : cornerAngle (model.pts 2) (model.pts 1) (model.pts 0) = β)
    (hA2 : cornerAngle (model.pts 0) (model.pts 2) (model.pts 1) = γ) {x : Plane}
    (hx : x ∈ interior D.target.carrier)
    (S : Finset (Fin N)) (hS : ∑ i ∈ S, (D.tile i).localAngle x = 2 * Real.pi - α) :
    ∃ G : Fin N, G ∉ S ∧ (D.tile G).localAngle x = α ∧
      ∀ i, i ∉ S → i ≠ G → (D.tile i).localAngle x = 0 := by
  have hpi := Real.pi_pos
  set T : Finset (Fin N) := Finset.univ \ S with hT
  have hsum := Erdos634.PinPlumbing.pin_angle_sum_interior D hx
  have hTsum : ∑ i ∈ T, (D.tile i).localAngle x = α := by
    have := Finset.sum_sdiff (Finset.subset_univ S) (f := fun i => (D.tile i).localAngle x)
    linarith
  have hnn : ∀ i, 0 ≤ (D.tile i).localAngle x := fun i => (D.tile i).localAngle_nonneg x
  have hle : ∀ i ∈ T, (D.tile i).localAngle x ≤ α := by
    intro i hi
    have := Finset.single_le_sum (fun m _ => hnn m) hi
    linarith
  have hcases : ∀ i ∈ T, (D.tile i).localAngle x = 0 ∨ (D.tile i).localAngle x = α ∨
      (D.tile i).localAngle x = β ∨ (D.tile i).localAngle x = γ := by
    intro i hi
    exact local_cases D model hcong hA0 hA1 hA2 x i (by have := hle i hi; linarith [show α < Real.pi by linarith])
  obtain ⟨i0, hi0T, hi0⟩ : ∃ i0 ∈ T, (D.tile i0).localAngle x ≠ 0 := by
    by_contra hno
    push_neg at hno
    have : ∑ i ∈ T, (D.tile i).localAngle x = 0 := Finset.sum_eq_zero hno
    linarith
  have hrest : ∑ i ∈ T.erase i0, (D.tile i).localAngle x = α - (D.tile i0).localAngle x := by
    have := Finset.add_sum_erase T (fun i => (D.tile i).localAngle x) hi0T
    linarith
  obtain ⟨X, Y, Z, hXYZ⟩ := Erdos634.PinPlumbing.sum_of_values_real (T.erase i0) (fun i => (D.tile i).localAngle x)
    α β γ (fun i hi => hcases i (Finset.mem_of_mem_erase hi))
  rw [hrest] at hXYZ
  rcases hcases i0 hi0T with h0 | hαv | hβv | hγv
  · exact absurd h0 hi0
  · refine ⟨i0, (Finset.mem_sdiff.mp hi0T).2, hαv, ?_⟩
    intro i hiS hne
    have hiT : i ∈ T.erase i0 := Finset.mem_erase.mpr ⟨hne, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hiS⟩⟩
    have hz : ∑ m ∈ T.erase i0, (D.tile m).localAngle x = 0 := by rw [hrest, hαv]; ring
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun m _ => hnn m)).mp hz i hiT
  · exfalso
    rw [hβv] at hXYZ
    have := (atoms_sector h3 hγ H1 X (Y + 1) Z).1 (by push_cast; linarith)
    omega
  · exfalso
    rw [hγv] at hXYZ
    have := (atoms_sector h3 hγ H1 X Y (Z + 1)).1 (by push_cast; linarith)
    omega

end Erdos634.Draft.BRPFW4

#print axioms Erdos634.Draft.BRPFW4.residue_alphaB_total
#print axioms Erdos634.Draft.BRPFW4.residue_alphaB
