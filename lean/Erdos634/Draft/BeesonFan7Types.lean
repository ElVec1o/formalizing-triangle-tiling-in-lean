import Erdos634.Draft.BeesonFan7Neighbor
import Erdos634.Draft.BeesonFan6Close
import Erdos634.Draft.BeesonMap22a
import Erdos634.CongruentAngles

/-!
# SpokeLabels, part 9: side types (a/b/c) of the edges at a vertex of a given angle type; the neighbour's edge covers `R`

NOTE, UNAUDITED.  Credit: Michael Beeson (arXiv 1206.1974 v7, Lemma 31 and the edge-angle correspondence), Beeson-Rosu, Zhang, Laczkovich, Paliy.
Formalization debt, not progress on the /goal outcomes.

Model vertices `0, 1, 2` carry the angles `mA D 0 = alpha`, `mA D 1 = beta`, `mA D 2 = gamma`; the model side `dist (pts 1) (pts 2) = a`,
`dist (pts 0) (pts 2) = b`, `dist (pts 0) (pts 1) = c` (the corpus convention of `hc1`/`hiv` in `BeesonFan6`).

* `tile_sigma`: every tile of a `CongruentDissection` is the model through a vertex permutation `sigma` that matches both angles and pair distances.
* `vertex_edges`: a vertex of a tile whose local angle is `mA D k0` (and `mA D` is injective at `k0`) has at it the two edges of the model at `k0`.
  `alpha_vertex_edges`: at an `alpha` vertex the two edges have lengths `c` and `b`.
* `neighbor_alpha_R_in_edge`: if the neighbour tile of `edge_neighbor` has `alpha` at `V` and an edge `VW` along the ray `VR` with `|VR| = a < b, c`, then `R` is in the
  open edge `VW` (Beeson-Rosu Lemma 31 step 2: "Tile 4's edge runs along QR, hence R in its interior").
-/

open Erdos634.Geometry Erdos634.BeesonMap22a Erdos634.Draft.LaczFormal.Graph

namespace Erdos634.Draft.BeesonFan

variable {N : ℕ}

theorem fin3_pair (u w j : Fin 3) : u ≠ j → w ≠ j → u ≠ w → (u = j + 1 ∧ w = j + 2) ∨ (u = j + 2 ∧ w = j + 1) := by
  revert u w j; decide

theorem tile_sigma (D : CongruentDissection N) (i : Fin N) :
    ∃ σ : Equiv.Perm (Fin 3), (∀ k, (D.tile i).localAngle ((D.tile i).pts (σ k)) = mA D k) ∧
      ∀ k k', dist (D.model.pts k) (D.model.pts k') = dist ((D.tile i).pts (σ k)) ((D.tile i).pts (σ k')) := by
  obtain ⟨σ, hd⟩ := (D.tiles_congruent i).symm.dist_eq
  refine ⟨σ, fun k => ?_, hd⟩
  have hne : ∀ a b : Fin 3, a ≠ b → (D.tile i).pts (σ a) ≠ (D.tile i).pts (σ b) := fun a b hab h =>
    hab (σ.injective ((D.tile i).indep.injective h))
  have h1 : σ (k + 1) ≠ σ k := fun h => fin3_ne_one k (σ.injective h)
  have h2 : σ (k + 2) ≠ σ k := fun h => fin3_ne_two k (σ.injective h)
  have h12 : σ (k + 1) ≠ σ (k + 2) := fun h => fin3_add_ne k (σ.injective h)
  have key : EuclideanGeometry.angle (V := Plane) ((D.tile i).pts (σ (k + 1))) ((D.tile i).pts (σ k)) ((D.tile i).pts (σ (k + 2))) =
      EuclideanGeometry.angle (V := Plane) (D.model.pts (k + 1)) (D.model.pts k) (D.model.pts (k + 2)) := by
    refine angle_of_sss ?_ ?_ ?_ (hne _ _ (fin3_ne_one k)) (hne _ _ (fin3_ne_two k))
    · exact (hd (k + 1) k).symm
    · exact (hd k (k + 2)).symm
    · exact (hd (k + 1) (k + 2)).symm
  rw [Tri.localAngle_vertex]
  show cornerAngle _ _ _ = cornerAngle _ _ _
  unfold cornerAngle
  rcases fin3_pair _ _ _ h1 h2 h12 with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · rw [e1, e2] at key; exact key
  · rw [e1, e2] at key
    rw [EuclideanGeometry.angle_comm]; exact key

/-- A vertex of a tile with local angle `mA D k0` has there the model edges at `k0`. -/
theorem vertex_edges (D : CongruentDissection N) (i : Fin N) (j k0 : Fin 3) (hinj : ∀ k, mA D k = mA D k0 → k = k0)
    (hj : (D.tile i).localAngle ((D.tile i).pts j) = mA D k0) :
    (dist ((D.tile i).pts j) ((D.tile i).pts (j + 1)) = dist (D.model.pts k0) (D.model.pts (k0 + 1)) ∧
      dist ((D.tile i).pts j) ((D.tile i).pts (j + 2)) = dist (D.model.pts k0) (D.model.pts (k0 + 2))) ∨
    (dist ((D.tile i).pts j) ((D.tile i).pts (j + 1)) = dist (D.model.pts k0) (D.model.pts (k0 + 2)) ∧
      dist ((D.tile i).pts j) ((D.tile i).pts (j + 2)) = dist (D.model.pts k0) (D.model.pts (k0 + 1))) := by
  obtain ⟨σ, hang, hd⟩ := tile_sigma D i
  have hk : σ.symm j = k0 := by
    have h3 := hang (σ.symm j)
    rw [Equiv.apply_symm_apply, hj] at h3
    exact hinj _ h3.symm
  have hjσ : j = σ k0 := by rw [← hk]; simp
  have h1 : σ (k0 + 1) ≠ j := fun h => fin3_ne_one k0 (σ.injective (h.trans hjσ))
  have h2 : σ (k0 + 2) ≠ j := fun h => fin3_ne_two k0 (σ.injective (h.trans hjσ))
  have h12 : σ (k0 + 1) ≠ σ (k0 + 2) := fun h => fin3_add_ne k0 (σ.injective h)
  rcases fin3_pair _ _ _ h1 h2 h12 with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · left
    rw [← e1, ← e2, hjσ]
    exact ⟨(hd k0 (k0 + 1)).symm, (hd k0 (k0 + 2)).symm⟩
  · right
    rw [← e2, ← e1, hjσ]
    exact ⟨(hd k0 (k0 + 2)).symm, (hd k0 (k0 + 1)).symm⟩

/-- At an `alpha` vertex the two edges are the `b` and the `c` edge. -/
theorem alpha_vertex_edges (D : CongruentDissection N) (i : Fin N) (j : Fin 3)
    (h01 : mA D 0 ≠ mA D 1) (h02 : mA D 0 ≠ mA D 2)
    (hj : (D.tile i).localAngle ((D.tile i).pts j) = mA D 0) :
    (dist ((D.tile i).pts j) ((D.tile i).pts (j + 1)) = dist (D.model.pts 0) (D.model.pts 1) ∧
      dist ((D.tile i).pts j) ((D.tile i).pts (j + 2)) = dist (D.model.pts 0) (D.model.pts 2)) ∨
    (dist ((D.tile i).pts j) ((D.tile i).pts (j + 1)) = dist (D.model.pts 0) (D.model.pts 2) ∧
      dist ((D.tile i).pts j) ((D.tile i).pts (j + 2)) = dist (D.model.pts 0) (D.model.pts 1)) := by
  refine vertex_edges D i j 0 ?_ hj
  intro k hk
  fin_cases k
  · rfl
  · exact absurd hk.symm h01
  · exact absurd hk.symm h02

/-- **Step 2 conclusion.**  The neighbour tile `j` (from `edge_neighbor`) with `alpha` at `V = pts k'` and an edge `V W` along the ray `V R`, where `|VR| = a < b, c`:
`R` lies in the open edge `VW`. -/
theorem neighbor_alpha_R_in_edge (D : CongruentDissection N) (j : Fin N) (k' m' : Fin 3) {R : Plane} {t : ℝ}
    (h01 : mA D 0 ≠ mA D 1) (h02 : mA D 0 ≠ mA D 2)
    (hα : (D.tile j).localAngle ((D.tile j).pts k') = mA D 0) (hm' : m' ≠ k') (ht : 0 < t)
    (hW : (D.tile j).pts m' - (D.tile j).pts k' = t • (R - (D.tile j).pts k'))
    (hR : dist ((D.tile j).pts k') R = dist (D.model.pts 1) (D.model.pts 2))
    (hab : dist (D.model.pts 1) (D.model.pts 2) < dist (D.model.pts 0) (D.model.pts 2))
    (hac : dist (D.model.pts 1) (D.model.pts 2) < dist (D.model.pts 0) (D.model.pts 1)) :
    R ∈ openSegment ℝ ((D.tile j).pts k') ((D.tile j).pts m') := by
  have hlen : dist ((D.tile j).pts k') R < dist ((D.tile j).pts k') ((D.tile j).pts m') := by
    rw [hR]
    rcases fin3_cases m' k' hm' with rfl | rfl
    · rcases alpha_vertex_edges D j k' h01 h02 hα with ⟨h1, -⟩ | ⟨h1, -⟩
      · rw [h1]; exact hac
      · rw [h1]; exact hab
    · rcases alpha_vertex_edges D j k' h01 h02 hα with ⟨-, h2⟩ | ⟨-, h2⟩
      · rw [h2]; exact hab
      · rw [h2]; exact hac
  have hQR : (D.tile j).pts k' ≠ R := by
    intro h
    rw [← h, dist_self] at hR
    have : 0 < dist (D.model.pts 1) (D.model.pts 2) :=
      dist_pos.mpr (fun h' => by have := D.model.indep.injective h'; exact absurd this (by decide))
    linarith
  exact Erdos634.BeesonFan6.lemma31_R_in_edge hQR ⟨t, ht, hW⟩ hlen


/-- **The endpoints of a `b` edge carry `alpha` and `gamma`.**  If an edge of a tile has the length `b = |model 0 2|` and `b` differs from `a` and `c`, its two endpoints have
the local angles `mA D 0` and `mA D 2` (in one order).  (Beeson-Rosu Lemma 31, `hnob`: "the `b`-edge tile has `gamma` at one end hence `alpha` at the other".) -/
theorem b_edge_angles (D : CongruentDissection N) (i : Fin N) (j j' : Fin 3) (hjj : j ≠ j')
    (hb : dist ((D.tile i).pts j) ((D.tile i).pts j') = dist (D.model.pts 0) (D.model.pts 2))
    (hba : dist (D.model.pts 0) (D.model.pts 2) ≠ dist (D.model.pts 1) (D.model.pts 2))
    (hbc : dist (D.model.pts 0) (D.model.pts 2) ≠ dist (D.model.pts 0) (D.model.pts 1)) :
    ((D.tile i).localAngle ((D.tile i).pts j) = mA D 0 ∧ (D.tile i).localAngle ((D.tile i).pts j') = mA D 2) ∨
    ((D.tile i).localAngle ((D.tile i).pts j) = mA D 2 ∧ (D.tile i).localAngle ((D.tile i).pts j') = mA D 0) := by
  obtain ⟨σ, hang, hd⟩ := tile_sigma D i
  have hkk : σ.symm j ≠ σ.symm j' := fun h => hjj (σ.symm.injective h)
  have hdk := hd (σ.symm j) (σ.symm j')
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, hb] at hdk
  have hj := hang (σ.symm j)
  have hj' := hang (σ.symm j')
  rw [Equiv.apply_symm_apply] at hj hj'
  generalize σ.symm j = k at *
  generalize σ.symm j' = k' at *
  fin_cases k <;> fin_cases k' <;> simp at hkk hdk hj hj' ⊢
  · exact absurd hdk.symm hbc
  · exact Or.inl ⟨hj, hj'⟩
  · rw [dist_comm] at hdk; exact absurd hdk.symm hbc
  · exact absurd hdk.symm hba
  · exact Or.inr ⟨hj, hj'⟩
  · rw [dist_comm] at hdk; exact absurd hdk.symm hba

end Erdos634.Draft.BeesonFan

#print axioms Erdos634.Draft.BeesonFan.tile_sigma
#print axioms Erdos634.Draft.BeesonFan.alpha_vertex_edges
#print axioms Erdos634.Draft.BeesonFan.neighbor_alpha_R_in_edge
#print axioms Erdos634.Draft.BeesonFan.b_edge_angles
