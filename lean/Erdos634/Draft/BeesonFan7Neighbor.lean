import Erdos634.Draft.BeesonFan7Virtual

/-!
# SpokeLabels, part 6: the tile across an edge of a tile at a tiling vertex (Beeson-Rosu Lemma 31, step 2 core)

NOTE, UNAUDITED.  Credit: Michael Beeson (arXiv 1206.1974 v7), Beeson-Rosu, Zhang, Laczkovich, Paliy.
Formalization debt, not progress on the /goal outcomes.

`edge_neighbor` (DICHOTOMY).  Let tile `i` of a `Dissection` have a vertex `V = pts k` and let `R = pts m` be one of its other two vertices.  Then
either `R` is on the frontier of the target (the edge `VR` lies on the boundary ray: the neighbouring sector in the vertex fan is a virtual one), or
there is another tile `j ≠ i` containing `V` such that either `V` is a vertex of `j` and a vertex `W ≠ V` of `j` lies on the ray `V + t (R - V)`, `t > 0`
(the edge of `j` along `VR`), or `V` is an interior point of an edge of `j` (local angle `pi`).
-/

open Erdos634.Geometry Erdos634.CertCoord Erdos634.Draft.LaczFormal.Graph

namespace Erdos634.Draft.BeesonFan

variable {N : ℕ}

theorem plane_eq_smul {W V R : Plane} {t : ℝ}
    (h : toV2 (W - V) = (t * (toV2 (R - V)).1, t * (toV2 (R - V)).2)) : W - V = t • (R - V) := by
  have a0 := congrArg Prod.fst h
  have a1 := congrArg Prod.snd h
  simp only [toV2, PiLp.sub_apply] at a0 a1
  ext i
  fin_cases i
  · simpa using a0
  · simpa using a1

/-- A fan sector ray of a tile `y` parallel to `R - V` gives an edge of `y` along `VR` (or `V` interior to an edge of `y`). -/
theorem nb_conclusion {D : Dissection N} {V : Plane} {κ : Type} [Fintype κ] (F : ExtFan D V κ) (y : AtV D V) {R : Plane}
    {u : V2} (hu : u = F.p y ∨ u = F.q y) (hpar : Par u (toV2 (R - V))) :
    (∃ k' m' : Fin 3, (D.tile y.1).pts k' = V ∧ m' ≠ k' ∧ ∃ t : ℝ, 0 < t ∧ (D.tile y.1).pts m' - V = t • (R - V)) ∨
      (D.tile y.1).localAngle V = Real.pi := by
  obtain ⟨c, hc, hcu⟩ := hpar.smul
  have key : ∀ k' m' : Fin 3, (D.tile y.1).pts k' = V → m' ≠ k' → toV2 ((D.tile y.1).pts m' - V) = u →
      ∃ k' m' : Fin 3, (D.tile y.1).pts k' = V ∧ m' ≠ k' ∧ ∃ t : ℝ, 0 < t ∧ (D.tile y.1).pts m' - V = t • (R - V) := by
    intro k' m' hk' hne hvec
    exact ⟨k', m', hk', hne, c, hc, plane_eq_smul (by rw [hvec]; exact hcu)⟩
  rcases F.hspec y with ⟨k', hk', hh⟩ | ⟨-, m0, h0, hpos, -, -⟩
  · left
    rcases hh with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hu with hu | hu
    · exact key k' (k' + 1) hk' (fin3_ne_one k') (h1.symm.trans hu.symm)
    · exact key k' (k' + 2) hk' (fin3_ne_two k') (h2.symm.trans hu.symm)
    · exact key k' (k' + 2) hk' (fin3_ne_two k') (h1.symm.trans hu.symm)
    · exact key k' (k' + 1) hk' (fin3_ne_one k') (h2.symm.trans hu.symm)
  · right
    exact localAngle_of_edge_coords _ m0 V h0 hpos

theorem nb_ne {D : Dissection N} {V : Plane} {κ : Type} [Fintype κ] (F : ExtFan D V κ) (x y : AtV D V)
    (h : Par (F.p y) (F.q x)) : y ≠ x ∨ False := by
  left
  rintro rfl
  have hs := F.hok y
  have := h.2
  have hc := h.1
  rcases hs with h1 | ⟨h1, h2⟩
  · rw [hc] at h1; exact lt_irrefl _ h1
  · linarith

/-- **Step 2 core.**  See the file header. -/
theorem edge_neighbor (D : Dissection N) (i : Fin N) (k m : Fin 3) (hm : m = k + 1 ∨ m = k + 2) :
    (D.tile i).pts m ∈ frontier D.target.carrier ∨
      ∃ j : Fin N, j ≠ i ∧ (D.tile i).pts k ∈ (D.tile j).carrier ∧
        ((∃ k' m' : Fin 3, (D.tile j).pts k' = (D.tile i).pts k ∧ m' ≠ k' ∧
            ∃ t : ℝ, 0 < t ∧ (D.tile j).pts m' - (D.tile i).pts k = t • ((D.tile i).pts m - (D.tile i).pts k)) ∨
          (D.tile j).localAngle ((D.tile i).pts k) = Real.pi) := by
  classical
  have hvert : ∃ i' k', (D.tile i').pts k' = (D.tile i).pts k := ⟨i, k, rfl⟩
  obtain ⟨κ, hκ, ⟨F⟩⟩ := extFan_exists D _ hvert
  set V := (D.tile i).pts k with hV
  have hVi : V ∈ (D.tile i).carrier := pts_mem_carrier _ k
  have hVT : V ∈ D.target.carrier := by rw [← D.covers]; exact Set.mem_iUnion.mpr ⟨i, hVi⟩
  have hRT : (D.tile i).pts m ∈ D.target.carrier := by
    rw [← D.covers]; exact Set.mem_iUnion.mpr ⟨i, pts_mem_carrier _ m⟩
  set x : AtV D V := ⟨i, hVi⟩ with hx
  have hspx := sectorSpec_vertex_at (F.hspec x)
  have hRvec : toV2 ((D.tile i).pts m - V) = F.q x ∨ toV2 ((D.tile i).pts m - V) = F.p x := by
    rcases hm with rfl | rfl <;> rcases hspx with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · right; exact h1.symm
    · left; exact h2.symm
    · left; exact h2.symm
    · right; exact h1.symm
  have hlift : ∀ (y : AtV D V), y ≠ x → V ∈ (D.tile y.1).carrier := fun y _ => y.2
  have hyi : ∀ y : AtV D V, y ≠ x → y.1 ≠ i := by
    intro y hy h; apply hy; exact Subtype.ext h
  rcases hRvec with hq | hp
  · -- successor across the ray `q x`
    obtain ⟨n, -, hn⟩ := F.hsurj (Sum.inl x)
    have hP := F.hP n
    rw [hn] at hP
    simp only [Sum.elim_inl] at hP
    rcases ho : F.e (n + 1) with y | j
    · rw [ho] at hP
      simp only [Sum.elim_inl] at hP
      have hyx : y ≠ x := by
        rcases nb_ne F x y hP with h | h
        · exact h
        · exact h.elim
      right
      refine ⟨y.1, hyi y hyx, y.2, ?_⟩
      rw [← hq] at hP
      exact nb_conclusion F y (Or.inl rfl) hP
    · rw [ho] at hP
      simp only [Sum.elim_inr] at hP
      left
      refine virtual_ray_frontier F hVT j hRT (Or.inl ?_)
      rw [hq]; exact hP
  · -- predecessor across the ray `p x`
    obtain ⟨n, -, hn⟩ := F.hsurj (Sum.inl x)
    have hcard : 0 < Fintype.card (AtV D V ⊕ κ) := Fintype.card_pos_iff.mpr ⟨Sum.inl x⟩
    have hP := F.hP (n + Fintype.card (AtV D V ⊕ κ) - 1)
    rw [show n + Fintype.card (AtV D V ⊕ κ) - 1 + 1 = n + Fintype.card (AtV D V ⊕ κ) by omega, F.hper, hn] at hP
    simp only [Sum.elim_inl] at hP
    rcases ho : F.e (n + Fintype.card (AtV D V ⊕ κ) - 1) with y | j
    · rw [ho] at hP
      simp only [Sum.elim_inl] at hP
      have hyx : y ≠ x := by
        intro h
        rw [h] at hP
        rcases nb_ne F x x hP with h | h
        · exact h rfl
        · exact h
      right
      refine ⟨y.1, hyi y hyx, y.2, ?_⟩
      rw [← hp] at hP
      exact nb_conclusion F y (Or.inr rfl) hP.symm
    · rw [ho] at hP
      simp only [Sum.elim_inr] at hP
      left
      refine virtual_ray_frontier F hVT j hRT (Or.inr ?_)
      rw [hp]; exact hP

end Erdos634.Draft.BeesonFan

#print axioms Erdos634.Draft.BeesonFan.edge_neighbor
