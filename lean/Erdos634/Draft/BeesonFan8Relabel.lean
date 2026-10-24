import Erdos634.Draft.BeesonFan8Assembly

/-!
# SpokeLabels 8, part 13: relabelling the vertices of one tile of a `CongruentDissection`

NOTE, UNAUDITED.  Credit: Beeson-Rosu Lemma 31 ("interchanging P and Q if necessary"), Beeson, Zhang, Laczkovich, Paliy.  Formalization debt, not progress on the /goal outcomes.

The labelling `pts 0, pts 1, pts 2` of a tile is arbitrary; `Tri.Congruent` allows every permutation.  `relabelTri T tau` has vertices `T.pts (tau k)`, the same carrier, barycentric
coordinates permuted, and the SAME local angle at every point (`localAngle_relabel`).  `relabelDissection D i tau` changes the labelling of tile `i` only.  This transports the
orientation of a tile (which end of its oriented c edge carries beta) without mirroring the plane.
-/

open Erdos634.Geometry Erdos634.BeesonMap22a

namespace Erdos634.Draft.BeesonFan

variable {N : ℕ}

noncomputable def relabelTri (T : Tri) (τ : Equiv.Perm (Fin 3)) : Tri where
  pts := T.pts ∘ τ
  indep := T.indep.comp_embedding τ.toEmbedding

@[simp] theorem relabelTri_pts (T : Tri) (τ : Equiv.Perm (Fin 3)) (k : Fin 3) : (relabelTri T τ).pts k = T.pts (τ k) := rfl

theorem relabelTri_carrier (T : Tri) (τ : Equiv.Perm (Fin 3)) : (relabelTri T τ).carrier = T.carrier := by
  unfold Tri.carrier
  show convexHull ℝ (Set.range (T.pts ∘ τ)) = convexHull ℝ (Set.range T.pts)
  rw [Function.Surjective.range_comp τ.surjective]

theorem relabelTri_basis (T : Tri) (τ : Equiv.Perm (Fin 3)) : (relabelTri T τ).basis = T.basis.reindex τ.symm := by
  apply AffineBasis.ext
  funext j
  show T.pts (τ j) = (T.basis.reindex τ.symm) j
  rw [AffineBasis.reindex_apply]
  simp
  rfl

theorem relabelTri_coord (T : Tri) (τ : Equiv.Perm (Fin 3)) (j : Fin 3) (p : Plane) :
    (relabelTri T τ).basis.coord j p = T.basis.coord (τ j) p := by
  rw [relabelTri_basis, AffineBasis.coord_reindex]; simp

theorem localAngle_relabel (T : Tri) (τ : Equiv.Perm (Fin 3)) (p : Plane) :
    (relabelTri T τ).localAngle p = T.localAngle p := by
  classical
  unfold Tri.localAngle
  have hex : (∃ j, p = (relabelTri T τ).pts j) ↔ ∃ j, p = T.pts j :=
    ⟨fun ⟨j, hj⟩ => ⟨τ j, hj⟩, fun ⟨j, hj⟩ => ⟨τ.symm j, by simpa using hj⟩⟩
  by_cases h : ∃ j, p = T.pts j
  · have h' := hex.mpr h
    rw [dif_pos h', dif_pos h]
    -- both are the corner angle at the vertex p
    have g1 : ∀ x : Fin 3, ¬ x + 1 = x := by decide
    have g2 : ∀ x : Fin 3, ¬ x + 2 = x := by decide
    have g3 : ∀ x : Fin 3, ¬ x + 1 = x + 2 := by decide
    have s1 : p = (relabelTri T τ).pts h'.choose := h'.choose_spec
    have s2 : p = T.pts h.choose := h.choose_spec
    generalize h'.choose = c' at s1
    generalize h.choose = c at s2
    have hτ : τ c' = c := T.indep.injective (by rw [← s2, s1]; rfl)
    have n1 : τ (c' + 1) ≠ c := fun e => by
      rw [← hτ] at e; exact absurd (τ.injective e) (g1 c')
    have n2 : τ (c' + 2) ≠ c := fun e => by
      rw [← hτ] at e; exact absurd (τ.injective e) (g2 c')
    have n12 : τ (c' + 1) ≠ τ (c' + 2) := fun e => absurd (τ.injective e) (g3 c')
    show EuclideanGeometry.angle (T.pts (τ (c' + 1))) (T.pts (τ c')) (T.pts (τ (c' + 2))) =
      EuclideanGeometry.angle (T.pts (c + 1)) (T.pts c) (T.pts (c + 2))
    rw [hτ]
    rcases fin3_pair _ _ _ n1 n2 n12 with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · rw [e1, e2]
    · rw [e1, e2, EuclideanGeometry.angle_comm]
  · have h' : ¬ ∃ j, p = (relabelTri T τ).pts j := fun hh => h (hex.mp hh)
    rw [dif_neg h', dif_neg h]
    have e1 : (∀ j, 0 < (relabelTri T τ).basis.coord j p) ↔ ∀ j, 0 < T.basis.coord j p :=
      ⟨fun hh j => by simpa [relabelTri_coord] using hh (τ.symm j), fun hh j => by rw [relabelTri_coord]; exact hh _⟩
    have e2 : (∃ k, (relabelTri T τ).basis.coord k p = 0 ∧ ∀ j, j ≠ k → 0 < (relabelTri T τ).basis.coord j p) ↔
        ∃ k, T.basis.coord k p = 0 ∧ ∀ j, j ≠ k → 0 < T.basis.coord j p := by
      constructor
      · rintro ⟨k, hk, hj⟩
        refine ⟨τ k, by simpa [relabelTri_coord] using hk, fun j hjk => ?_⟩
        have := hj (τ.symm j) (fun h => hjk (by simpa using congrArg τ h))
        simpa [relabelTri_coord] using this
      · rintro ⟨k, hk, hj⟩
        refine ⟨τ.symm k, by rw [relabelTri_coord]; simpa using hk, fun j hjk => ?_⟩
        rw [relabelTri_coord]
        exact hj _ (fun h => hjk (by simpa using congrArg τ.symm h))
    simp only [e1, e2]


/-- Relabel the vertices of tile `i` only. -/
noncomputable def relabelCD (D : CongruentDissection N) (i : Fin N) (τ : Equiv.Perm (Fin 3)) : CongruentDissection N where
  target := D.target
  tile := Function.update D.tile i (relabelTri (D.tile i) τ)
  covers := by
    have : (fun j => (Function.update D.tile i (relabelTri (D.tile i) τ) j).carrier) = fun j => (D.tile j).carrier := by
      funext j
      by_cases h : j = i
      · subst h; simp [relabelTri_carrier]
      · simp [Function.update_of_ne h]
    show (⋃ j, (Function.update D.tile i (relabelTri (D.tile i) τ) j).carrier) = _
    rw [this]; exact D.covers
  interiors_disjoint := by
    have hcar : (fun j => (Function.update D.tile i (relabelTri (D.tile i) τ) j).carrier) = fun j => (D.tile j).carrier := by
      funext j
      by_cases h : j = i
      · subst h; simp [relabelTri_carrier]
      · simp [Function.update_of_ne h]
    intro a b hab
    have hd := D.interiors_disjoint hab
    show Disjoint (interior ((Function.update D.tile i (relabelTri (D.tile i) τ) a).carrier))
      (interior ((Function.update D.tile i (relabelTri (D.tile i) τ) b).carrier))
    rw [congrFun hcar a, congrFun hcar b]; exact hd
  model := D.model
  tiles_congruent := fun j => by
    by_cases h : j = i
    · subst h
      simp only [Function.update_self]
      obtain ⟨f, σ, hf⟩ := D.tiles_congruent j
      exact ⟨f, τ.trans σ, fun k => by simpa using hf (τ k)⟩
    · simp only [Function.update_of_ne h]; exact D.tiles_congruent j

theorem relabelCD_tile_self (D : CongruentDissection N) (i : Fin N) (τ : Equiv.Perm (Fin 3)) :
    (relabelCD D i τ).tile i = relabelTri (D.tile i) τ := by simp [relabelCD]

theorem relabelCD_tile_ne (D : CongruentDissection N) (i : Fin N) (τ : Equiv.Perm (Fin 3)) {j : Fin N} (h : j ≠ i) :
    (relabelCD D i τ).tile j = D.tile j := by simp [relabelCD, Function.update_of_ne h]

@[simp] theorem relabelCD_target (D : CongruentDissection N) (i : Fin N) (τ : Equiv.Perm (Fin 3)) :
    (relabelCD D i τ).target = D.target := rfl

@[simp] theorem relabelCD_model (D : CongruentDissection N) (i : Fin N) (τ : Equiv.Perm (Fin 3)) :
    (relabelCD D i τ).model = D.model := rfl

end Erdos634.Draft.BeesonFan

#print axioms Erdos634.Draft.BeesonFan.localAngle_relabel
#print axioms Erdos634.Draft.BeesonFan.relabelCD
