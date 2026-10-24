import Erdos634.Draft.BeesonFan8Both

/-!
# SpokeLabels 8, part 15: helpers for the Q-corner cases of Beeson-Rosu Lemma 31

NOTE, UNAUDITED.  Credit: Beeson-Rosu Lemma 31, Beeson, Zhang, Laczkovich, Paliy.  Formalization debt, not progress on the /goal outcomes.
-/

open Erdos634.Geometry Erdos634.BeesonMap22a Erdos634.SideWall Erdos634.Draft.LaczFormal.Graph

namespace Erdos634.Draft.BeesonFan

variable {N : ℕ}

theorem corner_on_wall (T : Tri) (k : Fin 3) {Y : Plane} (hY0 : wallFun T k Y = 0) (hY : Y ∈ Set.range T.pts) :
    Y = T.pts k ∨ Y = T.pts (k + 1) := by
  obtain ⟨j, rfl⟩ := hY
  rw [wallFun_pts] at hY0
  have hcase : ∀ k j : Fin 3, (if k + 2 = j then (-1 : ℝ) else 0) = 0 → j = k ∨ j = k + 1 := by
    intro k j; fin_cases k <;> fin_cases j <;> simp <;> decide
  rcases hcase k j hY0 with h | h
  · left; rw [h]
  · right; rw [h]

theorem openSegment_interior_of_coords (T : Tri) {P R : Plane}
    (hP : ∀ j, 0 ≤ T.basis.coord j P) (hR : ∀ j, 0 ≤ T.basis.coord j R)
    (hpos : ∀ j, 0 < T.basis.coord j P ∨ 0 < T.basis.coord j R) :
    openSegment ℝ P R ⊆ interior T.carrier := by
  intro y hy
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hy
  rw [T.mem_interior_iff_coord_pos]
  intro j
  have hl : a • P + b • R = AffineMap.lineMap P R b := by
    rw [AffineMap.lineMap_apply]; have : a = 1 - b := by linarith
    subst this; simp; module
  have hc : T.basis.coord j (a • P + b • R) = a * T.basis.coord j P + b * T.basis.coord j R := by
    rw [hl, AffineMap.apply_lineMap]; simp [AffineMap.lineMap_apply]
    have : a = 1 - b := by linarith
    subst this; ring
  rw [hc]
  rcases hpos j with h | h
  · nlinarith [mul_pos ha h, mul_nonneg hb.le (hR j)]
  · nlinarith [mul_pos hb h, mul_nonneg ha.le (hP j)]

theorem edge_index_of_openSegment (T : Tri) {R : Plane} {k' m' : Fin 3} (hm' : m' ≠ k')
    (hseg : R ∈ openSegment ℝ (T.pts k') (T.pts m')) :
    ∃ me : Fin 3, R ∈ openSegment ℝ (T.pts me) (T.pts (me + 1)) ∧ (me = k' ∨ me + 1 = k') := by
  have e3 : ∀ x : Fin 3, x + 2 + 1 = x := by decide
  rcases fin3_cases m' k' hm' with h | h
  · exact ⟨k', by rw [← h]; exact hseg, Or.inl rfl⟩
  · refine ⟨m', ?_, Or.inr (by rw [h]; exact e3 k')⟩
    have : m' + 1 = k' := by rw [h]; exact e3 k'
    rw [this, openSegment_symm]; exact hseg

theorem beta_vertex_dist (D : CongruentDissection N) (i : Fin N) (a pa ra : Fin 3) (hpa : pa ≠ a) (hra : ra ≠ a)
    (hpr : pa ≠ ra) (h01 : mA D 0 ≠ mA D 1) (h12 : mA D 1 ≠ mA D 2)
    (hβ : (D.tile i).localAngle ((D.tile i).pts a) = mA D 1)
    (hc : dist ((D.tile i).pts a) ((D.tile i).pts pa) = dist (D.model.pts 0) (D.model.pts 1))
    (hac : dist (D.model.pts 1) (D.model.pts 2) ≠ dist (D.model.pts 0) (D.model.pts 1)) :
    dist ((D.tile i).pts a) ((D.tile i).pts ra) = dist (D.model.pts 1) (D.model.pts 2) := by
  have hinj : ∀ k, mA D k = mA D 1 → k = 1 := by
    intro k hk
    fin_cases k
    · exact absurd hk h01
    · rfl
    · exact absurd hk.symm h12
  have hed := vertex_edges D i a 1 hinj hβ
  have e12 : (1 : Fin 3) + 1 = 2 := rfl
  have e10 : (1 : Fin 3) + 2 = 0 := rfl
  rw [e12, e10] at hed
  have hall : ∀ a pa ra : Fin 3, pa ≠ a → ra ≠ a → pa ≠ ra → (pa = a + 1 ∧ ra = a + 2) ∨ (pa = a + 2 ∧ ra = a + 1) := by decide
  have hex := hall a pa ra hpa hra hpr
  rcases hex with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rcases hed with ⟨d1, d2⟩ | ⟨d1, d2⟩
    · exfalso; rw [hc] at d1; exact hac d1.symm
    · exact d2
  · rcases hed with ⟨d1, d2⟩ | ⟨d1, d2⟩
    · exact d1
    · exfalso; rw [hc] at d2; exact hac d2.symm

/-- A vertex with `beta` and an edge of length `a` (not `c`) from it ends at a `gamma` vertex. -/
theorem beta_a_edge_gamma (D : CongruentDissection N) (i : Fin N) (a x : Fin 3) (hxa : x ≠ a)
    (h01 : mA D 0 ≠ mA D 1) (h02 : mA D 0 ≠ mA D 2) (h12 : mA D 1 ≠ mA D 2)
    (hβ : (D.tile i).localAngle ((D.tile i).pts a) = mA D 1)
    (hd : dist ((D.tile i).pts a) ((D.tile i).pts x) = dist (D.model.pts 1) (D.model.pts 2))
    (hac : dist (D.model.pts 1) (D.model.pts 2) ≠ dist (D.model.pts 0) (D.model.pts 1)) :
    (D.tile i).localAngle ((D.tile i).pts x) = mA D 2 := by
  obtain ⟨σ, hang, hdd⟩ := tile_sigma D i
  have hinj : ∀ k k' : Fin 3, mA D k = mA D k' → k = k' := by
    intro k k' h
    fin_cases k <;> fin_cases k' <;> first | rfl | (exfalso; first | exact h01 h | exact h01 h.symm | exact h02 h | exact h02 h.symm | exact h12 h | exact h12 h.symm)
  have hka : σ.symm a = 1 := by
    apply hinj
    have := hang (σ.symm a)
    rw [Equiv.apply_symm_apply, hβ] at this
    exact this.symm
  have hkx : σ.symm x ≠ 1 := fun h => hxa (σ.symm.injective (h.trans hka.symm))
  have hdc := hdd 1 (σ.symm x)
  rw [show σ 1 = a by rw [← hka]; simp, Equiv.apply_symm_apply] at hdc
  have hk2 : σ.symm x = 2 := by
    generalize σ.symm x = kx at *
    fin_cases kx
    · exfalso; apply hac; rw [← hd, ← hdc]; exact dist_comm _ _
    · exact absurd rfl hkx
    · rfl
  have := hang (σ.symm x); rw [Equiv.apply_symm_apply, hk2] at this; exact this

end Erdos634.Draft.BeesonFan

#print axioms Erdos634.Draft.BeesonFan.corner_on_wall
#print axioms Erdos634.Draft.BeesonFan.openSegment_interior_of_coords
#print axioms Erdos634.Draft.BeesonFan.edge_index_of_openSegment
#print axioms Erdos634.Draft.BeesonFan.beta_vertex_dist
#print axioms Erdos634.Draft.BeesonFan.beta_a_edge_gamma
