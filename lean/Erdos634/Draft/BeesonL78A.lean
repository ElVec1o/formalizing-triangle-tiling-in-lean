import Erdos634.Draft.BeesonL75A

/-!
# Beeson 1206.1974 v7, Lemma 7.5 (i): the apex fan, `apex_alpha_tiles`, and `hb` DERIVED

NOTE, UNAUDITED.  Credit: Michael Beeson (1206.1974 v7, Cor. 7.3, Lemma 7.5), Beeson-Rosu, Zhang, Laczkovich, Paliy.
Formalization debt, not progress on the /goal outcomes.

Setting: real `CongruentDissection` with target apex `B = pts 1` of angle `tA D 1 = 2 mA 2`, `mA 1 = mA 0 + mA 2`, `mA 2` not a rational multiple of `mA 0`.
* `apex_alpha_tiles`: EVERY tile containing `B` has local angle `mA 2` there, and there are exactly TWO such tiles.
* `apex_edge_bc`: the tile edge on side `AB` ending at `B` is a `b` or a `c` edge.
* `hb_of_apex`: hence `hb`, the open `q = 0` hypothesis of `Lemma75iInputs''`: side `AB` carries an edge that is not an `a` edge.
Note: Cor. 7.3 (no `c` edge on `AB`) is NOT needed for `hb`; only `b != a` (isosceles model would force alpha = beta) and `c != a`.
No real-tiling witness (none known with irrational alpha, isosceles target).
-/

open Erdos634.Geometry Erdos634.BeesonMap22a Erdos634.BeesonFan4 Erdos634.EdgeWordConversion Erdos634.Draft.BeesonFan9 Erdos634.SideWall
  Erdos634.Draft.TheoremPConditional Erdos634.Draft.BeesonL73

namespace Erdos634.Draft.BeesonL78

variable {N : ℕ}

theorem tile_angle_le_apex (D : CongruentDissection N) (c : Fin 3) (i : Fin N) :
    (D.tile i).localAngle (D.target.pts c) ≤ tA D c := by
  classical
  have hsum := D.sum_localAngle_eq (D.target.pts c)
  rw [D.target.localAngle_vertex c] at hsum
  have := Finset.single_le_sum (f := fun i => (D.tile i).localAngle (D.target.pts c))
    (fun i _ => (D.tile i).localAngle_nonneg _) (Finset.mem_univ i)
  simp only at this
  unfold tA; linarith

/-- every tile at the apex that sees it has local angle `mA 2` -/
theorem apex_angle_two (D : CongruentDissection N) (hirr : ¬ ∃ q : ℚ, mA D 2 = (q : ℝ) * mA D 0)
    (hγ : mA D 1 = mA D 0 + mA D 2) (htA : tA D 1 = 2 * mA D 2) (i : Fin N)
    (hne : (D.tile i).localAngle (D.target.pts 1) ≠ 0) : (D.tile i).localAngle (D.target.pts 1) = mA D 2 := by
  have hle := tile_angle_le_apex D 1 i
  have hlt : tA D 1 < Real.pi := Erdos634.RouteOneVertexKill.cornerAngle_lt_pi D.target 1
  have hpi := Real.pi_pos
  rcases tile_localAngle_cases D i (D.target.pts 1) with h | h | h | h | h | h
  · exact (by have := apex_index D hirr hγ i 0 1 h htA; exact absurd this (by decide))
  · exact (by have := apex_index D hirr hγ i 1 1 h htA; exact absurd this (by decide))
  · exact h
  · exfalso; linarith
  · exfalso; linarith
  · exact absurd h hne

/-- **`apex_alpha_tiles`**: exactly two tiles meet the apex `B`, both with angle `mA 2` there. -/
theorem apex_alpha_tiles (D : CongruentDissection N) (hirr : ¬ ∃ q : ℚ, mA D 2 = (q : ℝ) * mA D 0)
    (hγ : mA D 1 = mA D 0 + mA D 2) (htA : tA D 1 = 2 * mA D 2) :
    (∀ i, (D.tile i).localAngle (D.target.pts 1) ≠ 0 → (D.tile i).localAngle (D.target.pts 1) = mA D 2) ∧
    (Finset.univ.filter (fun i : Fin N => (D.tile i).localAngle (D.target.pts 1) ≠ 0)).card = 2 := by
  classical
  have hall := apex_angle_two D hirr hγ htA
  refine ⟨hall, ?_⟩
  have hsum := D.sum_localAngle_eq (D.target.pts 1)
  rw [D.target.localAngle_vertex 1] at hsum
  have h2 : 0 < mA D 2 := Erdos634.MarchFlank.cornerAngle_pos D.model 2
  have hg : ∀ i, (D.tile i).localAngle (D.target.pts 1) =
      if (D.tile i).localAngle (D.target.pts 1) ≠ 0 then mA D 2 else 0 := by
    intro i
    by_cases h : (D.tile i).localAngle (D.target.pts 1) = 0
    · simp [h]
    · simp only [ne_eq, h, not_false_eq_true, if_true]; exact hall i h
  have hs : ∑ i, (D.tile i).localAngle (D.target.pts 1) =
      ((Finset.univ.filter (fun i : Fin N => (D.tile i).localAngle (D.target.pts 1) ≠ 0)).card : ℝ) * mA D 2 := by
    rw [Finset.sum_congr rfl (fun i _ => hg i), ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have htA' : (∑ i, (D.tile i).localAngle (D.target.pts 1)) = 2 * mA D 2 := by
    rw [hsum]; exact htA
  rw [hs] at htA'
  have : ((Finset.univ.filter (fun i : Fin N => (D.tile i).localAngle (D.target.pts 1) ≠ 0)).card : ℝ) = 2 := by
    nlinarith
  exact_mod_cast this

theorem model_dist_two (D : CongruentDissection N) (u : Fin 3) (hu : u ≠ 2) :
    dist (D.model.pts 2) (D.model.pts u) = sideLen D 1 ∨ dist (D.model.pts 2) (D.model.pts u) = sideLen D 2 := by
  fin_cases u
  · right; unfold sideLen; rfl
  · left; unfold sideLen; exact dist_comm _ _
  · exact absurd rfl hu

/-- **The edge on `AB` ending at the apex `B` is a `b` or `c` edge.** -/
theorem apex_edge_bc (D : CongruentDissection N) (hirr : ¬ ∃ q : ℚ, mA D 2 = (q : ℝ) * mA D 0)
    (hγ : mA D 1 = mA D 0 + mA D 2) (htA : tA D 1 = 2 * mA D 2) :
    ∃ e : Fin N × Fin 3, OnSide D 0 e ∧ (elen D e = sideLen D 1 ∨ elen D e = sideLen D 2) := by
  classical
  obtain ⟨e, he, hV⟩ := edge_at_corner D 0 (V := D.target.pts 1) (Or.inr rfl)
  refine ⟨e, he, ?_⟩
  obtain ⟨σ, hσ, hd⟩ := Erdos634.Draft.BeesonFan.tile_sigma D e.1
  obtain ⟨v, hv, hve⟩ : ∃ v : Fin 3, (D.tile e.1).pts v = D.target.pts 1 ∧ (v = e.2 ∨ v = e.2 + 1) := by
    rcases hV with h | h
    · exact ⟨e.2, h.symm, Or.inl rfl⟩
    · exact ⟨e.2 + 1, h.symm, Or.inr rfl⟩
  have hmem : D.target.pts 1 ∈ (D.tile e.1).carrier := by
    rw [← hv]; exact subset_convexHull ℝ _ ⟨v, rfl⟩
  have hne0 := Erdos634.MarchFlank.localAngle_ne_zero_of_mem (D.tile e.1) hmem
  have hang : (D.tile e.1).localAngle ((D.tile e.1).pts v) = mA D 2 := by
    rw [hv]; exact apex_angle_two D hirr hγ htA e.1 hne0
  have h0 : 0 < mA D 0 := Erdos634.MarchFlank.cornerAngle_pos D.model 0
  have hd10 : mA D 1 ≠ mA D 2 := by
    have : 0 < mA D 0 := h0
    intro h; linarith
  have hd20 : mA D 0 ≠ mA D 2 := fun h => hirr ⟨1, by simpa using h.symm⟩
  have hvσ : v = σ 2 := by
    obtain ⟨m, rfl⟩ := σ.surjective v
    rw [hσ m] at hang
    have : m = 2 := by
      fin_cases m
      · exact absurd hang hd20
      · exact absurd hang hd10
      · rfl
    rw [this]
  have hidx : e.2 = v ∨ e.2 = v + 2 := edge_idx v e.2 hve
  unfold elen
  rcases hidx with h | h
  · rw [h]
    set u := σ.symm (v + 1) with hu
    have hσu : σ u = v + 1 := σ.apply_symm_apply _
    have hu2 : u ≠ 2 := fun h' => by rw [h', ← hvσ] at hσu; exact fin3_facts.1 v hσu
    rw [← hσu, hvσ, ← hd 2 u]
    exact model_dist_two D u hu2
  · rw [h, fin3_facts.2.2.2.1]
    set w := σ.symm (v + 2) with hw
    have hσw : σ w = v + 2 := σ.apply_symm_apply _
    have hw2 : w ≠ 2 := fun h' => by rw [h', ← hvσ] at hσw; exact fin3_facts.2.1 v hσw
    rw [← hσw, hvσ, ← hd w 2, dist_comm]
    exact model_dist_two D w hw2

/-- `b != a` : an isosceles model right triangle would force `mA 0 = mA 2`. -/
theorem sideLen_one_ne_zero (D : CongruentDissection N) (hirr : ¬ ∃ q : ℚ, mA D 2 = (q : ℝ) * mA D 0) :
    sideLen D 1 ≠ sideLen D 0 := by
  intro h
  apply hirr
  refine ⟨1, ?_⟩
  have hi : dist (D.model.pts 1) (D.model.pts 0) = dist (D.model.pts 1) (D.model.pts 2) := by
    rw [dist_comm]; exact h.symm
  have := EuclideanGeometry.angle_eq_angle_of_dist_eq hi
  have e0 : mA D 0 = EuclideanGeometry.angle (D.model.pts 1) (D.model.pts 0) (D.model.pts 2) := rfl
  have e2 : mA D 2 = EuclideanGeometry.angle (D.model.pts 0) (D.model.pts 2) (D.model.pts 1) := rfl
  rw [e2, EuclideanGeometry.angle_comm, ← this, ← e0]; simp

/-- **`hb` of `Lemma75iInputs''`, derived from the apex fan.** -/
theorem hb_of_apex (D : CongruentDissection N) (hirr : ¬ ∃ q : ℚ, mA D 2 = (q : ℝ) * mA D 0)
    (hγ : mA D 1 = mA D 0 + mA D 2) (htA : tA D 1 = 2 * mA D 2)
    (hpy : sideLen D 0 ^ 2 + sideLen D 1 ^ 2 = sideLen D 2 ^ 2) :
    ∃ e, OnSide D 0 e ∧ elen D e ≠ sideLen D 0 := by
  obtain ⟨e, he, h⟩ := apex_edge_bc D hirr hγ htA
  refine ⟨e, he, ?_⟩
  have hb : 0 < sideLen D 1 := by
    have : D.model.pts 1 ≠ D.model.pts 2 := fun h => by
      have := D.model.indep.injective h; exact absurd this (by decide)
    exact dist_pos.mpr this
  have hca : sideLen D 2 ≠ sideLen D 0 := by
    intro h'; rw [h'] at hpy; nlinarith
  rcases h with h | h
  · rw [h]; exact sideLen_one_ne_zero D hirr
  · rw [h]; exact hca

end Erdos634.Draft.BeesonL78

#print axioms Erdos634.Draft.BeesonL78.apex_alpha_tiles
#print axioms Erdos634.Draft.BeesonL78.apex_edge_bc
#print axioms Erdos634.Draft.BeesonL78.hb_of_apex
