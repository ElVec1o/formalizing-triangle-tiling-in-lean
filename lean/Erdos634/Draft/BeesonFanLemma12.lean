import Erdos634.Draft.BeesonFanVertex
import Erdos634.Draft.BeesonColoring3Parity

/-!
# VertexFan, part 3: consumer 1, Beeson Lemma 12 "edges at `v` = tiles at `v` (+ 1)" as a geometric statement

NOTE, UNAUDITED.  Credit: Michael Beeson (arXiv 1206.2229 v4, Lemmas 10 and 12), Laczkovich (DCG 48 (2012), Sect. 4), Beeson-Zhang.
Formalization debt, not progress on the /goal outcomes.

`BeesonColoring3Parity` formalized the ARITHMETIC of Lemma 12 (`edgeCnt`, six vertex types, parity) and named as a gap the geometric
statement "number of edge segments at `v` = number of tiles at `v` (+1)".  Here, for a vertex `v` of a `CongruentDissection` in the
INTERIOR of the target (angle sum `2 pi`), the number of distinct edge rays (spokes) of the fan at `v` equals `edgeCnt (vecAt D alpha beta v)`
(`interior_spokes_eq_edgeCnt`), hence is even (`interior_spokes_even`).  Together with `BeesonColoring3Parity.lemma12_even_edges` this
discharges the interior-vertex half of printed Lemma 12, first paragraph, geometrically.  The boundary-vertex half (angle sum `pi`,
spokes = tiles + 1) needs the side version `side_fan_spokes` and the count of straight tiles; NOT here, see PROGRESS_FAN.md.
-/

open scoped Classical

namespace Erdos634.Draft.BeesonFan

open Erdos634.Geometry Erdos634.Draft.LaczFormal.Graph Erdos634.BeesonColoring Erdos634.BeesonColoring3

variable {N : ℕ}

/-- At a tiling vertex in the interior of the target every tile either contains `V` and has positive local angle, or misses it. -/
theorem tile_angle_dichotomy (D : Dissection N) (V : Plane) (hV : V ∈ interior D.target.carrier)
    (hvert : ∃ i k, (D.tile i).pts k = V) (i : Fin N) :
    (V ∈ (D.tile i).carrier ∧ 0 < (D.tile i).localAngle V) ∨
      (V ∉ (D.tile i).carrier ∧ (D.tile i).localAngle V = 0) := by
  by_cases hi : V ∈ (D.tile i).carrier
  · left
    refine ⟨hi, ?_⟩
    obtain ⟨p, q, e, hok, hloc, hwd, -⟩ := interior_fan_spokes D V hV hvert
    have := wd_pos (hok ⟨i, hi⟩)
    rw [hwd ⟨i, hi⟩] at this
    exact this
  · exact Or.inr ⟨hi, Tri.localAngle_eq_zero_of_not_mem _ hi⟩

/-- The number of tiles at `V` splits by local angle. -/
theorem card_atV_interior (D : CongruentDissection N) (α β γ : ℝ)
    (hmα : cornerAngle (D.model.pts 1) (D.model.pts 0) (D.model.pts 2) = α)
    (hmβ : cornerAngle (D.model.pts 2) (D.model.pts 1) (D.model.pts 0) = β)
    (hmγ : cornerAngle (D.model.pts 0) (D.model.pts 2) (D.model.pts 1) = γ)
    (hαβ : α ≠ β) (hαγ : α ≠ γ) (hβγ : β ≠ γ) (hαπ : α ≠ Real.pi) (hβπ : β ≠ Real.pi) (hγπ : γ ≠ Real.pi)
    (hα0 : α ≠ 0) (hβ0 : β ≠ 0) (hγ0 : γ ≠ 0)
    {v : Plane} (hv : v ∈ interior D.target.carrier) (j : Fin N) (m : Fin 3) (hjm : (D.tile j).pts m = v) :
    Fintype.card (AtV D.toDissection v) =
      ({i | (D.tile i).localAngle v = α} : Finset (Fin N)).card +
      ({i | (D.tile i).localAngle v = β} : Finset (Fin N)).card +
      ({i | (D.tile i).localAngle v = γ} : Finset (Fin N)).card +
      ({i | (D.tile i).localAngle v = Real.pi} : Finset (Fin N)).card := by
  have hvert : ∃ i k, (D.toDissection.tile i).pts k = v := ⟨j, m, hjm⟩
  have hc : Fintype.card (AtV D.toDissection v) =
      (Finset.univ.filter fun i : Fin N => v ∈ (D.tile i).carrier).card := by
    unfold AtV
    exact Fintype.card_subtype _
  rw [hc]
  have hmem : ∀ i ∈ Finset.univ.filter (fun i : Fin N => v ∈ (D.tile i).carrier),
      (D.tile i).localAngle v ∈ ({α, β, γ, Real.pi} : Finset ℝ) := by
    intro i hi
    have hi' := (Finset.mem_filter.mp hi).2
    have h5 := congruentDissection_localAngle_mem_at_corner D α β γ hmα hmβ hmγ j m hjm i
    have hpos : 0 < (D.tile i).localAngle v := by
      rcases tile_angle_dichotomy D.toDissection v hv hvert i with h | h
      · exact h.2
      · exact absurd hi' h.1
    simp only [Finset.mem_insert, Finset.mem_singleton] at h5 ⊢
    rcases h5 with h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
    · exact absurd h hpos.ne'
  rw [Finset.card_eq_sum_card_fiberwise hmem]
  have hfib : ∀ b : ℝ, b ≠ 0 →
      (Finset.univ.filter (fun i : Fin N => v ∈ (D.tile i).carrier)).filter (fun i => (D.tile i).localAngle v = b)
        = ({i | (D.tile i).localAngle v = b} : Finset (Fin N)) := by
    intro b hb
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · exact fun h => h.2
    · intro h
      refine ⟨?_, h⟩
      by_contra hn
      exact hb (h.symm.trans (Tri.localAngle_eq_zero_of_not_mem _ hn))
  have hπ0 : Real.pi ≠ 0 := Real.pi_pos.ne'
  rw [Finset.sum_insert (by simp [hαβ, hαγ, hαπ]), Finset.sum_insert (by simp [hβγ, hβπ]),
    Finset.sum_pair hγπ, hfib α hα0, hfib β hβ0, hfib γ hγ0, hfib _ hπ0]
  ring

/-- **Consumer 1 (interior vertices).**  At a vertex `v` of a `CongruentDissection` in the interior of the target there is a fan
whose number of distinct edge rays is the printed edge count `edgeCnt (vecAt D alpha beta v)` of Beeson's Lemma 12, and the fan
angles add to `2 pi`; consecutive tiles share a segment. -/
theorem interior_spokes_eq_edgeCnt {N : ℕ} (D : CongruentDissection N) {α β a b c : ℝ}
    (hirr : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi) (hrel : 3 * α + 2 * β = Real.pi)
    (h : D.model.ThreeAlphaData α β a b c)
    {v : Plane} (hvc : v ∈ cornerPts D.toDissection) (hint : v ∈ interior D.target.carrier) :
    ∃ (p q : AtV D.toDissection v → V2) (e : ℕ → AtV D.toDissection v),
      (∀ s, SecOK (p s) (q s)) ∧ (∀ n, Par (p (e (n + 1))) (q (e n))) ∧
      ∑ s, wd (p s) (q s) = 2 * Real.pi ∧
      (spokes p q).card = edgeCnt (vecAt D α β v) := by
  obtain ⟨ha, hb, -, hαpos, hβpos⟩ := model_abc_pos h
  obtain ⟨σ, hmα, hmβ, hmγ⟩ := relabelled D h
  set D' := D.relabelModel σ with hD'
  have hπ := Real.pi_pos
  have hαβ : α ≠ β := fun e => hirr ⟨1 / 5, by push_cast; linarith⟩
  have hαγ : α ≠ 2 * α + β := by intro e; linarith
  have hαπ : α ≠ Real.pi := by intro e; linarith
  have hα2π : α ≠ 2 * Real.pi := by intro e; linarith
  have hα0 : α ≠ 0 := hαpos.ne'
  have hβγ : β ≠ 2 * α + β := by intro e; linarith
  have hβπ : β ≠ Real.pi := by intro e; linarith
  have hβ2π : β ≠ 2 * Real.pi := by intro e; linarith
  have hβ0 : β ≠ 0 := hβpos.ne'
  have hγπ : 2 * α + β ≠ Real.pi := by intro e; linarith
  have hγ2π : 2 * α + β ≠ 2 * Real.pi := by intro e; linarith
  have hγ0 : 2 * α + β ≠ 0 := by intro e; linarith
  have hπ2π : Real.pi ≠ 2 * Real.pi := by intro e; linarith
  have hπ0 : Real.pi ≠ 0 := hπ.ne'
  have h2π0 : 2 * Real.pi ≠ 0 := by intro e; linarith
  obtain ⟨j', -, hj⟩ := Finset.mem_biUnion.mp hvc
  obtain ⟨m, -, hm⟩ := Finset.mem_image.mp hj
  have hvert : ∃ i k, (D.toDissection.tile i).pts k = v := ⟨j', m, hm⟩
  obtain ⟨p, q, e, hok, -, -, hpar, -, -, -, hcard, hsum, -⟩ :=
    interior_fan_spokes D.toDissection v hint hvert
  refine ⟨p, q, e, hok, hpar, hsum, ?_⟩
  rw [hcard]
  refine (card_atV_interior D' α β (2 * α + β) hmα hmβ hmγ hαβ hαγ hβγ hαπ hβπ hγπ hα0 hβ0 hγ0 hint j' m hm).trans ?_
  have fig := congruentDissection_interior_figure_at_corner D' α β (2 * α + β) hαβ hαγ hαπ hα2π
    hα0 hβγ hβπ hβ2π hβ0 hγπ hγ2π hγ0 hπ2π hπ0 h2π0 hmα hmβ hmγ rfl hrel hirr hint j' m hm
  rcases fig with ⟨e0, ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩⟩ | ⟨e0, ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩⟩ <;>
    (unfold vecAt edgeCnt; erw [e0, e1, e2, e3]; norm_num)

theorem interior_spokes_even {N : ℕ} (D : CongruentDissection N) {α β a b c : ℝ}
    (hirr : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi) (hrel : 3 * α + 2 * β = Real.pi)
    (h : D.model.ThreeAlphaData α β a b c)
    (hns : ¬ Triple3 (D.target.angleAt 0) (D.target.angleAt 1) (D.target.angleAt 2) α β (2 * α + β))
    {v : Plane} (hvc : v ∈ cornerPts D.toDissection) (hint : v ∈ interior D.target.carrier) :
    ∃ (p q : AtV D.toDissection v → V2), Even (spokes p q).card := by
  obtain ⟨p, q, -, -, -, -, hc⟩ := interior_spokes_eq_edgeCnt D hirr hrel h hvc hint
  have hnot : v ∉ Set.range D.target.pts := by
    rintro ⟨k, rfl⟩
    exact Erdos634.Geometry.Dissection.target_vertex_not_interior D.target k hint
  refine ⟨p, q, ?_⟩
  rw [hc]
  exact edgeCnt_even_of_type _ ((lemma10 D hirr hrel h hns).1 v hvc hnot)

/-- A non-vertex frontier point of a triangle has exactly one vanishing barycentric coordinate. -/
theorem frontier_edge_coords (T : Tri) {p : Plane} (hp : p ∈ frontier T.carrier) (hv : p ∉ Set.range T.pts) :
    ∃ k, T.basis.coord k p = 0 ∧ ∀ j, j ≠ k → 0 < T.basis.coord j p := by
  have hv' : ∀ k, p ≠ T.pts k := fun k h => hv ⟨k, h.symm⟩
  have hcar : p ∈ T.carrier := by
    have h1 : p ∈ closure T.carrier := frontier_subset_closure hp
    rwa [T.isCompact.isClosed.closure_eq] at h1
  rcases T.classify hv' with hpos | h | ⟨k, hkneg⟩
  · exact absurd ((T.mem_interior_iff_coord_pos p).mpr hpos) (fun h => hp.2 h)
  · exact h
  · rw [T.carrier_eq_nonneg_coord] at hcar
    exact absurd (hcar k) (not_le.mpr hkneg)

/-- **Consumer 1 (vertices on a side of the target).**  At a vertex `v` on a side of the target (angle sum `pi`) there is a fan whose
spokes number `edgeCnt (vecAt D alpha beta v)` = tiles + 1 (Beeson's Lemma 12), the fan angles add to `pi`. -/
theorem side_spokes_eq_edgeCnt {N : ℕ} (D : CongruentDissection N) {α β a b c : ℝ}
    (hirr : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi) (hrel : 3 * α + 2 * β = Real.pi)
    (h : D.model.ThreeAlphaData α β a b c)
    {v : Plane} (hvc : v ∈ cornerPts D.toDissection) (hfr : v ∈ frontier D.target.carrier)
    (hnv : v ∉ Set.range D.target.pts) :
    ∃ (p q : AtV D.toDissection v → V2),
      (∀ s, SecOK (p s) (q s)) ∧ ∑ s, wd (p s) (q s) = Real.pi ∧
      (spokes p q).card = edgeCnt (vecAt D α β v) := by
  obtain ⟨ha, hb, -, hαpos, hβpos⟩ := model_abc_pos h
  obtain ⟨σ, hmα, hmβ, hmγ⟩ := relabelled D h
  set D' := D.relabelModel σ with hD'
  have hπ := Real.pi_pos
  have hαβ : α ≠ β := fun e => hirr ⟨1 / 5, by push_cast; linarith⟩
  have hαγ : α ≠ 2 * α + β := by intro e; linarith
  have hαπ : α ≠ Real.pi := by intro e; linarith
  have hα0 : α ≠ 0 := hαpos.ne'
  have hβγ : β ≠ 2 * α + β := by intro e; linarith
  have hβπ : β ≠ Real.pi := by intro e; linarith
  have hβ0 : β ≠ 0 := hβpos.ne'
  have hγπ : 2 * α + β ≠ Real.pi := by intro e; linarith
  have hγ0 : 2 * α + β ≠ 0 := by intro e; linarith
  have hπ0 : Real.pi ≠ 0 := hπ.ne'
  obtain ⟨j', -, hj⟩ := Finset.mem_biUnion.mp hvc
  obtain ⟨m, -, hm⟩ := Finset.mem_image.mp hj
  have hvert : ∃ i k, (D.toDissection.tile i).pts k = v := ⟨j', m, hm⟩
  obtain ⟨mm, h0, hpos⟩ := frontier_edge_coords D.target hfr hnv
  obtain ⟨pT, p, q, e, hpT, hok, hloc, hwd, -, hcard, hsum⟩ :=
    side_fan_spokes D.toDissection v mm h0 hpos hvert
  refine ⟨p, q, hok, hsum, ?_⟩
  rw [hcard]
  have hc : Fintype.card (AtV D.toDissection v) =
      (Finset.univ.filter fun i : Fin N => v ∈ (D.tile i).carrier).card := by
    unfold AtV
    exact Fintype.card_subtype _
  have hdich : ∀ i : Fin N, v ∈ (D.tile i).carrier → 0 < (D.tile i).localAngle v := by
    intro i hi
    have := wd_pos (hok ⟨i, hi⟩)
    rw [hwd ⟨i, hi⟩] at this
    exact this
  have hmemc : ∀ i ∈ Finset.univ.filter (fun i : Fin N => v ∈ (D.tile i).carrier),
      (D.tile i).localAngle v ∈ ({α, β, 2 * α + β, Real.pi} : Finset ℝ) := by
    intro i hi
    have hi' := (Finset.mem_filter.mp hi).2
    have h5 := congruentDissection_localAngle_mem_at_corner D' α β (2 * α + β) hmα hmβ hmγ j' m hm i
    have hpos' := hdich i hi'
    simp only [Finset.mem_insert, Finset.mem_singleton] at h5 ⊢
    rcases h5 with h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
    · exact absurd h hpos'.ne'
  have hfib : ∀ b : ℝ, b ≠ 0 →
      (Finset.univ.filter (fun i : Fin N => v ∈ (D.tile i).carrier)).filter (fun i => (D.tile i).localAngle v = b)
        = ({i | (D.tile i).localAngle v = b} : Finset (Fin N)) := by
    intro b hb
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · exact fun h => h.2
    · intro h
      refine ⟨?_, h⟩
      by_contra hn
      exact hb (h.symm.trans (Tri.localAngle_eq_zero_of_not_mem _ hn))
  -- no straight tile at `v`: its angle `pi` plus the corner angle of the tile owning `v` would exceed `pi`
  have hnopi : ({i | (D.tile i).localAngle v = Real.pi} : Finset (Fin N)).card = 0 := by
    by_contra hne
    obtain ⟨i, hi⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hne)
    have hi1 : (D.tile i).localAngle v = Real.pi := (Finset.mem_filter.mp hi).2
    have hj1 : (D.tile j').localAngle v ≠ Real.pi := by
      rw [← hm]
      have hh : (D'.tile j').localAngle ((D'.tile j').pts m) = α ∨ (D'.tile j').localAngle ((D'.tile j').pts m) = β ∨
          (D'.tile j').localAngle ((D'.tile j').pts m) = 2 * α + β :=
        localAngle_at_own_vertex_mem D' α β (2 * α + β) hmα hmβ hmγ j' m
      show (D'.tile j').localAngle ((D'.tile j').pts m) ≠ Real.pi
      rcases hh with h | h | h <;> rw [h] <;> assumption
    have hj2 : 0 < (D.tile j').localAngle v := by
      rw [← hm]
      have hin : v ∈ (D.tile j').carrier := by
        rw [← hm, Tri.carrier]; exact subset_convexHull ℝ _ ⟨m, rfl⟩
      have := hdich j' hin
      rwa [← hm] at this
    have hij : i ≠ j' := fun e => hj1 (e ▸ hi1)
    have htot := D.toDissection.sum_localAngle_eq v
    rw [D.target.localAngle_frontier hfr hnv] at htot
    have hle : ∑ k ∈ ({i, j'} : Finset (Fin N)), (D.tile k).localAngle v ≤ ∑ k, (D.tile k).localAngle v :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun k _ _ => Tri.localAngle_nonneg _ _)
    rw [Finset.sum_pair hij, htot, hi1] at hle
    linarith
  rw [hc, Finset.card_eq_sum_card_fiberwise hmemc]
  have fig := congruentDissection_boundary_figure_at_corner D' α β (2 * α + β) hαβ hαγ hαπ hα0
    hβγ hβπ hβ0 hγπ hγ0 hπ0 rfl hrel hirr hmα hmβ hmγ hfr hnv j' m hm
  rw [Finset.sum_insert (by simp [hαβ, hαγ, hαπ]), Finset.sum_insert (by simp [hβγ, hβπ]),
    Finset.sum_pair hγπ, hfib α hα0, hfib β hβ0, hfib (2 * α + β) hγ0, hfib _ hπ0, hnopi]
  rcases fig with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ <;>
    (unfold vecAt edgeCnt; erw [e1, e2, e3]; norm_num)

end Erdos634.Draft.BeesonFan

#print axioms Erdos634.Draft.BeesonFan.interior_spokes_eq_edgeCnt
#print axioms Erdos634.Draft.BeesonFan.interior_spokes_even
#print axioms Erdos634.Draft.BeesonFan.side_spokes_eq_edgeCnt
