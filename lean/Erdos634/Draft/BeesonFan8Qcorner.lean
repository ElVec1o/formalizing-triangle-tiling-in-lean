import Erdos634.Draft.BeesonFan8QcHelp
import Erdos634.Draft.BeesonFan6C1c

/-!
# SpokeLabels 8, part 16: Beeson-Rosu Lemma 31, `Q` a vertex of the target (printed Case 1: 1a, 1b, 1c)

NOTE, UNAUDITED.  Credit: Beeson-Rosu Lemma 31, Beeson 1206.2229 Lemma 8, Zhang, Laczkovich, Paliy.  Formalization debt, not progress on the /goal outcomes.

No corner fan is needed: `edge_neighbor` at the corner `Q` already gives, when `R` is not on the frontier, a second tile with an edge along `QR` (the printed Tile 4); its angle at `Q` is not `gamma`
(printed (iii)) and not `pi`, so it is `alpha` or `beta`.  `alpha`, or `beta` with the `c` edge along `QR`: `R` is inside that edge (`lemma31_close_interior`); `beta` with the `a` edge: `gamma` at `R`
(`case1c_close`, with `hnob` from `hnob_noncorner` because `P` is not a vertex by printed (v) = `NotSingleEdge`, and (iv) = `Hyp4`).  `R` on the frontier is Case 1a (`lemma31_close_side`).
-/

open Erdos634.Geometry Erdos634.BeesonMap22a Erdos634.SideWall Erdos634.Draft.LaczFormal.Graph

namespace Erdos634.Draft.BeesonFan

variable {N : ℕ}

/-- printed (iv): neither of `a`, `b` is an integer multiple of the other, or neither corner of the side carries two equal `alpha`/`beta` angles -/
def Hyp4 (D : CongruentDissection N) (k : Fin 3) : Prop :=
  ((¬ ∃ n : ℕ, dist (D.model.pts 0) (D.model.pts 2) = n * dist (D.model.pts 1) (D.model.pts 2)) ∧
    (¬ ∃ n : ℕ, dist (D.model.pts 1) (D.model.pts 2) = n * dist (D.model.pts 0) (D.model.pts 2))) ∨
  (∀ X : Plane, (X = D.target.pts k ∨ X = D.target.pts (k + 1)) → ∀ i j : Fin N, i ≠ j → ∀ v : ℝ, (v = mA D 0 ∨ v = mA D 1) →
    ¬ ((D.tile i).localAngle X = v ∧ (D.tile j).localAngle X = v))

theorem dist_ray {Q R W : Plane} {t : ℝ} (ht : 0 < t) (h : W - Q = t • (R - Q)) : dist Q W = t * dist Q R := by
  rw [dist_comm Q W, dist_comm Q R, dist_eq_norm, dist_eq_norm, h, norm_smul, Real.norm_of_nonneg ht.le]


theorem lemma31_Qcorner (hN : 0 < N) (D : CongruentDissection N) (k : Fin 3) (hγ : Real.pi / 2 < mA D 2)
    (hirr : ¬ ∃ q : ℚ, mA D 0 = (q : ℝ) * mA D 1)
    (hnoA : ∀ i, (D.tile i).localAngle (D.target.pts k) ≠ mA D 2)
    (hnoC : ∀ i, (D.tile i).localAngle (D.target.pts (k + 1)) ≠ mA D 2)
    (i₁ : Fin N) (k₁ : Fin 3)
    (hgP : wallFun D.target k ((D.tile i₁).pts k₁) = 0) (hgQ : wallFun D.target k ((D.tile i₁).pts (k₁ + 2)) = 0)
    (hgR : wallFun D.target k ((D.tile i₁).pts (k₁ + 1)) < 0)
    (hone : ∀ i j, wallFun D.target k ((D.tile i).pts j) = 0 → wallFun D.target k ((D.tile i).pts (j + 1)) = 0 →
      dist ((D.tile i).pts j) ((D.tile i).pts (j + 1)) = dist (D.model.pts 0) (D.model.pts 1) → i = i₁ ∧ j = k₁ + 2)
    (hc1 : dist ((D.tile i₁).pts (k₁ + 2)) ((D.tile i₁).pts (k₁ + 2 + 1)) = dist (D.model.pts 0) (D.model.pts 1))
    (hβ : (D.tile i₁).localAngle ((D.tile i₁).pts (k₁ + 2)) = mA D 1)
    (hQc : (D.tile i₁).pts (k₁ + 2) ∈ Set.range D.target.pts)
    (hv5 : NotSingleEdge D.toDissection k) (hiv4 : Hyp4 D k)
    (hPfr : (D.tile i₁).pts k₁ ∈ frontier D.target.carrier)
    (hab : dist (D.model.pts 1) (D.model.pts 2) < dist (D.model.pts 0) (D.model.pts 2))
    (hbc : dist (D.model.pts 0) (D.model.pts 2) < dist (D.model.pts 0) (D.model.pts 1)) : False := by
  classical
  have e3 : ∀ x : Fin 3, x + 2 + 1 = x := by decide
  have e4 : ∀ x : Fin 3, x + 2 + 2 = x + 1 := by decide
  have hα : 0 < mA D 0 := Erdos634.MarchFlank.cornerAngle_pos D.model 0
  have hβp : 0 < mA D 1 := Erdos634.MarchFlank.cornerAngle_pos D.model 1
  have hsum := mA_sum D
  have hpi := Real.pi_pos
  have h01 : mA D 0 ≠ mA D 1 := fun h => hirr ⟨1, by simp [h]⟩
  have h02 : mA D 0 ≠ mA D 2 := fun h => by linarith
  have h12 : mA D 1 ≠ mA D 2 := fun h => by linarith
  have hac : dist (D.model.pts 1) (D.model.pts 2) ≠ dist (D.model.pts 0) (D.model.pts 1) := by linarith
  have hacl : dist (D.model.pts 1) (D.model.pts 2) < dist (D.model.pts 0) (D.model.pts 1) := by linarith
  have hba : dist (D.model.pts 0) (D.model.pts 2) ≠ dist (D.model.pts 1) (D.model.pts 2) := by linarith
  have hbc' : dist (D.model.pts 0) (D.model.pts 2) ≠ dist (D.model.pts 0) (D.model.pts 1) := by linarith
  have hc1' := hc1
  rw [e3 k₁] at hc1'
  have f3 : ∀ x : Fin 3, x ≠ x + 2 ∧ x + 1 ≠ x + 2 ∧ x ≠ x + 1 := by decide
  have hpa : k₁ ≠ k₁ + 2 := (f3 k₁).1
  have hra : k₁ + 1 ≠ k₁ + 2 := (f3 k₁).2.1
  have hpr : k₁ ≠ k₁ + 1 := (f3 k₁).2.2
  obtain ⟨hαP, hγR, hb⟩ := beta_c_edge D i₁ (k₁ + 2) k₁ (k₁ + 1) hpa hra hpr h01 h02 h12 hβ hc1' hac
  have hdQR := beta_vertex_dist D i₁ (k₁ + 2) k₁ (k₁ + 1) hpa hra hpr h01 h12 hβ hc1' hac
  obtain ⟨f, c, hf, hfc, hfq⟩ := exists_line_functional (D.tile i₁) (k₁ + 2)
  have hP : f ((D.tile i₁).pts k₁) = c := hfc k₁ hpa
  have hR : f ((D.tile i₁).pts (k₁ + 1)) = c := hfc (k₁ + 1) hra
  have hle1 : ∀ j, f ((D.tile i₁).pts j) ≤ c := by
    intro j
    by_cases hj : j = k₁ + 2
    · rw [hj, hfq]; linarith
    · rw [hfc j hj]
  have hPγ := Erdos634.BeesonFan6.hPgamma_31 hN D k hγ hnoA hnoC i₁ k₁ f c hf hP hR hgP hgQ hgR hγR hc1 hone
  have hcarr : ∀ (i : Fin N) (j : Fin 3), (D.tile i).pts j ∈ D.target.carrier := by
    intro i j; rw [← D.covers]; exact Set.mem_iUnion.mpr ⟨i, pts_mem_carrier _ j⟩
  -- P is not a vertex (printed (v))
  have hPnc : (D.tile i₁).pts k₁ ∉ Set.range D.target.pts := fun hPc =>
    hnob_corner_false D.toDissection k hv5 i₁ k₁ hgP hgQ hPc hQc (fun h => hpa ((D.tile i₁).indep.injective h))
  have hwc : ∀ y, wallFun D.target k y = 0 → D.target.basis.coord (k + 2) y = 0 := by
    intro y hy
    have : -(D.target.basis.coord (k + 2) y) = 0 := hy
    linarith
  have hRpos : 0 < D.target.basis.coord (k + 2) ((D.tile i₁).pts (k₁ + 1)) := by
    have : -(D.target.basis.coord (k + 2) ((D.tile i₁).pts (k₁ + 1))) < 0 := hgR
    linarith
  have hnn : ∀ y, y ∈ D.target.carrier → ∀ j, 0 ≤ D.target.basis.coord j y := by
    intro y hy j; rw [D.target.carrier_eq_nonneg_coord] at hy; exact hy j
  have hint : openSegment ℝ ((D.tile i₁).pts k₁) ((D.tile i₁).pts (k₁ + 1)) ⊆ interior D.target.carrier := by
    refine openSegment_interior_of_coords D.target (hnn _ (hcarr i₁ k₁)) (hnn _ (hcarr i₁ (k₁ + 1))) (fun j => ?_)
    by_cases hj : j = k + 2
    · subst hj; exact Or.inr hRpos
    · left
      rcases (hnn _ (hcarr i₁ k₁) j).lt_or_eq with h | h
      · exact h
      · exfalso; exact hPnc (vertex_of_two_zero D.target (Ne.symm hj) (hwc _ hgP) h.symm)
  -- the closing step when R lies in the open edge of another tile
  have close : ∀ (j : Fin N) (k' m' : Fin 3), (D.tile j).pts k' = (D.tile i₁).pts (k₁ + 2) → m' ≠ k' →
      (D.tile i₁).pts (k₁ + 1) ∈ openSegment ℝ ((D.tile j).pts k') ((D.tile j).pts m') →
      (D.tile i₁).pts (k₁ + 1) ∈ interior D.target.carrier → False := by
    intro j k' m' hk' hm' hseg hRint
    obtain ⟨me, hRk, hme⟩ := edge_index_of_openSegment (D.tile j) hm' hseg
    have hfQ : f ((D.tile j).pts k') = c - 1 := by rw [hk']; exact hfq
    refine Erdos634.BeesonFan6.lemma31_close_interior D hγ i₁ k₁ f c hf hle1 hP hR hb hint hPfr hRint hγR j me hRk ?_ hPγ
    rintro ⟨h1, h2⟩
    rcases hme with h | h
    · rw [h, hfQ] at h1; linarith
    · rw [h, hfQ] at h2; linarith
  by_cases hRfr : (D.tile i₁).pts (k₁ + 1) ∈ frontier D.target.carrier
  · exact Erdos634.BeesonFan6.lemma31_close_side D hγ i₁ k₁ f c hf hle1 hP hR hb hint hPfr hRfr hγR hPγ
  have hRint : (D.tile i₁).pts (k₁ + 1) ∈ interior D.target.carrier := by
    by_contra hn; exact hRfr ⟨subset_closure (hcarr i₁ (k₁ + 1)), hn⟩
  rcases edge_neighbor D.toDissection i₁ (k₁ + 2) (k₁ + 1) (Or.inr (e4 k₁).symm) with hfr | ⟨j, hji, hQj, hcase⟩
  · exact absurd hfr hRfr
  rcases hcase with ⟨k', m', hk', hm', t, ht, hW⟩ | hπ
  swap
  · -- angle pi at a corner is impossible: it plus beta exceeds pi
    have hfr1 : (D.tile i₁).pts (k₁ + 2) ∈ frontier D.target.carrier := by
      refine ⟨subset_closure (hcarr i₁ _), fun hint' => ?_⟩
      have := (D.target.mem_interior_iff_coord_pos _).mp hint' (k + 2)
      rw [hwc _ hgQ] at this; exact lt_irrefl _ this
    have := Erdos634.BeesonFan6.pair_le_pi_frontier D.toDissection hfr1 hji
    rw [hπ, hβ] at this; linarith
  -- the angle of tile j at Q
  obtain ⟨σ, hang, -⟩ := tile_sigma D j
  have hk0 : ∃ k0 : Fin 3, (D.tile j).localAngle ((D.tile j).pts k') = mA D k0 :=
    ⟨σ.symm k', by have := hang (σ.symm k'); rwa [Equiv.apply_symm_apply] at this⟩
  obtain ⟨k0, hk0⟩ := hk0
  have hnogamma : (D.tile j).localAngle ((D.tile j).pts k') ≠ mA D 2 := by
    rw [hk']
    rcases corner_on_wall D.target k hgQ hQc with h | h
    · rw [h]; exact hnoA j
    · rw [h]; exact hnoC j
  have hRd : dist ((D.tile j).pts k') ((D.tile i₁).pts (k₁ + 1)) = dist (D.model.pts 1) (D.model.pts 2) := by
    rw [hk']; exact hdQR
  have hW' : (D.tile j).pts m' - (D.tile j).pts k' = t • ((D.tile i₁).pts (k₁ + 1) - (D.tile j).pts k') := by
    rw [hk']; exact hW
  fin_cases k0
  · -- alpha
    have hseg := neighbor_alpha_R_in_edge D j k' m' h01 h02 hk0 hm' ht hW' hRd hab hacl
    exact close j k' m' hk' hm' hseg hRint
  · -- beta: edges a and c
    have hinj : ∀ x, mA D x = mA D 1 → x = 1 := by
      intro x hx; fin_cases x
      · exact absurd hx h01
      · rfl
      · exact absurd hx.symm h12
    have hed := vertex_edges D j k' 1 hinj hk0
    have e12 : (1 : Fin 3) + 1 = 2 := rfl
    have e10 : (1 : Fin 3) + 2 = 0 := rfl
    rw [e12, e10] at hed
    have hdW : dist ((D.tile j).pts k') ((D.tile j).pts m') = dist (D.model.pts 1) (D.model.pts 2) ∨
        dist ((D.tile j).pts k') ((D.tile j).pts m') = dist (D.model.pts 1) (D.model.pts 0) := by
      rcases fin3_cases m' k' hm' with h | h
      · rw [h]; rcases hed with ⟨d1, -⟩ | ⟨d1, -⟩
        · exact Or.inl d1
        · exact Or.inr d1
      · rw [h]; rcases hed with ⟨-, d2⟩ | ⟨-, d2⟩
        · exact Or.inr d2
        · exact Or.inl d2
    have hdr := dist_ray ht hW'
    rcases hdW with hdW | hdW
    · -- the a edge: W = R, gamma at R
      have ht1 : t = 1 := by
        have ha0 : 0 < dist (D.model.pts 1) (D.model.pts 2) :=
          dist_pos.mpr (fun h' => by have := D.model.indep.injective h'; exact absurd this (by decide))
        rw [hdW, hRd] at hdr
        nlinarith
      rw [ht1, one_smul] at hW'
      have hWR : (D.tile j).pts m' = (D.tile i₁).pts (k₁ + 1) := by
        have : (D.tile j).pts m' - (D.tile j).pts k' = (D.tile i₁).pts (k₁ + 1) - (D.tile j).pts k' := hW'
        exact sub_left_injective this
      have hxa : m' ≠ k' := hm'
      have hγj := beta_a_edge_gamma D j k' m' hxa h01 h02 h12 hk0 hdW hac
      rw [hWR] at hγj
      -- Tile 0 at P by fact (A)
      have hPA : (D.tile i₁).pts k₁ ≠ D.target.pts k := fun h => hPnc ⟨k, h.symm⟩
      have hPC : (D.tile i₁).pts k₁ ≠ D.target.pts (k + 1) := fun h => hPnc ⟨k + 1, h.symm⟩
      obtain ⟨i0, j0, -, -, -, -, hang0, -, -⟩ :=
        Erdos634.BeesonFan6.fact_A hN D k hγ hnoA hnoC i₁ (k₁ + 2) ⟨hgQ, by rw [e3 k₁]; exact hgP⟩ hone hc1
          (X := (D.tile i₁).pts k₁) (Or.inr (by rw [e3 k₁])) hPA hPC
      have hnob := hnob_noncorner D i₁ k₁ f c hf hle1 hb hba hbc' hPfr hPnc hγR i0 hang0 hγ hirr hPγ
      have hiv : ¬ ∃ n : ℕ, dist (D.model.pts 0) (D.model.pts 2) = n * dist (D.model.pts 1) (D.model.pts 2) := by
        rcases hiv4 with ⟨h, -⟩ | h
        · exact h
        · exfalso
          have hcor : (D.tile i₁).pts (k₁ + 2) = D.target.pts k ∨ (D.tile i₁).pts (k₁ + 2) = D.target.pts (k + 1) :=
            corner_on_wall D.target k hgQ hQc
          have hβj : (D.tile j).localAngle ((D.tile i₁).pts (k₁ + 2)) = mA D 1 := by rw [← hk']; exact hk0
          exact h _ hcor i₁ j hji.symm (mA D 1) (Or.inr rfl) ⟨hβ, hβj⟩
      exact Erdos634.BeesonFan6.case1c_close D hγ i₁ k₁ f c hf hle1 hP hR hb hint hPfr hRint hγR j hji hγj
        hnob hiv
    · -- the c edge: R lies inside it
      have hlen : dist ((D.tile j).pts k') ((D.tile i₁).pts (k₁ + 1)) < dist ((D.tile j).pts k') ((D.tile j).pts m') := by
        rw [hRd, hdW, dist_comm (D.model.pts 1) (D.model.pts 0)]; exact hacl
      have hQR : (D.tile j).pts k' ≠ (D.tile i₁).pts (k₁ + 1) := by
        intro h; rw [h, dist_self] at hRd
        have : 0 < dist (D.model.pts 1) (D.model.pts 2) :=
          dist_pos.mpr (fun h' => by have := D.model.indep.injective h'; exact absurd this (by decide))
        linarith
      have hseg := Erdos634.BeesonFan6.lemma31_R_in_edge hQR ⟨t, ht, hW'⟩ hlen
      exact close j k' m' hk' hm' hseg hRint
  · -- gamma: excluded by (iii)
    exact absurd hk0 hnogamma



theorem lemma31_Qcorner_end (hN : 0 < N) (D : CongruentDissection N) (k : Fin 3) (hγ : Real.pi / 2 < mA D 2)
    (hirr : ¬ ∃ q : ℚ, mA D 0 = (q : ℝ) * mA D 1)
    (hnoA : ∀ i, (D.tile i).localAngle (D.target.pts k) ≠ mA D 2)
    (hnoC : ∀ i, (D.tile i).localAngle (D.target.pts (k + 1)) ≠ mA D 2)
    (i₁ : Fin N) (k₁ : Fin 3)
    (hgP : wallFun D.target k ((D.tile i₁).pts k₁) = 0) (hgQ : wallFun D.target k ((D.tile i₁).pts (k₁ + 2)) = 0)
    (hgR : wallFun D.target k ((D.tile i₁).pts (k₁ + 1)) < 0)
    (hone : ∀ i j, wallFun D.target k ((D.tile i).pts j) = 0 → wallFun D.target k ((D.tile i).pts (j + 1)) = 0 →
      dist ((D.tile i).pts j) ((D.tile i).pts (j + 1)) = dist (D.model.pts 0) (D.model.pts 1) → i = i₁ ∧ j = k₁ + 2)
    (hc1 : dist ((D.tile i₁).pts (k₁ + 2)) ((D.tile i₁).pts (k₁ + 2 + 1)) = dist (D.model.pts 0) (D.model.pts 1))
    (hβ : (D.tile i₁).localAngle ((D.tile i₁).pts k₁) = mA D 1)
    (hQc : (D.tile i₁).pts k₁ ∈ Set.range D.target.pts)
    (hv5 : NotSingleEdge D.toDissection k) (hiv4 : Hyp4 D k)
    (hPfr : (D.tile i₁).pts (k₁ + 2) ∈ frontier D.target.carrier)
    (hab : dist (D.model.pts 1) (D.model.pts 2) < dist (D.model.pts 0) (D.model.pts 2))
    (hbc : dist (D.model.pts 0) (D.model.pts 2) < dist (D.model.pts 0) (D.model.pts 1)) : False := by
  classical
  have e3 : ∀ x : Fin 3, x + 2 + 1 = x := by decide
  have hτ1 : swp k₁ k₁ = k₁ + 2 := by unfold swp; exact Equiv.swap_apply_left _ _
  have hτ2 : swp k₁ (k₁ + 2) = k₁ := by unfold swp; exact Equiv.swap_apply_right _ _
  have hτ3 : swp k₁ (k₁ + 1) = k₁ + 1 := swp_one k₁
  have hT : (relabelCD D i₁ (swp k₁)).tile i₁ = relabelTri (D.tile i₁) (swp k₁) := relabelCD_tile_self D i₁ _
  have hp : ∀ j, ((relabelCD D i₁ (swp k₁)).tile i₁).pts j = (D.tile i₁).pts (swp k₁ j) := fun j => by rw [hT]; rfl
  have hang : ∀ i X, ((relabelCD D i₁ (swp k₁)).tile i).localAngle X = (D.tile i).localAngle X := by
    intro i X
    by_cases h : i = i₁
    · subst h; rw [hT, localAngle_relabel]
    · rw [relabelCD_tile_ne D i₁ (swp k₁) h]
  refine lemma31_Qcorner hN (relabelCD D i₁ (swp k₁)) k hγ hirr ?_ ?_ i₁ k₁ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hab hbc
  · intro i; rw [hang]; exact hnoA i
  · intro i; rw [hang]; exact hnoC i
  · show wallFun D.target k ((((relabelCD D i₁ (swp k₁)).tile i₁)).pts k₁) = 0
    rw [hp, hτ1]; exact hgQ
  · show wallFun D.target k (((relabelCD D i₁ (swp k₁)).tile i₁).pts (k₁ + 2)) = 0
    rw [hp, hτ2]; exact hgP
  · show wallFun D.target k (((relabelCD D i₁ (swp k₁)).tile i₁).pts (k₁ + 1)) < 0
    rw [hp, hτ3]; exact hgR
  · intro i j h1 h2 h3
    by_cases hi : i = i₁
    · subst hi
      simp only [hp] at h1 h2 h3
      have hk := swap_key k₁ j
      have h1' : wallFun D.target k ((D.tile i).pts (swp k₁ (j + 1) + 1)) = 0 := by rw [← hk]; exact h1
      have h3' : dist ((D.tile i).pts (swp k₁ (j + 1))) ((D.tile i).pts (swp k₁ (j + 1) + 1)) = dist (D.model.pts 0) (D.model.pts 1) := by
        rw [← hk, dist_comm]; exact h3
      obtain ⟨-, hj0⟩ := hone i (swp k₁ (j + 1)) h2 h1' h3'
      exact ⟨rfl, swap_key2 k₁ j hj0⟩
    · have h1' : wallFun D.target k ((D.tile i).pts j) = 0 := by rw [relabelCD_tile_ne D i₁ (swp k₁) hi] at h1; exact h1
      have h2' : wallFun D.target k ((D.tile i).pts (j + 1)) = 0 := by rw [relabelCD_tile_ne D i₁ (swp k₁) hi] at h2; exact h2
      have h3' : dist ((D.tile i).pts j) ((D.tile i).pts (j + 1)) = dist (D.model.pts 0) (D.model.pts 1) := by
        rw [relabelCD_tile_ne D i₁ (swp k₁) hi] at h3; exact h3
      exact absurd (hone i j h1' h2' h3').1 hi
  · show dist (((relabelCD D i₁ (swp k₁)).tile i₁).pts (k₁ + 2)) (((relabelCD D i₁ (swp k₁)).tile i₁).pts (k₁ + 2 + 1)) = dist (D.model.pts 0) (D.model.pts 1)
    rw [hp, hp, e3, hτ2, hτ1, dist_comm]
    rw [e3] at hc1; exact hc1
  · show (((relabelCD D i₁ (swp k₁)).tile i₁)).localAngle ((((relabelCD D i₁ (swp k₁)).tile i₁)).pts (k₁ + 2)) = mA D 1
    rw [hang, hp, hτ2]; exact hβ
  · show (_ : Plane) ∈ Set.range D.target.pts
    rw [hp, hτ2]; exact hQc
  · -- printed (v) is symmetric under reversing the edge
    intro i j hcon
    by_cases hi : i = i₁
    · subst hi
      have hk := swap_key k₁ j
      simp only [hp] at hcon
      rw [hk] at hcon
      apply hv5 i (swp k₁ (j + 1))
      rcases hcon with ⟨a, b⟩ | ⟨a, b⟩
      · exact Or.inr ⟨b, a⟩
      · exact Or.inl ⟨b, a⟩
    · apply hv5 i j
      rw [relabelCD_tile_ne D i₁ (swp k₁) hi] at hcon; exact hcon
  · rcases hiv4 with h | h
    · exact Or.inl h
    · refine Or.inr (fun X hX i j hij v hv => ?_)
      rw [hang, hang]; exact h X hX i j hij v hv
  · show (_ : Plane) ∈ frontier D.target.carrier
    rw [hp, hτ1]; exact hPfr

end Erdos634.Draft.BeesonFan

#print axioms Erdos634.Draft.BeesonFan.lemma31_Qcorner
#print axioms Erdos634.Draft.BeesonFan.lemma31_Qcorner_end
