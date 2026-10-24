import Erdos634.Draft.BeesonL83E

/-!
# Beeson 1206.1974 v7, Lemma 7.5 (i) / BM-L75, STEP O1d: vertex sectors give tile edges along the ray (`q_edge`, `p_edge`)

NOTE, UNAUDITED.  Credit: Michael Beeson (1206.1974 v7, Def. 6.1, Lemma 7.2 (i)), Beeson-Rosu, Zhang, Laczkovich, Paliy.  Formalization debt, not progress on the /goal outcomes.

A sector `(p, q)` of a tile `T` at a vertex `Q` of `T` (`SectorSpec`, vertex case, `SecOK`) is bounded by two edges from `Q`.  `q_edge`: the edge along `q` is a tile edge `(m, m+1)` with endpoints `Q`
and `Q + d` (`toV2 d = q`) and the third vertex lies strictly to the right of `d` (`cross d (. - Q) < 0`).  `p_edge`: the edge along `p`, third vertex to the left.
-/

open Erdos634.Geometry Erdos634.Draft.LaczFormal.Graph Erdos634.Draft.BeesonL82

namespace Erdos634.Draft.BeesonL83

theorem tri_cross_ne (T : Tri) (k : Fin 3) : cross (T.pts (k + 1) - T.pts k) (T.pts (k + 2) - T.pts k) ≠ 0 := by
  have := T.cross_edgeVec k
  unfold Tri.edgeVec Tri.edgeVec' at this
  rw [this]; exact T.det_ne_zero

theorem sector_data (T : Tri) {Q : Plane} {p q : V2} (hs : SectorSpec T Q p q) (hv : ∃ k, T.pts k = Q) (hok : SecOK p q) :
    ∃ k : Fin 3, T.pts k = Q ∧
      ((p = toV2 (T.pts (k + 1) - Q) ∧ q = toV2 (T.pts (k + 2) - Q) ∧ 0 < cross (T.pts (k + 1) - Q) (T.pts (k + 2) - Q)) ∨
       (p = toV2 (T.pts (k + 2) - Q) ∧ q = toV2 (T.pts (k + 1) - Q) ∧ 0 < cross (T.pts (k + 2) - Q) (T.pts (k + 1) - Q))) := by
  rcases hs with ⟨k, hk, h⟩ | ⟨hne, -⟩
  · refine ⟨k, hk, ?_⟩
    have hn := tri_cross_ne T k
    rw [hk] at hn
    rcases h with ⟨hp, hq⟩ | ⟨hp, hq⟩
    · left
      refine ⟨hp, hq, ?_⟩
      rcases hok with h | ⟨h, -⟩
      · rw [hp, hq, crs_toV2] at h; exact h
      · rw [hp, hq, crs_toV2] at h; exact absurd h hn
    · right
      refine ⟨hp, hq, ?_⟩
      rcases hok with h | ⟨h, -⟩
      · rw [hp, hq, crs_toV2] at h; exact h
      · rw [hp, hq, crs_toV2] at h
        exfalso; apply hn
        rw [cross_swap] at h; linarith
  · obtain ⟨k, hk⟩ := hv
    exact absurd hk (hne k)

theorem q_edge (T : Tri) {Q : Plane} {p q : V2} (hs : SectorSpec T Q p q) (hv : ∃ k, T.pts k = Q) (hok : SecOK p q) :
    ∃ (d : Plane) (m : Fin 3), toV2 d = q ∧
      ((T.pts m = Q ∧ T.pts (m + 1) = Q + (1 : ℝ) • d) ∨ (T.pts (m + 1) = Q ∧ T.pts m = Q + (1 : ℝ) • d)) ∧
      cross d (T.pts (m + 2) - Q) < 0 := by
  obtain ⟨k, hk, hA | hB⟩ := sector_data T hs hv hok
  · obtain ⟨-, hq, hpos⟩ := hA
    refine ⟨T.pts (k + 2) - Q, k + 2, hq.symm, Or.inr ⟨?_, ?_⟩, ?_⟩
    · rw [fin3_a]; exact hk
    · rw [one_smul]; abel
    · rw [fin3_b, cross_swap]; linarith
  · obtain ⟨-, hq, hpos⟩ := hB
    refine ⟨T.pts (k + 1) - Q, k, hq.symm, Or.inl ⟨hk, ?_⟩, ?_⟩
    · rw [one_smul]; abel
    · rw [cross_swap]; linarith

theorem p_edge (T : Tri) {Q : Plane} {p q : V2} (hs : SectorSpec T Q p q) (hv : ∃ k, T.pts k = Q) (hok : SecOK p q) :
    ∃ (d : Plane) (m : Fin 3), toV2 d = p ∧
      ((T.pts m = Q ∧ T.pts (m + 1) = Q + (1 : ℝ) • d) ∨ (T.pts (m + 1) = Q ∧ T.pts m = Q + (1 : ℝ) • d)) ∧
      0 < cross d (T.pts (m + 2) - Q) := by
  obtain ⟨k, hk, hA | hB⟩ := sector_data T hs hv hok
  · obtain ⟨hp, -, hpos⟩ := hA
    refine ⟨T.pts (k + 1) - Q, k, hp.symm, Or.inl ⟨hk, ?_⟩, hpos⟩
    rw [one_smul]; abel
  · obtain ⟨hp, -, hpos⟩ := hB
    refine ⟨T.pts (k + 2) - Q, k + 2, hp.symm, Or.inr ⟨?_, ?_⟩, ?_⟩
    · rw [fin3_a]; exact hk
    · rw [one_smul]; abel
    · rw [fin3_b]; exact hpos

end Erdos634.Draft.BeesonL83

#print axioms Erdos634.Draft.BeesonL83.q_edge
#print axioms Erdos634.Draft.BeesonL83.p_edge
