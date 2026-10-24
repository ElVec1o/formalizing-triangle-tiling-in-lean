import Erdos634.Draft.BeesonL86A
import Erdos634.Draft.BeesonL76C
import Erdos634.Draft.BeesonFan8Wall2
import Erdos634.Draft.BeesonFan8Neighbor

/-!
# Beeson 1206.1974 v7, Cor. 7.3 boundary analogue, BM-L75, STEP B1: the side fan at a vertex `V` of a side edge

NOTE, UNAUDITED.  Credit: Michael Beeson (1206.1974 v7, Lemma 7.2, Corollary 7.3), Beeson-Rosu, Zhang, Laczkovich, Paliy.  Formalization debt, not progress on the /goal outcomes.

Fan `F : ExtFan D V Unit` at a vertex `V` in the relative interior of a side (`coord m V = 0`, the other coordinates positive).
* `hvs_side`: every tile at `V` has `V` as a vertex (a straight sector has width `pi`, which is the whole angle sum, but the tile of a side edge at `V` is another tile).
* `edge_ray`, `edge_end`: a tile with `V` as a vertex and an edge `V A` along the side has `toV2 (A - V)` as a spoke, and the tile is the first or the last tile of the half-fan.
* `end_lengths`: the end spokes of the half fan are the two side edges at `V` (`nsq` of the first and last spoke are the squared lengths of the two edges, in some order).
-/

open Erdos634.Geometry Erdos634.Draft.LaczFormal.Graph Erdos634.Draft.BeesonFan Erdos634.Draft.BeesonL71

namespace Erdos634.Draft.BeesonL86

variable {N : ℕ}

theorem fin3_q12 (m : Fin 3) : m + 1 + 2 = m := by fin_cases m <;> rfl

/-- The edge `(e2, e2+1)` of a tile with endpoint `V` and other endpoint `A`: `V = pts j` and `A = pts (j+1)` or `pts (j+2)`. -/
theorem edge_neighbor (T : Tri) {V A : Plane} {e : Fin 3}
    (h : (T.pts e = V ∧ T.pts (e + 1) = A) ∨ (T.pts (e + 1) = V ∧ T.pts e = A)) :
    ∃ j, T.pts j = V ∧ (A = T.pts (j + 1) ∨ A = T.pts (j + 2)) := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨e, h1, Or.inl h2.symm⟩
  · refine ⟨e + 1, h1, Or.inr ?_⟩
    rw [fin3_q12]; exact h2.symm

theorem hvs_side {D : Dissection N} {V : Plane} (F : ExtFan D V Unit) (m : Fin 3)
    (h0 : D.target.basis.coord m V = 0) (hpos : ∀ j, j ≠ m → 0 < D.target.basis.coord j V)
    (hv0 : ∃ i k, (D.tile i).pts k = V) : ∀ x : AtV D V, ∃ k, (D.tile x.1).pts k = V := by
  classical
  intro x
  by_contra hx
  push Not at hx
  have hT : ∑ s : AtV D V, wd (F.p s) (F.q s) = Real.pi := by
    rw [tiles_angle_sum D V F.p F.q F.hwd, D.sum_localAngle_eq V, localAngle_of_edge_coords D.target m V h0 hpos]
  have hxπ : wd (F.p x) (F.q x) = Real.pi := by
    rcases F.hspec x with ⟨k, hk, -⟩ | ⟨-, m0, h0', hpos', -, -⟩
    · exact absurd hk (hx k)
    · rw [F.hwd x]; exact localAngle_of_edge_coords (D.tile x.1) m0 V h0' hpos'
  obtain ⟨i0, k0, hk0⟩ := hv0
  have hmem : V ∈ (D.tile i0).carrier := by rw [← hk0]; exact pts_mem_carrier _ k0
  set y : AtV D V := ⟨i0, hmem⟩ with hy
  have hyx : y ≠ x := by
    intro h
    have := hx k0
    rw [← h] at this
    exact this hk0
  have hsub : ({x, y} : Finset (AtV D V)) ⊆ Finset.univ := Finset.subset_univ _
  have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun s : AtV D V => wd (F.p s) (F.q s)) hsub
    (fun s _ _ => (wd_pos (F.hok s)).le)
  rw [Finset.sum_pair (Ne.symm hyx), hT, hxπ] at hle
  linarith [wd_pos (F.hok y)]

theorem edge_ray {D : Dissection N} {V : Plane} {κ : Type} [Fintype κ] (F : ExtFan D V κ) (x : AtV D V) {j : Fin 3}
    (hj : (D.tile x.1).pts j = V) {A : Plane} (hA : A = (D.tile x.1).pts (j + 1) ∨ A = (D.tile x.1).pts (j + 2)) :
    toV2 (A - V) = F.p x ∨ toV2 (A - V) = F.q x := by
  have h : SectorSpec (D.tile x.1) ((D.tile x.1).pts j) (F.p x) (F.q x) := by rw [hj]; exact F.hspec x
  have hVeq : ∀ A' : Plane, A' - V = A' - (D.tile x.1).pts j := fun A' => by rw [hj]
  rw [hVeq]
  rcases sectorSpec_vertex_at h with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · rcases hA with rfl | rfl
    · exact Or.inl e1.symm
    · exact Or.inr e2.symm
  · rcases hA with rfl | rfl
    · exact Or.inr e2.symm
    · exact Or.inl e1.symm

theorem edge_end {D : Dissection N} {V : Plane} (F : ExtFan D V Unit) (m : Fin 3)
    (h0 : D.target.basis.coord m V = 0) (hpos : ∀ j, j ≠ m → 0 < D.target.basis.coord j V)
    (s t : AtV D V) (hs : Par (F.p s) (F.qe ())) (ht : Par (F.pe ()) (F.q t))
    (x : AtV D V) {j : Fin 3} (hj : (D.tile x.1).pts j = V) {A : Plane}
    (hA : A = (D.tile x.1).pts (j + 1) ∨ A = (D.tile x.1).pts (j + 2))
    (hAc : A ∈ D.target.carrier) (hAm : D.target.basis.coord m A = 0) (hAV : A ≠ V) :
    (x = s ∧ F.p s = toV2 (A - V)) ∨ (x = t ∧ F.q t = toV2 (A - V)) := by
  have hw := wall_adjacent F m h0 hpos hAc hAm hAV x
  rcases edge_ray F x hj hA with h | h
  · left
    have hxs : x = s := tile_first_ray_unique F x s ((hw.2 h).trans hs.symm)
    exact ⟨hxs, by rw [← hxs]; exact h.symm⟩
  · right
    have hxt : x = t := tile_last_ray_unique F x t () (hw.1 h) ht
    exact ⟨hxt, by rw [← hxt]; exact h.symm⟩

theorem end_lengths {D : Dissection N} {V : Plane} (F : ExtFan D V Unit) (m : Fin 3)
    (h0 : D.target.basis.coord m V = 0) (hpos : ∀ j, j ≠ m → 0 < D.target.basis.coord j V)
    (s t : AtV D V) (hs : Par (F.p s) (F.qe ())) (ht : Par (F.pe ()) (F.q t))
    {A B : Plane} (hAc : A ∈ D.target.carrier) (hBc : B ∈ D.target.carrier)
    (hAm : D.target.basis.coord m A = 0) (hBm : D.target.basis.coord m B = 0) (hAV : A ≠ V) (hBV : B ≠ V)
    (hAB : toV2 (A - V) ≠ toV2 (B - V))
    (x1 x2 : AtV D V) {j1 j2 : Fin 3} (hj1 : (D.tile x1.1).pts j1 = V) (hj2 : (D.tile x2.1).pts j2 = V)
    (hA : A = (D.tile x1.1).pts (j1 + 1) ∨ A = (D.tile x1.1).pts (j1 + 2))
    (hB : B = (D.tile x2.1).pts (j2 + 1) ∨ B = (D.tile x2.1).pts (j2 + 2)) :
    (nsq (F.p s) = dist A V ^ 2 ∧ nsq (F.q t) = dist B V ^ 2) ∨ (nsq (F.p s) = dist B V ^ 2 ∧ nsq (F.q t) = dist A V ^ 2) := by
  have eA := edge_end F m h0 hpos s t hs ht x1 hj1 hA hAc hAm hAV
  have eB := edge_end F m h0 hpos s t hs ht x2 hj2 hB hBc hBm hBV
  rcases eA with ⟨-, a⟩ | ⟨-, a⟩ <;> rcases eB with ⟨-, b⟩ | ⟨-, b⟩
  · exact absurd (a.symm.trans b) hAB
  · left; exact ⟨by rw [a]; exact nsq_toV2_sub A V, by rw [b]; exact nsq_toV2_sub B V⟩
  · right; exact ⟨by rw [b]; exact nsq_toV2_sub B V, by rw [a]; exact nsq_toV2_sub A V⟩
  · exact absurd (a.symm.trans b) hAB

end Erdos634.Draft.BeesonL86

#print axioms Erdos634.Draft.BeesonL86.hvs_side
#print axioms Erdos634.Draft.BeesonL86.edge_end
#print axioms Erdos634.Draft.BeesonL86.end_lengths
