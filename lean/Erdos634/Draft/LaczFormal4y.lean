-- Draft/LaczFormal4y.lean -- Laczkovich, DCG 19 (1998), THEOREM 4 (irregular tilings), for CONVEX polygons, formal:
--   `tiling_to_msys` : an IRREGULAR dissection (every pair of angle types is separated by some vertex) of a strictly convex M-gon `P` by triangles with the angles (alpha,beta,gamma) (`SimRD`, pieces of arbitrary sizes)
--                      yields a system `MSys M a v` with a_k = (angle of P at v_{k+1})/pi and v = (alpha,beta,gamma)/pi: the corner rows are the polygon vertices (corner_A), the interior rows the other
--                      tile vertices (total angle pi or 2 pi, vertex_A), the column sums are all N (sum_cnt_vtx), and (iv) is the irregularity.
--   `thm4_convex`    : the set of ORDERED angle triples (x,y,z) = (alpha,beta,gamma)/pi admitting an irregular tiling of a convex M-gon is finite with at most C9 * M^6 elements  (s_2(A) <= c n^6).
--   Weaker than printed: A convex (the vertex layer `svertex_A` is for `ConvPoly`); counts ordered triples (>= nonsimilar triangles).
-- NOTE, UNAUDITED.  Credit: Laczkovich (DCG 19 (1998), Thm 4), Beeson, Beeson-Zhang.
import Erdos634.Draft.LaczFormal4w
import Erdos634.Draft.LaczFormal4a
import Erdos634.Draft.LaczFormalBZ4b
import Erdos634.Draft.LaczFormalRG9Geo
import Erdos634.Draft.LaczFormalRG4AngleSum

open scoped Classical
open Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal.Graph Erdos634.Draft.LaczFormal.Thm21 Erdos634.TilePlacement Erdos634.Draft.LaczFormal.RG

namespace Erdos634.Draft.LaczFormal4

set_option maxHeartbeats 6400000

variable {M N : ℕ} [NeZero M]

/-- Irregularity: every pair of angle types is separated by some vertex of the dissection (the printed negation of the three regularity conditions). -/
def Irregular (D : SimRD N) (idx : Fin N → Equiv.Perm (Fin 3)) : Prop :=
  ∀ l l' : Fin 3, l ≠ l' → ∃ X ∈ vtxSet D.toRegionDissection, scnt D idx X l ≠ scnt D idx X l'

theorem tiling_to_msys (P : ConvPoly M) (D : SimRD N) (hreg : D.region = P.carrier) (idx : Fin N → Equiv.Perm (Fin 3))
    (hidxA : ∀ i v, D.model.angleAt (idx i v) = (D.tile i).angleAt v) (hirr : Irregular D idx) :
    Nonempty (MSys M (fun k => P.angle (k + 1) / Real.pi) (fun l => D.model.angleAt l / Real.pi)) := by
  classical
  have hpi := Real.pi_pos
  haveI : HasFansC D.toRegionDissection := hasFansC_poly _ P hreg
  set V := vtxSet D.toRegionDissection with hV
  let corner : Fin M → Plane := fun k => P.v (k + 1)
  have hinj : Function.Injective corner := fun k k' h => add_right_cancel (polyV_injective P h)
  set S : Finset Plane := Finset.univ.image corner with hS
  have hcornerV : ∀ k, corner k ∈ V := fun k =>
    mem_vtxSet.mpr (poly_vertex_is_tile_vertex D.toRegionDissection P hreg (k + 1))
  have hSV : S ⊆ V := by
    intro x hx
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hx
    exact hcornerV k
  let brow : Plane → Row := fun X => ⟨fun l => scnt D idx X l, if sAsum D idx X = Real.pi then 1 else 2⟩
  have hdiv : ∀ X : Plane, ∑ l, (scnt D idx X l : ℝ) * (D.model.angleAt l / Real.pi) = sAsum D idx X / Real.pi := by
    intro X
    unfold sAsum
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl (fun l _ => by ring)
  refine ⟨{ cc := fun k l => scnt D idx (corner k) l, rows := (V \ S).val.map brow, hc := ?_, hrows := ?_, hcol := ?_, hiv := ?_ }⟩
  · intro k
    left
    show ∑ l, (scnt D idx (P.v (k + 1)) l : ℝ) * (D.model.angleAt l / Real.pi) = P.angle (k + 1) / Real.pi
    rw [hdiv, scorner_A D P hreg idx hidxA k (mem_vtxSet.mp (hcornerV k))]
  · intro t ht
    obtain ⟨X, hX, rfl⟩ := Multiset.mem_map.1 ht
    have hXV : X ∈ V := (Finset.mem_sdiff.1 hX).1
    have hXS : X ∉ S := (Finset.mem_sdiff.1 hX).2
    have hA : sAsum D idx X = Real.pi ∨ sAsum D idx X = 2 * Real.pi := by
      rcases svertex_A D P hreg idx hidxA (mem_vtxSet.mp hXV) with ⟨-, h | h⟩ | ⟨-, h | ⟨k, hk, -⟩⟩
      · exact Or.inr h
      · exact Or.inl h
      · exact Or.inl h
      · exact absurd (Finset.mem_image.2 ⟨k, Finset.mem_univ _, hk.symm⟩) hXS
    show ∑ l, (scnt D idx X l : ℝ) * (D.model.angleAt l / Real.pi) = ((if sAsum D idx X = Real.pi then 1 else 2 : ℕ) : ℝ) ∧
      ((if sAsum D idx X = Real.pi then 1 else 2 : ℕ) = 1 ∨ (if sAsum D idx X = Real.pi then 1 else 2 : ℕ) = 2)
    rcases hA with h | h
    · refine ⟨?_, Or.inl ?_⟩
      · rw [hdiv, if_pos h, h]; push_cast; exact div_self hpi.ne'
      · rw [if_pos h]
    · have hne : sAsum D idx X ≠ Real.pi := by rw [h]; intro hh; linarith
      refine ⟨?_, Or.inr ?_⟩
      · rw [hdiv, if_neg hne, h]; push_cast; field_simp
      · rw [if_neg hne]
  · intro l
    have key : ∀ l, ∑ k : Fin M, scnt D idx (corner k) l + ((V \ S).val.map brow |>.map (fun t => t.c l)).sum = N := by
      intro l
      have e1 : ∑ k : Fin M, scnt D idx (corner k) l = ∑ X ∈ S, scnt D idx X l := by
        rw [hS, Finset.sum_image (fun a _ b _ h => hinj h)]
      have e2 : ((V \ S).val.map brow |>.map (fun t => t.c l)).sum = ∑ X ∈ V \ S, scnt D idx X l := by
        rw [Multiset.map_map]
        rfl
      rw [e1, e2, add_comm, Finset.sum_sdiff hSV]
      exact ssum_cnt_vtx D idx l
    show ∑ k : Fin M, scnt D idx (corner k) l + _ = ∑ k : Fin M, scnt D idx (corner k) 0 + _
    rw [key l, key 0]
  · intro l l' hll
    obtain ⟨X, hXV, hne⟩ := hirr l l' hll
    by_cases hXS : X ∈ S
    · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hXS
      exact Or.inl ⟨k, hne⟩
    · right
      exact ⟨brow X, Multiset.mem_map.2 ⟨X, Finset.mem_sdiff.2 ⟨hXV, hXS⟩, rfl⟩, hne⟩

/-- The ordered angle triples `(alpha, beta, gamma)/pi` of triangles admitting an irregular dissection of the convex polygon `P` (pieces similar, any sizes, corner types labelled by `idx`). -/
def TilingTriples (P : ConvPoly M) : Set (Fin 3 → ℝ) :=
  {v | ∃ (N : ℕ) (D : SimRD N) (idx : Fin N → Equiv.Perm (Fin 3)), D.region = P.carrier ∧
    (∀ i k, D.model.angleAt (idx i k) = (D.tile i).angleAt k) ∧ (∀ l, v l = D.model.angleAt l / Real.pi) ∧ Irregular D idx}

/-- **Laczkovich DCG 19 (1998), Theorem 4 (convex polygons): `s_2(A) <= c n^6`.** -/
theorem thm4_convex (P : ConvPoly M) :
    (TilingTriples P).Finite ∧ (TilingTriples P).ncard ≤ (144 * 121 ^ 4 + 2101 ^ 4) * M ^ 6 := by
  have hpi := Real.pi_pos
  have hM : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
  have haC : ∀ k : Fin M, 0 < P.angle (k + 1) / Real.pi ∧ P.angle (k + 1) / Real.pi < 2 ∧ P.angle (k + 1) / Real.pi ≠ 1 := by
    intro k
    obtain ⟨h1, h2⟩ := polyAngle_bounds P (k + 1)
    refine ⟨div_pos h1 hpi, ?_, ?_⟩
    · rw [div_lt_iff₀ hpi]; linarith
    · intro h
      rw [div_eq_one_iff_eq hpi.ne'] at h
      linarith
  have hsumA : ∑ k : Fin M, P.angle (k + 1) / Real.pi < M := by
    have : ∀ k : Fin M, P.angle (k + 1) / Real.pi < 1 := fun k => by
      rw [div_lt_one hpi]; exact (polyAngle_bounds P (k + 1)).2
    have h := Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty (α := Fin M)) (fun k _ => this k)
    simpa using h
  obtain ⟨hfin, hcard⟩ := lemma9 hM (fun k : Fin M => P.angle (k + 1) / Real.pi) haC hsumA
  have hsub : TilingTriples P ⊆ S9 M (fun k : Fin M => P.angle (k + 1) / Real.pi) := by
    rintro v ⟨N, D, idx, hreg, hidxA, hv, hirr⟩
    have hvfun : v = fun l => D.model.angleAt l / Real.pi := funext hv
    subst hvfun
    refine ⟨fun l => div_pos (Erdos634.MarchFlank.cornerAngle_pos D.model l) hpi, ?_, tiling_to_msys P D hreg idx hidxA hirr⟩
    show D.model.angleAt 0 / Real.pi + D.model.angleAt 1 / Real.pi + D.model.angleAt 2 / Real.pi = 1
    rw [← add_div, ← add_div, Erdos634.Draft.LaczFormal.angleAt_sum D.model, div_self hpi.ne']
  exact ⟨hfin.subset hsub, le_trans (Set.ncard_le_ncard hsub hfin) hcard⟩

end Erdos634.Draft.LaczFormal4

#print axioms Erdos634.Draft.LaczFormal4.tiling_to_msys
#print axioms Erdos634.Draft.LaczFormal4.thm4_convex
