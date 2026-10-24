-- Draft/LaczFormalDCG19PolyA.lean -- Laczkovich, DCG 19 (1998), Thm 4: REDUCTION of the non-convex polygon case to a vertex-sum statement.
--   WHERE CONVEXITY ENTERS (audit A7 G1).  `tiling_to_msys`/`thm4_convex` (LaczFormal4y) use convexity of the polygon ONLY through four
--   geometric inputs: `hasFansC_poly` (uniform fan at every tile vertex; the local target cone `Tgt` is CONVEX, field `ExtFan.hTc`, which is used in
--   `RGExt` lines ~438, 531 and `RG10Start`), `poly_vertex_is_tile_vertex`, `scorner_A` (sAsum at a polygon corner = polygon angle) and `svertex_A`
--   (every other tile vertex has angle sum pi or 2 pi).  Everything else (MSys, lemma9..13, the count bound) is purely arithmetic, and `MSys`/`lemma9`
--   ALREADY allow corner angles a_k in (0,2), a_k /= 1 (reflex corners a_k in (1,2)); the corner equation sum_l c_l v_l = a_k is the same linear equation.
--   HERE: `CornerData` = exactly those geometric inputs for an ARBITRARY region and corner angles theta_k in (0, 2 pi) (no convexity);
--   `tiling_to_msys_data` and `thm4_poly` : s_2 <= c n^6 for every polygon admitting such data.  `CornerData` for a convex `ConvPoly` is PROVED
--   (`cornerData_conv`), so `thm4_convex` is recovered (`GenTriples_conv_sub`).  NOT proved: `CornerData` for a non-convex polygon (needs the non-convex
--   local-cone fan, a re-do of `ExtFan` without `hTc`, ~ the RGExt/RGCorner layer).  This file is therefore the statement `thm4_polygon` CONDITIONAL on that geometric hypothesis.
-- NOTE, UNAUDITED.  Credit: Laczkovich (DCG 19 (1998), Thm 4), Beeson, Beeson-Zhang.
import Erdos634.Draft.LaczFormal4z

open scoped Classical
open Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal.Graph Erdos634.Draft.LaczFormal.Thm21 Erdos634.TilePlacement Erdos634.Draft.LaczFormal.RG

namespace Erdos634.Draft.LaczFormal4

set_option maxHeartbeats 6400000

variable {M N : ℕ} [NeZero M]

/-- The geometric content of "D dissects a polygon with corner angles `θ`" needed for the vertex equations: distinct tile vertices `corner k`
with angle sum `θ k` (any value, in particular `> π`) OR `θ k - π` (a side of a tile runs through the reflex corner: the print's `a_i - 1`), and every other tile vertex has angle sum `π` or `2π`. -/
structure CornerData (D : SimRD N) (idx : Fin N → Equiv.Perm (Fin 3)) (θ : Fin M → ℝ) where
  corner : Fin M → Plane
  inj : Function.Injective corner
  isVtx : ∀ k, corner k ∈ vtxSet D.toRegionDissection
  sum_corner : ∀ k, sAsum D idx (corner k) = θ k ∨ sAsum D idx (corner k) = θ k - Real.pi
  sum_other : ∀ X ∈ vtxSet D.toRegionDissection, (∀ k, X ≠ corner k) → sAsum D idx X = Real.pi ∨ sAsum D idx X = 2 * Real.pi

theorem tiling_to_msys_data (θ : Fin M → ℝ) (D : SimRD N) (idx : Fin N → Equiv.Perm (Fin 3)) (cd : CornerData D idx θ)
    (hirr : Irregular D idx) :
    Nonempty (MSys M (fun k => θ k / Real.pi) (fun l => D.model.angleAt l / Real.pi)) := by
  classical
  have hpi := Real.pi_pos
  set V := vtxSet D.toRegionDissection with hV
  set S : Finset Plane := Finset.univ.image cd.corner with hS
  have hSV : S ⊆ V := by
    intro x hx
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hx
    exact cd.isVtx k
  let brow : Plane → Row := fun X => ⟨fun l => scnt D idx X l, if sAsum D idx X = Real.pi then 1 else 2⟩
  have hdiv : ∀ X : Plane, ∑ l, (scnt D idx X l : ℝ) * (D.model.angleAt l / Real.pi) = sAsum D idx X / Real.pi := by
    intro X
    unfold sAsum
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl (fun l _ => by ring)
  refine ⟨{ cc := fun k l => scnt D idx (cd.corner k) l, rows := (V \ S).val.map brow, hc := ?_, hrows := ?_, hcol := ?_, hiv := ?_ }⟩
  · intro k
    show ∑ l, (scnt D idx (cd.corner k) l : ℝ) * (D.model.angleAt l / Real.pi) = θ k / Real.pi ∨
      ∑ l, (scnt D idx (cd.corner k) l : ℝ) * (D.model.angleAt l / Real.pi) = θ k / Real.pi - 1
    rw [hdiv]
    rcases cd.sum_corner k with h | h
    · left; rw [h]
    · right; rw [h, sub_div, div_self hpi.ne']
  · intro t ht
    obtain ⟨X, hX, rfl⟩ := Multiset.mem_map.1 ht
    have hXV : X ∈ V := (Finset.mem_sdiff.1 hX).1
    have hXS : X ∉ S := (Finset.mem_sdiff.1 hX).2
    have hA : sAsum D idx X = Real.pi ∨ sAsum D idx X = 2 * Real.pi :=
      cd.sum_other X hXV (fun k hk => hXS (Finset.mem_image.2 ⟨k, Finset.mem_univ _, hk.symm⟩))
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
    have key : ∀ l, ∑ k : Fin M, scnt D idx (cd.corner k) l + ((V \ S).val.map brow |>.map (fun t => t.c l)).sum = N := by
      intro l
      have e1 : ∑ k : Fin M, scnt D idx (cd.corner k) l = ∑ X ∈ S, scnt D idx X l := by
        rw [hS, Finset.sum_image (fun a _ b _ h => cd.inj h)]
      have e2 : ((V \ S).val.map brow |>.map (fun t => t.c l)).sum = ∑ X ∈ V \ S, scnt D idx X l := by
        rw [Multiset.map_map]
        rfl
      rw [e1, e2, add_comm, Finset.sum_sdiff hSV]
      exact ssum_cnt_vtx D idx l
    show ∑ k : Fin M, scnt D idx (cd.corner k) l + _ = ∑ k : Fin M, scnt D idx (cd.corner k) 0 + _
    rw [key l, key 0]
  · intro l l' hll
    obtain ⟨X, hXV, hne⟩ := hirr l l' hll
    by_cases hXS : X ∈ S
    · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hXS
      exact Or.inl ⟨k, hne⟩
    · right
      exact ⟨brow X, Multiset.mem_map.2 ⟨X, Finset.mem_sdiff.2 ⟨hXV, hXS⟩, rfl⟩, hne⟩

/-- Ordered angle triples of irregular dissections whose corner/vertex data is `CornerData` for the corner angles `θ` (arbitrary, reflex allowed). -/
def GenTriples (θ : Fin M → ℝ) : Set (Fin 3 → ℝ) :=
  {v | ∃ (N : ℕ) (D : SimRD N) (idx : Fin N → Equiv.Perm (Fin 3)), Nonempty (CornerData D idx θ) ∧
    (∀ i k, D.model.angleAt (idx i k) = (D.tile i).angleAt k) ∧ (∀ l, v l = D.model.angleAt l / Real.pi) ∧ Irregular D idx}

/-- **Laczkovich DCG 19 (1998), Theorem 4, polygons with reflex corners, given the vertex data: `s_2 <= c n^6`.**
Corner angles `θ_k ∈ (0, 2π)`, `θ_k ≠ π`, angle sum `(M-2) π` (any simple polygon). -/
theorem thm4_poly (hM : 0 < M) (θ : Fin M → ℝ) (hθ : ∀ k, 0 < θ k ∧ θ k < 2 * Real.pi ∧ θ k ≠ Real.pi)
    (hsum : ∑ k, θ k = ((M : ℝ) - 2) * Real.pi) :
    (GenTriples θ).Finite ∧ (GenTriples θ).ncard ≤ (144 * 121 ^ 4 + 2101 ^ 4) * M ^ 6 := by
  have hpi := Real.pi_pos
  have haC : ∀ k : Fin M, 0 < θ k / Real.pi ∧ θ k / Real.pi < 2 ∧ θ k / Real.pi ≠ 1 := by
    intro k
    obtain ⟨h1, h2, h3⟩ := hθ k
    refine ⟨div_pos h1 hpi, ?_, ?_⟩
    · rw [div_lt_iff₀ hpi]; linarith
    · intro h
      rw [div_eq_one_iff_eq hpi.ne'] at h
      exact h3 h
  have hsumA : ∑ k : Fin M, θ k / Real.pi < M := by
    rw [← Finset.sum_div, hsum, div_lt_iff₀ hpi]
    nlinarith
  obtain ⟨hfin, hcard⟩ := lemma9 hM (fun k : Fin M => θ k / Real.pi) haC hsumA
  have hsub : GenTriples θ ⊆ S9 M (fun k : Fin M => θ k / Real.pi) := by
    rintro v ⟨N, D, idx, ⟨cd⟩, hidxA, hv, hirr⟩
    have hvfun : v = fun l => D.model.angleAt l / Real.pi := funext hv
    subst hvfun
    refine ⟨fun l => div_pos (Erdos634.MarchFlank.cornerAngle_pos D.model l) hpi, ?_, tiling_to_msys_data θ D idx cd hirr⟩
    show D.model.angleAt 0 / Real.pi + D.model.angleAt 1 / Real.pi + D.model.angleAt 2 / Real.pi = 1
    rw [← add_div, ← add_div, Erdos634.Draft.LaczFormal.angleAt_sum D.model, div_self hpi.ne']
  exact ⟨hfin.subset hsub, le_trans (Set.ncard_le_ncard hsub hfin) hcard⟩

/-- The convex case supplies `CornerData` (this is the input `thm4_convex` used): a strictly convex polygon's dissection has it. -/
theorem cornerData_conv (P : ConvPoly M) (D : SimRD N) (hreg : D.region = P.carrier) (idx : Fin N → Equiv.Perm (Fin 3))
    (hidxA : ∀ i v, D.model.angleAt (idx i v) = (D.tile i).angleAt v) :
    Nonempty (CornerData D idx (fun k => P.angle (k + 1))) := by
  classical
  haveI : HasFansC D.toRegionDissection := hasFansC_poly _ P hreg
  refine ⟨{ corner := fun k => P.v (k + 1), inj := fun k k' h => add_right_cancel (polyV_injective P h),
            isVtx := fun k => mem_vtxSet.mpr (poly_vertex_is_tile_vertex D.toRegionDissection P hreg (k + 1)),
            sum_corner := fun k => Or.inl (scorner_A D P hreg idx hidxA k (poly_vertex_is_tile_vertex D.toRegionDissection P hreg (k + 1))),
            sum_other := ?_ }⟩
  intro X hX hne
  rcases svertex_A D P hreg idx hidxA (mem_vtxSet.mp hX) with ⟨-, h | h⟩ | ⟨-, h | ⟨k, hk, -⟩⟩
  · exact Or.inr h
  · exact Or.inl h
  · exact Or.inl h
  · exact absurd hk (hne k)

/-- Consistency: the convex theorem's triples lie in the general ones, so `thm4_poly` specialises to (a version of) `thm4_convex`. -/
theorem GenTriples_conv_sub (P : ConvPoly M) : TilingTriples P ⊆ GenTriples (fun k => P.angle (k + 1)) := by
  rintro v ⟨N, D, idx, hreg, hidxA, hv, hirr⟩
  exact ⟨N, D, idx, cornerData_conv P D hreg idx hidxA, hidxA, hv, hirr⟩

end Erdos634.Draft.LaczFormal4

#print axioms Erdos634.Draft.LaczFormal4.tiling_to_msys_data
#print axioms Erdos634.Draft.LaczFormal4.thm4_poly
#print axioms Erdos634.Draft.LaczFormal4.cornerData_conv
