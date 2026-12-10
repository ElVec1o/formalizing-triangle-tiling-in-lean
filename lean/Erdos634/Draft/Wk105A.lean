import Erdos634.Draft.Wk77B
import Erdos634.Draft.LaczFormalRG8Final
import Erdos634.Draft.LaczFormalRGIn

/-!
# Wk105A: DCG 48 (2012), Lemma 4.5 -- when can its hypotheses hold in the printed setting? (2026-12-01)

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  No label is raised by this file.
Credit: the mathematics is Miklos Laczkovich's (DCG 48 (2012), Section 4, Lemmas 4.5 and 4.6).

Printed setting used here: `A = P : ConvPoly M`, a REGULAR tiling (`#alpha = #beta` at every point), `c` not a combination of `a, b`.

* `block_of_gcEdge`: the head `H` of any edge of `Gamma_c` carries the block `Lemma45Block D .. H ..`, with `H` an inner point of a side of a tile.
* `exists_block_iff_exists_gcEdge`: in the printed setting, SOME instance of the block exists if and only if the graph `Gamma_c` is non-empty.
  So a witness for Lemma 4.5 in the printed setting is the same thing as a convex regular tiling with a non-empty `Gamma_c`.  NEITHER side is shown to exist here, and neither is
  shown impossible in general.  THIS IS NOT A WITNESS.
* `block_unsat_of_comm`: if `a, b` are commensurable and `c` is not a rational multiple of `a` (the case of Lemma 4.6, "the graph Gamma_c is empty"), the block is contradictory.
  This is a special case only.
-/

open scoped Classical Fin.NatCast
open Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal.Graph Erdos634.Draft.LaczFormal.Thm21 Erdos634.TilePlacement

namespace Erdos634.Draft.LaczFormal.RG
namespace Wk105

open Erdos634.Draft.Wk27L45Block

variable {N M : ℕ} [NeZero M]

/-- The last step of a nonempty left walk ends at the end of the walk. -/
theorem walkT_last {D : RegionDissection N} {d : V2} {X Y : Plane} {L : List (Fin N × Plane × Plane)}
    (W : WalkT D d X Y L) : L ≠ [] → ∃ e ∈ L, e.2.2 = Y := by
  induction W with
  | nil X => exact fun h => absurd rfl h
  | @cons i X X' Y L hS W ih =>
    intro _
    cases W with
    | nil => exact ⟨_, List.mem_cons_self .., rfl⟩
    | cons hS' W' =>
      obtain ⟨e, he, h⟩ := ih (by simp)
      exact ⟨e, List.mem_cons_of_mem _ he, h⟩

theorem walkR_last {D : RegionDissection N} {d : V2} {X Y : Plane} {L : List (Fin N × Plane × Plane)}
    (W : WalkR D d X Y L) : L ≠ [] → ∃ e ∈ L, e.2.2 = Y := by
  induction W with
  | nil X => exact fun h => absurd rfl h
  | @cons i X X' Y L hS W ih =>
    intro _
    cases W with
    | nil => exact ⟨_, List.mem_cons_self .., rfl⟩
    | cons hS' W' =>
      obtain ⟨e, he, h⟩ := ih (by simp)
      exact ⟨e, List.mem_cons_of_mem _ he, h⟩

/-- A side of a tile lies in the frontier of the tile. -/
theorem side_subset_frontier (T : Tri) {k f g : Fin 3} (hfk : f ≠ k) (hgk : g ≠ k) (hgf : g ≠ f) :
    segment ℝ (T.pts k) (T.pts f) ⊆ frontier T.carrier := by
  intro x hx
  set φ : Plane →ᵃ[ℝ] ℝ := T.basis.coord g with hφ
  have h0k : φ (T.pts k) = 0 := by rw [hφ, Wk77.coord_pts, if_neg hgk]
  have h0f : φ (T.pts f) = 0 := by rw [hφ, Wk77.coord_pts, if_neg hgf]
  have hge : ∀ y ∈ T.carrier, 0 ≤ φ y := by
    refine Erdos634.Draft.Wk27L45Block.ge_of_forall_pts_ge φ (c := 0) (fun m => ?_)
    rw [hφ, Wk77.coord_pts]; split <;> norm_num
  have hxc : x ∈ T.carrier :=
    (show Convex ℝ T.carrier from convex_convexHull ℝ _).segment_subset (tile_pt_mem T k) (tile_pt_mem T f) hx
  have hx0 : φ x = 0 := by
    obtain ⟨a, b, -, -, hab, rfl⟩ := hx
    rw [Convex.combo_affine_apply hab, h0k, h0f]; simp
  refine Erdos634.Draft.Wk27L45Block.mem_frontier_of_ge hxc φ ?_ hge hx0
  intro hlin
  have h1 := φ.linearMap_vsub (T.pts g) (T.pts k)
  rw [hlin] at h1
  simp only [LinearMap.zero_apply, vsub_eq_sub] at h1
  have hg1 : φ (T.pts g) = 1 := by rw [hφ, Wk77.coord_pts, if_pos rfl]
  rw [hg1, h0k] at h1
  norm_num at h1

/-- One tile cannot have a side ending at `V` along `d` and a side starting at `V` along `d`. -/
theorem steps_ne (D : RegionDissection N) {d : V2} {iA iB : Fin N} {HA V HB : Plane}
    (hA : TriStep (D.tile iA) d HA V) (hB : TriStep (D.tile iB) d V HB) : iA ≠ iB := by
  intro e
  subst e
  obtain ⟨kA, fA, gA, hkA, hfA, hfkA, hgkA, hgfA, hparA, hleftA⟩ := hA
  obtain ⟨kB, fB, gB, hkB, hfB, hfkB, hgkB, hgfB, hparB, hleftB⟩ := hB
  have hfk : fA = kB := (D.tile iA).indep.injective (hfA.trans hkB.symm)
  obtain ⟨cA, hcA, hA'⟩ := hparA.smul
  obtain ⟨cB, hcB, hB'⟩ := hparB.smul
  have a0 : V 0 - HA 0 = cA * d.1 := congrArg Prod.fst hA'
  have a1 : V 1 - HA 1 = cA * d.2 := congrArg Prod.snd hA'
  have b0 : HB 0 - V 0 = cB * d.1 := congrArg Prod.fst hB'
  have b1 : HB 1 - V 1 = cB * d.2 := congrArg Prod.snd hB'
  have hd0 : d ≠ 0 := hparB.ne_right
  have hfBA : fB ≠ kA := by
    intro h
    have h2 : HB = HA := by rw [← hfB, ← hkA, h]
    have e0 : (cA + cB) * d.1 = 0 := by rw [h2] at b0; linarith
    have e1 : (cA + cB) * d.2 = 0 := by rw [h2] at b1; linarith
    have hc : cA + cB ≠ 0 := (add_pos hcA hcB).ne'
    apply hd0
    exact Prod.ext ((mul_eq_zero.mp e0).resolve_left hc) ((mul_eq_zero.mp e1).resolve_left hc)
  have hfBfA : fB ≠ fA := by rw [hfk]; exact hfkB
  have key : ∀ k f g x : Fin 3, f ≠ k → g ≠ k → g ≠ f → x ≠ k → x ≠ f → x = g := by decide
  have hg : fB = gA := key kA fA gA fB hfkA hgkA hgfA hfBA hfBfA
  have hc : crs d (toV2 ((D.tile iA).pts gA - HA)) = 0 := by
    rw [← hg, hfB]
    have x0 : (HB - HA) 0 = (cA + cB) * d.1 := by simp only [PiLp.sub_apply]; linear_combination a0 + b0
    have x1 : (HB - HA) 1 = (cA + cB) * d.2 := by simp only [PiLp.sub_apply]; linear_combination a1 + b1
    unfold crs toV2
    simp only [x0, x1]
    ring
  rw [hc] at hleftA
  exact lt_irrefl 0 hleftA

/-- The local block from two consecutive same-side steps with exactly one side of length `c`, at an inner point of a side. -/
theorem block_of_steps (D : CongruentRegionDissection N) (hnc : NotComb (slen D 2) (slen D 1) (slen D 0))
    {d : V2} {iA iB : Fin N} {HA V HB : Plane} (hA : TriStep (D.tile iA) d HA V) (hB : TriStep (D.tile iB) d V HB)
    (hord : (dist HA V = slen D 2 ∧ dist V HB ≠ slen D 2) ∨ (dist HA V ≠ slen D 2 ∧ dist V HB = slen D 2))
    (hV : ∃ (j : Fin N) (k k' : Fin 3), k ≠ k' ∧ V ∈ openSegment ℝ ((D.tile j).pts k) ((D.tile j).pts k')) :
    ∃ (i i' : Fin N), Lemma45Block D HA HB V i i' d := by
  have hnc' : ¬ ∃ p q : ℚ, 0 ≤ p ∧ 0 ≤ q ∧ slen D 2 = (p : ℝ) * slen D 0 + (q : ℝ) * slen D 1 := by
    rintro ⟨p, q, hp, hq, h⟩
    have key : ∀ x : ℚ, 0 ≤ x → (x : ℝ) * x.den = (x.num.toNat : ℝ) := by
      intro x hx
      have h1 : x * (x.den : ℚ) = (x.num : ℚ) := Rat.mul_den_eq_num x
      have h2 : ((x.num.toNat : ℕ) : ℤ) = x.num := Int.toNat_of_nonneg (Rat.num_nonneg.mpr hx)
      have h3 : ((x.num.toNat : ℕ) : ℝ) = (x.num : ℝ) := by exact_mod_cast h2
      rw [h3]; exact_mod_cast h1
    refine hnc (p.den * q.den) (q.num.toNat * p.den) (p.num.toNat * q.den) (Nat.mul_pos p.den_pos q.den_pos) ?_
    push_cast
    rw [← key p hp, ← key q hq, h]
    ring
  have hVAB : V ∈ segment ℝ HA HB := by
    obtain ⟨-, -, -, -, -, -, -, -, hparA, -⟩ := id hA
    obtain ⟨-, -, -, -, -, -, -, -, hparB, -⟩ := id hB
    obtain ⟨cA, hcA, hA'⟩ := hparA.smul
    obtain ⟨cB, hcB, hB'⟩ := hparB.smul
    have a0 : V 0 - HA 0 = cA * d.1 := congrArg Prod.fst hA'
    have a1 : V 1 - HA 1 = cA * d.2 := congrArg Prod.snd hA'
    have b0 : HB 0 - V 0 = cB * d.1 := congrArg Prod.fst hB'
    have b1 : HB 1 - V 1 = cB * d.2 := congrArg Prod.snd hB'
    have hs : 0 < cA + cB := add_pos hcA hcB
    refine ⟨cB / (cA + cB), cA / (cA + cB), (div_pos hcB hs).le, (div_pos hcA hs).le, by field_simp; ring, ?_⟩
    ext n
    fin_cases n
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Fin.zero_eta]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hs.ne']
      linear_combination cA * b0 - cB * a0
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Fin.mk_one]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hs.ne']
      linear_combination cA * b1 - cB * a1
  have hA0 : HA ∈ segment ℝ HA HB := left_mem_segment _ _ _
  have hB0 : HB ∈ segment ℝ HA HB := right_mem_segment _ _ _
  have hsub : segment ℝ HA HB ⊆ ⋃ j, frontier (D.tile j).carrier := by
    have s1 : segment ℝ HA V ⊆ ⋃ j, frontier (D.tile j).carrier := by
      obtain ⟨k, f, g, hk, hf, hfk, hgk, hgf, -, -⟩ := id hA
      rw [← hk, ← hf]
      exact (side_subset_frontier _ hfk hgk hgf).trans (Set.subset_iUnion (fun j => frontier (D.tile j).carrier) iA)
    have s2 : segment ℝ V HB ⊆ ⋃ j, frontier (D.tile j).carrier := by
      obtain ⟨k, f, g, hk, hf, hfk, hgk, hgf, -, -⟩ := id hB
      rw [← hk, ← hf]
      exact (side_subset_frontier _ hfk hgk hgf).trans (Set.subset_iUnion (fun j => frontier (D.tile j).carrier) iB)
    intro x hx
    have hsplit : segment ℝ HA HB ⊆ segment ℝ HA V ∪ segment ℝ V HB := by
      intro y hy
      rw [segment_eq_image'] at hy hVAB
      obtain ⟨t, ht, hty⟩ := hy
      obtain ⟨s, hs, hsV⟩ := hVAB
      dsimp only at hty hsV
      rcases le_or_gt t s with hts | hts
      · left
        rcases eq_or_lt_of_le hs.1 with h0 | h0
        · have : t = 0 := le_antisymm (hts.trans h0.symm.le) ht.1
          rw [← hty, this, zero_smul, add_zero]; exact left_mem_segment _ _ _
        · rw [segment_eq_image']
          refine ⟨t / s, ⟨div_nonneg ht.1 h0.le, (div_le_one h0).2 hts⟩, ?_⟩
          dsimp only
          rw [← hty, ← hsV, add_sub_cancel_left, smul_smul, div_mul_cancel₀ _ h0.ne']
      · right
        have h1 : 0 < 1 - s := by linarith [ht.2]
        rw [segment_eq_image']
        refine ⟨(t - s) / (1 - s), ⟨div_nonneg (by linarith) h1.le, (div_le_one h1).2 (by linarith [ht.2])⟩, ?_⟩
        dsimp only
        have e : HB - V = (1 - s) • (HB - HA) := by rw [← hsV]; module
        rw [e, smul_smul, div_mul_cancel₀ _ h1.ne', ← hty, ← hsV]; module
    rcases hsplit hx with h | h
    · exact s1 h
    · exact s2 h
  have hne : iA ≠ iB := steps_ne D.toRegionDissection hA hB
  rcases hord with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨iA, iB, ⟨hnc', hsub, hne, ⟨HA, V, hA, hA0, hVAB, Or.inr rfl, h1⟩, ⟨V, HB, hB, hVAB, hB0, Or.inl rfl, h2⟩, Or.inr hV⟩⟩
  · exact ⟨iB, iA, ⟨hnc', hsub, hne.symm, ⟨V, HB, hB, hVAB, hB0, Or.inl rfl, h2⟩, ⟨HA, V, hA, hA0, hVAB, Or.inr rfl, h1⟩, Or.inr hV⟩⟩

/-- The head of an edge of `Gamma_c` is an inner point of a side of a tile. -/
theorem gc_head_inner (D : CongruentRegionDissection N) [HasFansC D.toRegionDissection] (idx : Fin N → Equiv.Perm (Fin 3)) (h : CaseC D idx)
    {X H : Plane} (hE : GcEdge D X H) :
    ∃ (j : Fin N) (k k' : Fin 3), k ≠ k' ∧ H ∈ openSegment ℝ ((D.tile j).pts k) ((D.tile j).pts k') := by
  classical
  have hG := h.caseG
  haveI : HasFansC (relabelC D).toRegionDissection := (inferInstance : HasFansC D.toRegionDissection)
  rw [gcEdge_iff] at hE
  have hvert : ∃ i k, ((relabelC D).tile i).pts k = H := ga_edge_vertex _ _ hE
  obtain ⟨κ, _, ⟨F⟩⟩ := HasFansC.fans (D := (relabelC D).toRegionDissection) H hvert
  obtain ⟨d, -, -, hcase⟩ := ga_edge_data (relabelC D) (relabelCIdx idx) hG.hidx hG.hnc hE F
  have hs : ∃ s : AtV (relabelC D).toRegionDissection H, F.q s = (-(F.p s).1, -(F.p s).2) := by
    rcases hcase with ⟨P1, W, Pne, a, b, s, hs⟩ | ⟨P1, W, Pne, a, b, s, hs⟩
    · exact ⟨s, hs.2.2.2.2.2.1⟩
    · exact ⟨s, hs.2.2.2.2.2.1⟩
  obtain ⟨s, hs⟩ := hs
  have hnv : ¬ ∃ k, ((relabelC D).tile s.1).pts k = H := by
    intro hv
    have hc := crs_pos_of_corner (F.hok s) (F.hspec s) hv
    rw [hs] at hc
    unfold crs at hc
    simp only at hc
    nlinarith
  rcases F.hspec s with ⟨k, hk, -⟩ | ⟨-, m, hm0, hpos, -, -⟩
  · exact absurd ⟨k, hk⟩ hnv
  · set T := (relabelC D).tile s.1 with hT
    have hfin : ∀ n : Fin 3, n + 1 ≠ n + 2 ∧ n + 1 ≠ n ∧ n + 2 ≠ n := by decide
    obtain ⟨h12, h1m, h2m⟩ := hfin m
    refine ⟨s.1, m + 1, m + 2, h12, T.basis.coord (m + 1) H, T.basis.coord (m + 2) H, hpos _ h1m, hpos _ h2m, ?_, ?_⟩
    · have hsum := T.basis.sum_coord_apply_eq_one H
      have hperm : ∀ g : Fin 3 → ℝ, ∑ i, g i = g m + g (m + 1) + g (m + 2) := by
        intro g
        rw [Fin.sum_univ_three]
        fin_cases m
        · rfl
        · show g 0 + g 1 + g 2 = g 1 + g 2 + g 0; ring
        · show g 0 + g 1 + g 2 = g 2 + g 0 + g 1; ring
      rw [hperm (fun i => T.basis.coord i H), hm0, zero_add] at hsum
      exact hsum
    · have hcomb := T.basis.linear_combination_coord_eq_self H
      have hperm : ∀ g : Fin 3 → Plane, ∑ i, g i = g m + g (m + 1) + g (m + 2) := by
        intro g
        rw [Fin.sum_univ_three]
        fin_cases m
        · rfl
        · show g 0 + g 1 + g 2 = g 1 + g 2 + g 0; abel
        · show g 0 + g 1 + g 2 = g 2 + g 0 + g 1; abel
      rw [hperm (fun i => T.basis.coord i H • T.basis i), hm0, zero_smul, zero_add] at hcomb
      exact hcomb

/-- **The head of every edge of `Gamma_c` carries the printed block of Lemma 4.5** (with the "inner point of a side" alternative). -/
theorem block_of_gcEdge (D : CongruentRegionDissection N) [HasFansC D.toRegionDissection] (idx : Fin N → Equiv.Perm (Fin 3)) (h : CaseC D idx)
    {X H : Plane} (hE : GcEdge D X H) :
    ∃ (X' Y : Plane) (i i' : Fin N) (d : V2), Lemma45Block D X' Y H i i' d := by
  classical
  have hin := gc_head_inner D idx h hE
  obtain ⟨d, Y, L1, L2, hd, hnb, W1, W2, hL1, hL2, -, -, hcase⟩ := hE
  rcases hcase with ⟨hRun, -⟩ | ⟨hRun, -⟩
  · obtain ⟨L', e, L'', hdec, hne, hall, hene, hH⟩ := hRun
    obtain ⟨hpre, -⟩ := walkT_split W1 hdec
    obtain ⟨e0, he0, h0end⟩ := walkT_last hpre hne
    have S0 := walkT_mem_step hpre e0 he0
    have Se : TriStep (D.tile e.1) d e.2.1 e.2.2 :=
      walkT_mem_step W1 e (by rw [hdec]; exact List.mem_append_right _ (List.mem_cons_self ..))
    have hl0 := hall e0 he0
    rw [h0end] at S0 hl0
    rw [← hH] at S0 hl0 Se hene
    obtain ⟨i, i', hb⟩ := block_of_steps D h.hnc S0 Se (Or.inl ⟨hl0, hene⟩) hin
    exact ⟨_, _, i, i', d, hb⟩
  · obtain ⟨L', e, L'', hdec, hne, hall, hene, hH⟩ := hRun
    obtain ⟨hpre, -⟩ := walkR_split W2 hdec
    obtain ⟨e0, he0, h0end⟩ := walkR_last hpre hne
    have S0 := walkR_mem_step hpre e0 he0
    have Se : TriStep (D.tile e.1) (neg2 d) e.2.2 e.2.1 :=
      walkR_mem_step W2 e (by rw [hdec]; exact List.mem_append_right _ (List.mem_cons_self ..))
    have hl0 := hall e0 he0
    rw [h0end] at S0 hl0
    rw [← hH] at S0 hl0 Se hene
    rw [dist_comm] at hl0 hene
    obtain ⟨i, i', hb⟩ := block_of_steps D h.hnc Se S0 (Or.inr ⟨hene, hl0⟩) hin
    exact ⟨_, _, i, i', neg2 d, hb⟩

/-- **Printed setting: an instance of the hypotheses of Lemma 4.5 exists if and only if `Gamma_c` is non-empty.** -/
theorem exists_block_iff_exists_gcEdge (D : CongruentRegionDissection N) (P : ConvPoly M) (hreg : D.region = P.carrier)
    (idx : Fin N → Equiv.Perm (Fin 3)) (h : CaseC D idx) :
    (∃ (X Y V : Plane) (i i' : Fin N) (d : V2), Lemma45Block D X Y V i i' d) ↔ ∃ X H : Plane, GcEdge D X H := by
  haveI : HasFansC D.toRegionDissection := hasFansC_poly _ P hreg
  constructor
  · rintro ⟨X, Y, V, i, i', d, hb⟩
    obtain ⟨H, hH⟩ := Wk77.lemma45_poly D P hreg idx h.hidx h.hidxA h.hregc hb
    exact ⟨V, H, hH⟩
  · rintro ⟨X, H, hE⟩
    obtain ⟨X', Y, i, i', d, hb⟩ := block_of_gcEdge D idx h hE
    exact ⟨X', Y, H, i, i', d, hb⟩

/-- **Special case where the hypotheses of Lemma 4.5 are contradictory in the printed setting**: `a, b` commensurable and `c` not a rational multiple of `a` (Lemma 4.6). -/
theorem block_unsat_of_comm (D : CongruentRegionDissection N) (P : ConvPoly M) (hreg : D.region = P.carrier)
    (idx : Fin N → Equiv.Perm (Fin 3))
    (hidx : ∀ i k k', dist ((D.tile i).pts k) ((D.tile i).pts k') = dist (D.model.pts (idx i k)) (D.model.pts (idx i k')))
    (hidxA : ∀ i v, D.model.angleAt (idx i v) = (D.tile i).angleAt v) (hregc : ∀ X, cnt D idx X 0 = cnt D idx X 1)
    (hab : Comm (slen D 0) (slen D 1)) (hac : ¬ Comm (slen D 0) (slen D 2))
    {X Y V : Plane} {i i' : Fin N} {d : V2} (hb : Lemma45Block D X Y V i i' d) : False := by
  haveI : HasFansC D.toRegionDissection := hasFansC_poly _ P hreg
  have hC : CaseC D idx := ⟨hidx, hidxA, hregc, notComb_c_of_comm (slen_pos D 2) hab hac⟩
  obtain ⟨H, hH⟩ := Wk77.lemma45_poly D P hreg idx hidx hidxA hregc hb
  exact gc_empty D P hreg idx hC hab hac V H hH

end Wk105
end Erdos634.Draft.LaczFormal.RG

#print axioms Erdos634.Draft.LaczFormal.RG.Wk105.block_of_gcEdge
#print axioms Erdos634.Draft.LaczFormal.RG.Wk105.exists_block_iff_exists_gcEdge
#print axioms Erdos634.Draft.LaczFormal.RG.Wk105.block_unsat_of_comm
