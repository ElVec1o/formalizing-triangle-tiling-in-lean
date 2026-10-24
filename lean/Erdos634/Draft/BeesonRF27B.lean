import Erdos634.Draft.BeesonRF27A
import Erdos634.Draft.BeesonIso2b

/-!
# Beeson (arXiv 1206.1974 v7), Lemma 11.11: counting layer without the `Z` count, and at least three tiles at a boundary vertex (internal working notes, an earlier work stream)

NOTE, UNAUDITED.  Credit: Michael Beeson (arXiv 1206.1974 v7, Lemma 11.11, Theorem 11.18), Rosu, Zhang, Laczkovich (DCG 48 (2012), Sect. 4), Paliy.  Formalization debt, not progress on the /goal outcomes.

* `count_weak`, `leg_counts_weak`, `t1118_cond_weak`: for finsets `U`, `V` of tile indices with `|U cap V| <= 2` (and NO `Z`), `n1 + n2 <= N + 2`; hence `4 s1 <= N + 4` and `2 s1 + s2 <= N + 3`, and with
  `RF27A.t1118_weak` the exclusion of `N in 16..44 \ {20,28,36,44}` follows from `s1 + t1 <= |U|`, `s1 <= t1 + 1`, `s2 <= |V|`, `|U| <= |V|`, at most one leg with `q = 0`, `r, r' >= 1`.
  This removes the obstruction `|Z| >= 3` of internal working notes (O1 (a)): `|Z| >= 2` is all Lemma 11.10 gives, and no `Z` is needed.
* `three_corners_side_vertex`: for a real `CongruentRegionDissection` of a convex polygon by the tile `(alpha, beta, 2 alpha)` (`beta = pi - 3 alpha`, `alpha` not a rational multiple of `pi`), a tile vertex
  `X` on the boundary which is not a polygon corner carries exactly one beta corner and `cnt0 + 2 cnt2 = 3`, so at least three tile corners; `three_tiles_side_vertex`: at least three DISTINCT tiles have a vertex at `X`.
  This is the first paragraph of Lemma 11.11 (at least three tiles at a boundary vertex), the ingredient for `t >= s - 1`.
NOT proved: that the third tile at such a vertex has exactly one vertex on the side and is distinct for distinct vertices (the chain layer, `t >= s - 1`), and `|U cap V| <= 2` (Lemma 11.8).
-/

open scoped Classical
open Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal.Graph Erdos634.Draft.LaczFormal.Thm21 Erdos634.TilePlacement

namespace Erdos634.Draft.BeesonRF27B

theorem count_weak {N : ℕ} (U V : Finset (Fin N)) (hUV : (U ∩ V).card ≤ 2) : U.card + V.card ≤ N + 2 := by
  have h1 : (U ∪ V).card + (U ∩ V).card = U.card + V.card := Finset.card_union_add_card_inter U V
  have h4 : (U ∪ V).card ≤ N := by
    have := Finset.card_le_univ (U ∪ V); simpa using this
  omega

theorem leg_counts_weak {N : ℕ} (U V : Finset (Fin N)) (hUV : (U ∩ V).card ≤ 2)
    (s1 t1 s2 : ℕ) (hU : s1 + t1 ≤ U.card) (ht : s1 ≤ t1 + 1) (hs2 : s2 ≤ V.card) (hle : U.card ≤ V.card) :
    4 * s1 ≤ N + 4 ∧ 2 * s1 + s2 ≤ N + 3 := by
  have h := count_weak U V hUV
  constructor <;> omega

theorem t1118_cond_weak {N : ℕ} (U V : Finset (Fin N)) (hUV : (U ∩ V).card ≤ 2) (t1 : ℕ)
    (k m p q r p' q' r' : ℕ)
    (hU : (p + q + r) + t1 ≤ U.card) (ht : p + q + r ≤ t1 + 1) (hs2 : p' + q' + r' ≤ V.card) (hle : U.card ≤ V.card)
    (hN1 : 16 ≤ N) (hN2 : N ≤ 44) (h20 : N ≠ 20) (h28 : N ≠ 28) (h36 : N ≠ 36) (h44 : N ≠ 44)
    (hk : k < m) (hm : m < 2 * k) (hg : Nat.gcd k m = 1) (hr : 1 ≤ r) (hr' : 1 ≤ r') (hq : 1 ≤ q ∨ 1 ≤ q')
    (hX : p * k ^ 2 + q * (m ^ 2 - k ^ 2) + r * (m * k) = p' * k ^ 2 + q' * (m ^ 2 - k ^ 2) + r' * (m * k))
    (hA : (p * k ^ 2 + q * (m ^ 2 - k ^ 2) + r * (m * k)) ^ 2 = N * k ^ 2 * (m ^ 2 - k ^ 2)) : False := by
  obtain ⟨h1, h2⟩ := leg_counts_weak U V hUV (p + q + r) t1 (p' + q' + r') hU ht hs2 hle
  exact Erdos634.Draft.BeesonRF27A.t1118_weak N k m p q r p' q' r' hN1 hN2 h20 h28 h36 h44 hk hm hg hr hr' hq h1 h2 hX hA

open Erdos634.Draft.LaczFormal Erdos634.Draft.LaczFormal.RG

variable {N M : ℕ} [NeZero M]

theorem three_corners_side_vertex (D : CongruentRegionDissection N) [HasFansC D.toRegionDissection] (P : ConvPoly M) (hreg : D.region = P.carrier)
    (idx : Fin N → Equiv.Perm (Fin 3)) (hidxA : ∀ i v, D.model.angleAt (idx i v) = (D.tile i).angleAt v)
    (hβ : D.model.angleAt 1 = Real.pi - 3 * D.model.angleAt 0) (hγ : D.model.angleAt 2 = 2 * D.model.angleAt 0)
    (hα : ¬ ∃ r : ℚ, D.model.angleAt 0 = (r : ℝ) * Real.pi)
    {X : Plane} (hvert : ∃ j k, (D.tile j).pts k = X) (hnint : X ∉ interior D.region)
    (hnc : ∀ k : Fin M, X ≠ P.v (k + 1)) :
    cnt D idx X 1 = 1 ∧ cnt D idx X 0 + 2 * cnt D idx X 2 = 3 := by
  have hAexp : Asum D idx X = (cnt D idx X 0 : ℝ) * D.model.angleAt 0 + (cnt D idx X 1 : ℝ) * D.model.angleAt 1
      + (cnt D idx X 2 : ℝ) * (2 * D.model.angleAt 0) := by
    unfold Asum; rw [Fin.sum_univ_three, hγ]
  rcases vertex_A D P hreg idx hidxA hvert with ⟨hint, -⟩ | ⟨-, h1 | ⟨k, hk, -⟩⟩
  · exact absurd hint hnint
  · have := vtype_arith (α := D.model.angleAt 0) (β := D.model.angleAt 1) hβ hα _ _ _ 0 1
      (by rw [← hAexp, h1]; push_cast; ring)
    omega
  · exact absurd hk (hnc k)

theorem three_tiles_side_vertex (D : CongruentRegionDissection N) [HasFansC D.toRegionDissection] (P : ConvPoly M) (hreg : D.region = P.carrier)
    (idx : Fin N → Equiv.Perm (Fin 3)) (hidxA : ∀ i v, D.model.angleAt (idx i v) = (D.tile i).angleAt v)
    (hβ : D.model.angleAt 1 = Real.pi - 3 * D.model.angleAt 0) (hγ : D.model.angleAt 2 = 2 * D.model.angleAt 0)
    (hα : ¬ ∃ r : ℚ, D.model.angleAt 0 = (r : ℝ) * Real.pi)
    {X : Plane} (hvert : ∃ j k, (D.tile j).pts k = X) (hnint : X ∉ interior D.region)
    (hnc : ∀ k : Fin M, X ≠ P.v (k + 1)) :
    3 ≤ (Finset.univ.filter (fun i : Fin N => ∃ k, (D.tile i).pts k = X)).card := by
  obtain ⟨h1, h2⟩ := three_corners_side_vertex D P hreg idx hidxA hβ hγ hα hvert hnint hnc
  set C : Finset (Fin N × Fin 3) := Finset.univ.filter (fun p => (D.tile p.1).pts p.2 = X) with hC
  have hsum : ∑ l : Fin 3, cnt D idx X l = C.card := by
    refine Eq.trans ?_ (Finset.card_eq_sum_card_fiberwise (s := C) (f := fun p : Fin N × Fin 3 => idx p.1 p.2) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)).symm
    refine Finset.sum_congr rfl (fun l _ => ?_)
    unfold Erdos634.Draft.LaczFormal.RG.cnt; rw [hC, Finset.filter_filter]
  have hCle : C.card ≤ (Finset.univ.filter (fun i : Fin N => ∃ k, (D.tile i).pts k = X)).card := by
    refine Finset.card_le_card_of_injOn Prod.fst ?_ ?_
    · intro p hp
      simp only [hC, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hp
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq]
      exact ⟨p.2, hp⟩
    · intro p hp q hq hpq
      simp only [hC, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hp hq
      have hi : (p.1 = q.1) := hpq
      have hinj := (D.tile p.1).indep.injective
      obtain ⟨p1, p2⟩ := p; obtain ⟨q1, q2⟩ := q
      simp only at hi hp hq; subst hi
      have : p2 = q2 := hinj (hp.trans hq.symm)
      rw [this]
  rw [Fin.sum_univ_three] at hsum
  omega

end Erdos634.Draft.BeesonRF27B

#print axioms Erdos634.Draft.BeesonRF27B.count_weak
#print axioms Erdos634.Draft.BeesonRF27B.leg_counts_weak
#print axioms Erdos634.Draft.BeesonRF27B.t1118_cond_weak
#print axioms Erdos634.Draft.BeesonRF27B.three_corners_side_vertex
#print axioms Erdos634.Draft.BeesonRF27B.three_tiles_side_vertex
