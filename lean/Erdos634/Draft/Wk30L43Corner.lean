import Mathlib
import Erdos634.Draft.Wk30L44Print
import Erdos634.Draft.LaczFormalRG9Ia1
import Erdos634.Draft.LaczFormalRG11Corner
import Erdos634.Draft.LaczFormalRG9Count
import Erdos634.Draft.LaczFormalRG9Geo
import Erdos634.Draft.LaczFormalRG4IVa

/-!
# Wk30L43Corner: DCG 48 (2012), Lemma 4.3 (i), (iii) and Lemma 4.4 (i) for a side of a convex polygon, in the print's terms (2026-11-22)

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  No label is raised by this file.
Credit: Miklos Laczkovich (DCG 48 (2012), Lemmas 4.3, 4.4 and their proofs, Fig. 3, 4), Beeson, Beeson-Zhang.

Printed statements (pp. 347-348), `XY` = side `i` of the convex polygon `A`, `X = v_i`, `Y = v_{i+1}`, every vertex in the interior of `XY` normal and with no edge of `Gamma_a` (resp. `Gamma_c`) starting from it:
 4.3 (i): at least one of the angles of A at X and Y is such that the corresponding equation is `p(alpha+beta) = delta`, `p` a positive integer.
 4.3 (iii): if no edge of Gamma_a starts from X or from Y, at least one of the angles of A at X and Y has an equation different from `alpha + beta = delta`.
 4.4 (i): the same as 4.3 (i) for Gamma_c (c not a nonnegative rational combination of a, b).
The "equation at a vertex V" `p(alpha+beta) + r gamma = delta` of the regular tiling is read off the corner counts `(p, p, r) = (cnt 0, cnt 1, cnt 2)`: `p(alpha+beta) = delta` is `cnt 2 = 0 /\ 1 <= cnt 0`;
`alpha + beta = delta` is `cnt = (1,1,0)`.  Lean pieces used: `RG9Ia1.side_no_gg_a` (4.3 (i)), `RG11Corner.side_no_ab_a` (4.3 (iii)), `RG9Side.walk_gamma_n` (4.4 (i)), `corner_A` (the corner equation `p(pi-gamma)+r gamma = angle of A`).
New here: `corner_dich` (convexity: a corner has `r = 0` or `p = 0`, "It follows from the convexity of A that the equation at X is of the form p(alpha+beta) = delta or r gamma = delta"), and the three
print-form statements `lemma43_i_poly_print`, `lemma43_iii_poly_print`, `lemma44_i_poly_print`.

DIFFERENCES from the print (DIFFERENCE, not MATCH): the same items 3 and 4 as `Wk30L44Print` (normality as counts, tiling vertices on the open side); for 4.4 the hypothesis "no edge of Gamma_c starts at V" is dropped (derived).
Witnesses: none in this file (4.3 (i)/(iii) and 4.4 (i) are used in proofs by contradiction; see `Wk30L44Wit` for the vacuity-free hypotheses that are witnessed, and its header for what is missing).
-/

open scoped Classical Fin.NatCast
open Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal.Graph Erdos634.Draft.LaczFormal.Thm21 Erdos634.TilePlacement

namespace Erdos634.Draft.LaczFormal.RG
namespace Wk30L43C

variable {N M : ℕ} [NeZero M]

theorem cnt_pos' {D : CongruentRegionDissection N} {idx : Fin N → Equiv.Perm (Fin 3)} {X : Plane} {j : Fin N} {k : Fin 3}
    (h : (D.tile j).pts k = X) : 1 ≤ cnt D idx X (idx j k) := by
  classical
  unfold cnt
  exact Finset.card_pos.mpr ⟨(j, k), by simp [h]⟩

/-- **Convexity at a polygon vertex**: with `#alpha = #beta`, the equation at a vertex of `A` is `p(alpha+beta) = delta` (`#gamma = 0`, `p >= 1`) or `r gamma = delta` (`#alpha = 0`, `r >= 1`). -/
theorem corner_dich (D : CongruentRegionDissection N) [HasFansC D.toRegionDissection] (P : ConvPoly M) (hreg : D.region = P.carrier)
    (idx : Fin N → Equiv.Perm (Fin 3)) (hidxA : ∀ i v, D.model.angleAt (idx i v) = (D.tile i).angleAt v) (hregc : ∀ X, cnt D idx X 0 = cnt D idx X 1)
    (k : Fin M) :
    (cnt D idx (P.v (k + 1)) 2 = 0 ∧ 1 ≤ cnt D idx (P.v (k + 1)) 0) ∨ (cnt D idx (P.v (k + 1)) 0 = 0 ∧ 1 ≤ cnt D idx (P.v (k + 1)) 2) := by
  classical
  have hvert : ∃ j k', (D.tile j).pts k' = P.v (k + 1) := poly_vertex_is_tile_vertex D.toRegionDissection P hreg (k + 1)
  have hA := corner_A D P hreg idx hidxA k hvert
  have hE := Asum_eq D idx hregc (P.v (k + 1))
  have hpos := Asum_pos D idx hvert
  have hlt := (polyAngle_bounds P (k + 1)).2
  have hg := model_angle_pos' D 2
  have hsum := D.model.angleAt_sum
  have hg0 := model_angle_pos' D 0
  have hg1 := model_angle_pos' D 1
  have hpg : 0 < Real.pi - D.model.angleAt 2 := by simp [Fin.sum_univ_three] at hsum; linarith
  rw [hE] at hA hpos
  rcases Nat.eq_zero_or_pos (cnt D idx (P.v (k + 1)) 0) with h0 | h0
  · rcases Nat.eq_zero_or_pos (cnt D idx (P.v (k + 1)) 2) with h2 | h2
    · rw [h0, h2] at hpos; simp at hpos
    · exact Or.inr ⟨h0, h2⟩
  · rcases Nat.eq_zero_or_pos (cnt D idx (P.v (k + 1)) 2) with h2 | h2
    · exact Or.inl ⟨h2, h0⟩
    · exfalso
      have a0 : (1 : ℝ) ≤ cnt D idx (P.v (k + 1)) 0 := by exact_mod_cast h0
      have a2 : (1 : ℝ) ≤ cnt D idx (P.v (k + 1)) 2 := by exact_mod_cast h2
      nlinarith

theorem corner_dich_at (D : CongruentRegionDissection N) [HasFansC D.toRegionDissection] (P : ConvPoly M) (hreg : D.region = P.carrier)
    (idx : Fin N → Equiv.Perm (Fin 3)) (hidxA : ∀ i v, D.model.angleAt (idx i v) = (D.tile i).angleAt v) (hregc : ∀ X, cnt D idx X 0 = cnt D idx X 1)
    (i : Fin M) :
    (cnt D idx (P.v i) 2 = 0 ∧ 1 ≤ cnt D idx (P.v i) 0) ∨ (cnt D idx (P.v i) 0 = 0 ∧ 1 ≤ cnt D idx (P.v i) 2) := by
  have := corner_dich D P hreg idx hidxA hregc (i - 1)
  rwa [sub_add_cancel] at this

/-- Tile types at a vertex with no `alpha`, `beta` corner are all `gamma`. -/
theorem tyAt_two_of_cnt {D : CongruentRegionDissection N} {idx : Fin N → Equiv.Perm (Fin 3)} {X : Plane} {j : Fin N}
    (hc0 : cnt D idx X 0 = 0) (hc1 : cnt D idx X 1 = 0) : TyAt D idx j X 2 := by
  intro k hk
  have h := cnt_pos' (idx := idx) hk
  by_contra hne
  have : idx j k = 0 ∨ idx j k = 1 := by
    generalize idx j k = z at hne
    revert z; decide
  rcases this with e | e
  · rw [e] at h; omega
  · rw [e] at h; omega

/-- **Printed Lemma 4.3 (i), side of a convex polygon**: at least one of the two ends of the side has an equation `p(alpha+beta) = delta` (`cnt 2 = 0`, `p = cnt 0 >= 1`). -/
theorem lemma43_i_poly_print (D : CongruentRegionDissection N) (P : ConvPoly M) (hreg : D.region = P.carrier)
    (idx : Fin N → Equiv.Perm (Fin 3))
    (hidx : ∀ i k k', dist ((D.tile i).pts k) ((D.tile i).pts k') = dist (D.model.pts (idx i k)) (D.model.pts (idx i k')))
    (hidxA : ∀ i v, D.model.angleAt (idx i v) = (D.tile i).angleAt v) (hregc : ∀ X, cnt D idx X 0 = cnt D idx X 1)
    (hnc : NotComb (slen D 0) (slen D 1) (slen D 2)) (i : Fin M)
    (hnormal : ∀ V : Plane, (∃ j k, (D.tile j).pts k = V) → (∃ t : ℝ, 0 < t ∧ t < 1 ∧ V = (1 - t) • P.v i + t • P.v (i + 1)) →
      (cnt D idx V 0 = cnt D idx V 1 ∧ cnt D idx V 0 = cnt D idx V 2) ∧ ∀ H', ¬ GaEdge D.toRegionDissection (slen D 0) V H') :
    (cnt D idx (P.v i) 2 = 0 ∧ 1 ≤ cnt D idx (P.v i) 0) ∨ (cnt D idx (P.v (i + 1)) 2 = 0 ∧ 1 ≤ cnt D idx (P.v (i + 1)) 0) := by
  classical
  haveI : HasFansC D.toRegionDissection := hasFansC_poly _ P hreg
  have hC : CaseA D idx := ⟨hidx, hidxA, hnc, hregc⟩
  have hnormv : ∀ V : Plane, (∃ j k, (D.tile j).pts k = V) → (∃ t : ℝ, 0 < t ∧ t < 1 ∧ V = (1 - t) • P.v i + t • P.v (i + 1)) →
      cnt D idx V 0 = 1 ∧ cnt D idx V 1 = 1 ∧ cnt D idx V 2 = 1 := by
    intro V hv ⟨t, ht0, ht1, hVt⟩
    exact Wk30L44.edge_normal_counts D P hreg idx hidxA i ht0 ht1 hVt hv (hnormal V hv ⟨t, ht0, ht1, hVt⟩).1
  have hno : ∀ V : Plane, (∃ j k, (D.tile j).pts k = V) → (∃ t : ℝ, 0 < t ∧ t < 1 ∧ V = (1 - t) • P.v i + t • P.v (i + 1)) →
      ∀ H', ¬ GaEdge D.toRegionDissection (slen D 0) V H' := fun V hv ht => (hnormal V hv ht).2
  by_contra hcon
  push Not at hcon
  obtain ⟨hX, hY⟩ := hcon
  have dX := corner_dich_at D P hreg idx hidxA hregc i
  have dY := corner_dich_at D P hreg idx hidxA hregc (i + 1)
  have xX : cnt D idx (P.v i) 0 = 0 ∧ 1 ≤ cnt D idx (P.v i) 2 := by
    rcases dX with ⟨h1, h2⟩ | h
    · exfalso; have := hX h1; omega
    · exact h
  have xY : cnt D idx (P.v (i + 1)) 0 = 0 ∧ 1 ≤ cnt D idx (P.v (i + 1)) 2 := by
    rcases dY with ⟨h1, h2⟩ | h
    · exfalso; have := hY h1; omega
    · exact h
  obtain ⟨L, e0, el, hW, hh, hl, hs1, hs2, -, -⟩ := edge_data D P hreg i
  have t0 : TyAt D idx e0.1 e0.2.1 2 := by
    rw [hs1]; exact tyAt_two_of_cnt xX.1 (by rw [← hregc]; exact xX.1)
  have t1 : TyAt D idx el.1 el.2.2 2 := by
    rw [hs2]; exact tyAt_two_of_cnt xY.1 (by rw [← hregc]; exact xY.1)
  exact side_no_gg_a D P hreg idx hC i hnormv hno hW hh hl t0 t1

/-- **Printed Lemma 4.3 (iii), side of a convex polygon**: if no edge of `Gamma_a` starts from `X` or `Y`, the equations at `X` and `Y` are not both `alpha + beta = delta` (counts `(1,1,0)`). -/
theorem lemma43_iii_poly_print (D : CongruentRegionDissection N) (P : ConvPoly M) (hreg : D.region = P.carrier)
    (idx : Fin N → Equiv.Perm (Fin 3))
    (hidx : ∀ i k k', dist ((D.tile i).pts k) ((D.tile i).pts k') = dist (D.model.pts (idx i k)) (D.model.pts (idx i k')))
    (hidxA : ∀ i v, D.model.angleAt (idx i v) = (D.tile i).angleAt v) (hregc : ∀ X, cnt D idx X 0 = cnt D idx X 1)
    (hnc : NotComb (slen D 0) (slen D 1) (slen D 2)) (i : Fin M)
    (hnormal : ∀ V : Plane, (∃ j k, (D.tile j).pts k = V) → (∃ t : ℝ, 0 < t ∧ t < 1 ∧ V = (1 - t) • P.v i + t • P.v (i + 1)) →
      (cnt D idx V 0 = cnt D idx V 1 ∧ cnt D idx V 0 = cnt D idx V 2) ∧ ∀ H', ¬ GaEdge D.toRegionDissection (slen D 0) V H')
    (hnoX : ∀ H', ¬ GaEdge D.toRegionDissection (slen D 0) (P.v i) H') (hnoY : ∀ H', ¬ GaEdge D.toRegionDissection (slen D 0) (P.v (i + 1)) H') :
    ¬ ((cnt D idx (P.v i) 0 = 1 ∧ cnt D idx (P.v i) 1 = 1 ∧ cnt D idx (P.v i) 2 = 0) ∧
       (cnt D idx (P.v (i + 1)) 0 = 1 ∧ cnt D idx (P.v (i + 1)) 1 = 1 ∧ cnt D idx (P.v (i + 1)) 2 = 0)) := by
  classical
  haveI : HasFansC D.toRegionDissection := hasFansC_poly _ P hreg
  have hC : CaseA D idx := ⟨hidx, hidxA, hnc, hregc⟩
  have hnormv : ∀ V : Plane, (∃ j k, (D.tile j).pts k = V) → (∃ t : ℝ, 0 < t ∧ t < 1 ∧ V = (1 - t) • P.v i + t • P.v (i + 1)) →
      cnt D idx V 0 = 1 ∧ cnt D idx V 1 = 1 ∧ cnt D idx V 2 = 1 := by
    intro V hv ⟨t, ht0, ht1, hVt⟩
    exact Wk30L44.edge_normal_counts D P hreg idx hidxA i ht0 ht1 hVt hv (hnormal V hv ⟨t, ht0, ht1, hVt⟩).1
  have hno : ∀ V : Plane, (∃ j k, (D.tile j).pts k = V) → (∃ t : ℝ, 0 < t ∧ t < 1 ∧ V = (1 - t) • P.v i + t • P.v (i + 1)) →
      ∀ H', ¬ GaEdge D.toRegionDissection (slen D 0) V H' := fun V hv ht => (hnormal V hv ht).2
  rintro ⟨⟨a0, a1, a2⟩, ⟨b0, b1, b2⟩⟩
  exact side_no_ab_a D P hreg idx hC i hnormv hno a0 a1 a2 b0 b1 b2 hnoX hnoY

/-- **Printed Lemma 4.4 (i), side of a convex polygon**: with `c` not a nonnegative rational combination of `a, b`, at least one end of the side has an equation `p(alpha+beta) = delta`.
(Proof of the print: `gamma` at the tail of the first tile is copied to the last tile, whose head then carries `alpha` or `beta`: `walk_gamma_n`.) -/
theorem lemma44_i_poly_print (D : CongruentRegionDissection N) (P : ConvPoly M) (hreg : D.region = P.carrier)
    (idx : Fin N → Equiv.Perm (Fin 3))
    (hidx : ∀ i k k', dist ((D.tile i).pts k) ((D.tile i).pts k') = dist (D.model.pts (idx i k)) (D.model.pts (idx i k')))
    (hidxA : ∀ i v, D.model.angleAt (idx i v) = (D.tile i).angleAt v) (hregc : ∀ X, cnt D idx X 0 = cnt D idx X 1)
    (hnc : NotComb (slen D 2) (slen D 0) (slen D 1)) (i : Fin M)
    (hnormal : ∀ V : Plane, (∃ j k, (D.tile j).pts k = V) → (∃ t : ℝ, 0 < t ∧ t < 1 ∧ V = (1 - t) • P.v i + t • P.v (i + 1)) →
      cnt D idx V 0 = cnt D idx V 1 ∧ cnt D idx V 0 = cnt D idx V 2) :
    (cnt D idx (P.v i) 2 = 0 ∧ 1 ≤ cnt D idx (P.v i) 0) ∨ (cnt D idx (P.v (i + 1)) 2 = 0 ∧ 1 ≤ cnt D idx (P.v (i + 1)) 0) := by
  classical
  haveI : HasFansC D.toRegionDissection := hasFansC_poly _ P hreg
  have hC : CaseC D idx := ⟨hidx, hidxA, hregc, Wk30L44.notComb_swap hnc⟩
  have hnormv : ∀ V : Plane, (∃ j k, (D.tile j).pts k = V) → (∃ t : ℝ, 0 < t ∧ t < 1 ∧ V = (1 - t) • P.v i + t • P.v (i + 1)) →
      cnt D idx V 0 = 1 ∧ cnt D idx V 1 = 1 ∧ cnt D idx V 2 = 1 := by
    intro V hv ⟨t, ht0, ht1, hVt⟩
    exact Wk30L44.edge_normal_counts D P hreg idx hidxA i ht0 ht1 hVt hv (hnormal V hv ⟨t, ht0, ht1, hVt⟩)
  by_cases hX : cnt D idx (P.v i) 2 = 0 ∧ 1 ≤ cnt D idx (P.v i) 0
  · exact Or.inl hX
  right
  have dX := corner_dich_at D P hreg idx hidxA hregc i
  have xX : cnt D idx (P.v i) 0 = 0 ∧ 1 ≤ cnt D idx (P.v i) 2 := by
    rcases dX with h | h
    · exact absurd h hX
    · exact h
  obtain ⟨L, e0, el, hW, hh, hl, hs1, hs2, hT0, hT1⟩ := edge_data D P hreg i
  have t0 : TyAt D idx e0.1 e0.2.1 2 := by
    rw [hs1]; exact tyAt_two_of_cnt xX.1 (by rw [← hregc]; exact xX.1)
  have t1 : TyAt D idx el.1 el.2.1 2 := walk_gamma_n D P hreg idx hC i hnormv hW hh hl t0
  obtain ⟨kk, f, g, hk, hf, hfk, hgk, hgf, -, -⟩ := hT1
  have e1 : idx el.1 kk = 2 := (tyAt_iff hk 2).mp t1
  have hne : idx el.1 f ≠ 2 := fun h => hfk (by have := (idx el.1).injective (h.trans e1.symm); exact this)
  have hY : 1 ≤ cnt D idx (P.v (i + 1)) 0 := by
    have h := cnt_pos' (idx := idx) (hf.trans hs2)
    have hz : ∀ z : Fin 3, z ≠ 2 → z = 0 ∨ z = 1 := by decide
    rcases hz _ hne with e | e
    · rw [e] at h; exact h
    · rw [e] at h; rw [hregc]; exact h
  rcases corner_dich_at D P hreg idx hidxA hregc (i + 1) with h | h
  · exact h
  · omega

end Wk30L43C
end Erdos634.Draft.LaczFormal.RG
