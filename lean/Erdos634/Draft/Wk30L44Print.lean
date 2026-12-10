import Mathlib
import Erdos634.Draft.LaczFormalRG9WalkA
import Erdos634.Draft.LaczFormalRG9SideC2
import Erdos634.Draft.LaczFormalRGWalk2

/-!
# Wk30L44Print: DCG 48 (2012), Lemmas 4.3 (ii) and 4.4 (ii) for a side of a convex POLYGON, in the print's hypotheses (2026-11-22)

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  No label is raised by this file.
Credit: Miklos Laczkovich (DCG 48 (2012), Lemmas 4.3, 4.4, 4.5, 4.6), Beeson, Beeson-Zhang.

Printed statements (DCG48 pp. 347-348).  Lemma 4.3: "Suppose that a is not a linear combination of b and c with nonnegative rational coefficients.  Let XY be a side of A, and suppose that every
vertex V lying in the interior of the segment XY is normal and is such that no edge of the graph Gamma_a starts from V.  Then ... (ii) If there is a triangle Delta supported by XY such that its
angles on the side XY are beta and gamma, then every triangle supported by XY is a translated copy of Delta.  In particular, the length of XY equals k.a, where k is a positive integer."
Lemma 4.4: the same with `c` for `a`, Gamma_c, "(ii) if there is a triangle Delta supported by XY such its angles on the side XY are alpha and beta, then every triangle supported by XY is a translated
copy of Delta.  In particular, the length of XY equals k.c".  "Normal": `p = r` in `p(alpha+beta) + r gamma = delta` at a vertex of a regular tiling.

This file removes, at REGION level (a convex polygon `P`, a `CongruentRegionDissection` of `P.carrier`), the two gaps that the Wk28 note recorded for the triangle-target bridge:
* the target is a convex polygon and `GaEdge` is the one of `RegionDissection` (`RG.GaEdge`): the polygon forms of Lemma 4.3/4.4 already existed in Lean (`edge_multiple_a`, `edge_multiple_c`), but with
  the hypothesis "counts `(1,1,1)`" in place of the print's "normal" (`p = r`); `edge_normal_counts` below derives `(1,1,1)` from `#alpha = #beta = #gamma` at a vertex of the open edge
  (the half-plane equation `c (alpha + beta + gamma) = pi` forces `c = 1`), no arithmetic hypothesis on the angles;
* the existing forms start the propagation at the FIRST tile of the walk; the print says "if there is a triangle Delta supported by XY".  `walk_prop_any` propagates a property that is copied by
  the next tile in both directions from ANY tile of the walk (Lemma 4.3 (ii), Gamma_a, both directions are in `edge_consec_a`).

Theorems: `edge_normal_counts`, `walk_prop_any`, `lemma43_ii_poly_print` (Gamma_a, any tile), `lemma44_ii_poly_print` (Gamma_c, tile = first of the walk).

DIFFERENCES from the print (still open; DIFFERENCE, not MATCH):
 1. "every triangle supported by XY is a translated copy of Delta" is Lean's "every tile of the walk along XY has the same type pair (same order) as Delta" plus `|XY| = k a` (resp. `k c`); the step
    "same type pair + same side of XY => translate" is not stated.
 2. 4.4 (ii): propagation from the first tile only (the Lean local step `edge_step_pair_c` is forward only).  The hypothesis "no edge of Gamma_c starts from V" is NOT needed: in Case C it is derived
    (`gc_no_boundary`, a point of the boundary of A starts no Gamma_c edge), so the Lean statement is stronger than the print there.
 3. "Normal" is formalised as `#alpha = #beta = #gamma` at V (with the global regularity `#alpha = #beta`); V ranges over the tiling vertices on the open edge.
 4. The walk `W` of tiles supported by XY is the Lean model of "the triangles supported by XY" (existence: `side_walk_exists_poly`).  Parts (i) and (iii) of Lemma 4.3 and (i) of 4.4 (the equation of
    the angles of A at X and Y) are not covered here.
Witnesses: see `Wk30L44Wit` (the 4-tile parallelogram of `FBGD4Par`, hypotheses of `lemma43_ii_poly_print` and `lemma44_ii_poly_print` where satisfiable).
-/

open scoped Classical Fin.NatCast
open Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal.Graph Erdos634.Draft.LaczFormal.Thm21 Erdos634.TilePlacement

namespace Erdos634.Draft.LaczFormal.RG
namespace Wk30L44

variable {N M : ℕ} [NeZero M]

/-- **The print's "normal" at a vertex of an open polygon edge gives counts `(1,1,1)`.** -/
theorem edge_normal_counts (D : CongruentRegionDissection N) [HasFansC D.toRegionDissection] (P : ConvPoly M) (hreg : D.region = P.carrier)
    (idx : Fin N → Equiv.Perm (Fin 3)) (hidxA : ∀ i v, D.model.angleAt (idx i v) = (D.tile i).angleAt v) (i : Fin M) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    {V : Plane} (hV : V = (1 - t) • P.v i + t • P.v (i + 1)) (hvert : ∃ j k, (D.tile j).pts k = V)
    (hn : cnt D idx V 0 = cnt D idx V 1 ∧ cnt D idx V 0 = cnt D idx V 2) :
    cnt D idx V 0 = 1 ∧ cnt D idx V 1 = 1 ∧ cnt D idx V 2 = 1 := by
  classical
  subst hV
  obtain ⟨h01, h02⟩ := hn
  obtain ⟨pT, F, hpd, hpe, hqe, hTgt⟩ := fan_open_edge D.toRegionDissection P hreg i ht0 ht1 hvert
  have hpT : pT ≠ 0 := hpd.ne_left
  have hang := head_angle_sum_gen D idx hidxA F
  have hvirt : ∑ j : Unit, wd (F.pe j) (F.qe j) = Real.pi := by
    rw [Fintype.sum_unique]
    show wd (F.pe ()) (F.qe ()) = Real.pi
    rw [hpe, hqe, wd_ext hpT]
  rw [hvirt] at hang
  set V : Plane := (1 - t) • P.v i + t • P.v (i + 1) with hVd
  have hcorn : 0 < (Corn D.toRegionDissection V).card := by
    obtain ⟨j, k, hk⟩ := hvert
    exact Finset.card_pos.mpr ⟨j, by simp [Corn]; exact ⟨k, hk⟩⟩
  rw [card_corn D idx V, Fin.sum_univ_three] at hcorn
  rw [Fin.sum_univ_three] at hang
  have hsum : D.model.angleAt 0 + D.model.angleAt 1 + D.model.angleAt 2 = Real.pi := by
    have := D.model.angleAt_sum
    simpa [Fin.sum_univ_three] using this
  have hpi := Real.pi_pos
  have hc0 : 0 < cnt D idx V 0 := by omega
  have hcR : (1 : ℝ) ≤ (cnt D idx V 0 : ℝ) := by exact_mod_cast hc0
  rw [← h01, ← h02] at hang
  have hS' : (cnt D idx V 0 : ℝ) * Real.pi + Real.pi * (Strn D.toRegionDissection V).card + Real.pi = 2 * Real.pi := by
    have : (cnt D idx V 0 : ℝ) * D.model.angleAt 0 + cnt D idx V 0 * D.model.angleAt 1 + cnt D idx V 0 * D.model.angleAt 2
        = (cnt D idx V 0 : ℝ) * Real.pi := by rw [← hsum]; ring
    linarith
  have hStr : (Strn D.toRegionDissection V).card = 0 := by
    by_contra hne
    have : (1 : ℝ) ≤ (Strn D.toRegionDissection V).card := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hne
    nlinarith
  rw [hStr] at hS'
  have hc1 : (cnt D idx V 0 : ℝ) = 1 := by
    have : ((cnt D idx V 0 : ℝ) - 1) * Real.pi = 0 := by push_cast at hS'; linarith
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · exact absurd h hpi.ne'
  have hc : cnt D idx V 0 = 1 := by exact_mod_cast hc1
  exact ⟨hc, by omega, by omega⟩

/-- **Propagation along a walk from ANY tile**: a property `R` copied by the next tile (forward) and by the previous tile (backward) holds for every tile of the walk as soon as it holds for one. -/
theorem walk_prop_any (D : RegionDissection N) (P : ConvPoly M) (hreg : D.region = P.carrier) (i : Fin M)
    (R : Fin N × Plane × Plane → Prop)
    (hF : ∀ (e e2 : Fin N × Plane × Plane) (t : ℝ), 0 < t → t < 1 → e.2.2 = (1 - t) • P.v i + t • P.v (i + 1) → e2.2.1 = e.2.2 →
      TriStep (D.tile e.1) (toV2 (P.e i)) e.2.1 e.2.2 → TriStep (D.tile e2.1) (toV2 (P.e i)) e2.2.1 e2.2.2 → R e → R e2)
    (hB : ∀ (e e2 : Fin N × Plane × Plane) (t : ℝ), 0 < t → t < 1 → e.2.2 = (1 - t) • P.v i + t • P.v (i + 1) → e2.2.1 = e.2.2 →
      TriStep (D.tile e.1) (toV2 (P.e i)) e.2.1 e.2.2 → TriStep (D.tile e2.1) (toV2 (P.e i)) e2.2.1 e2.2.2 → R e2 → R e)
    {U Y : Plane} (hY : Y = P.v (i + 1)) {L : List (Fin N × Plane × Plane)} (W : WalkT D (toV2 (P.e i)) U Y L)
    (hU : ∃ s : ℝ, 0 ≤ s ∧ toV2 (U - P.v i) = (s * (toV2 (P.e i)).1, s * (toV2 (P.e i)).2)) :
    ∀ e1 ∈ L, R e1 → ∀ e ∈ L, R e := by
  induction W with
  | nil X => intro e1 h; simp at h
  | @cons j X X' Y L' hS W' ih =>
    intro e1 h1 hR1 e he
    rcases List.mem_cons.mp h1 with h1 | h1
    · subst h1
      exact walk_prop_forward D P hreg i R hF hY (WalkT.cons hS W') hU _ _ rfl hR1 e he
    · cases hL' : L' with
      | nil => rw [hL'] at h1; simp at h1
      | cons e2 L2 =>
        rw [hL'] at W' ih h1 he
        obtain ⟨t, ht0, ht1, hXt, hs'⟩ := junction_param D P hreg i hY hS W' (by simp) hU
        have hX2 : e2.2.1 = X' := by cases W' with | cons _ _ => rfl
        have hS2 : TriStep (D.tile e2.1) (toV2 (P.e i)) e2.2.1 e2.2.2 := by
          cases W' with | cons hS2 _ => exact hS2
        have hall := ih hY hs' e1 h1 hR1
        have hR2 : R e2 := hall e2 (by simp)
        have hRhead : R (j, X, X') := hB (j, X, X') e2 t ht0 ht1 hXt hX2 hS hS2 hR2
        rcases List.mem_cons.mp he with h | h
        · subst h; exact hRhead
        · exact hall e h

/-- **Printed Lemma 4.3 (ii) for a side of a convex polygon, hypotheses of the print.**  `a = slen 0` is not a nonnegative rational combination of `b, c` (`NotComb`), regular tiling,
`XY` = edge `i` of `P`, every tiling vertex in the interior of `XY` normal (`#alpha = #beta = #gamma`) with no edge of `Gamma_a` starting from it.  If SOME triangle of the walk along `XY` has the
type pair `(beta, gamma)` or `(gamma, beta)` (tail, head) on `XY`, every triangle of the walk has that pair and `|XY| = k a` with `k` a positive integer. -/
theorem lemma43_ii_poly_print (D : CongruentRegionDissection N) (P : ConvPoly M) (hreg : D.region = P.carrier)
    (idx : Fin N → Equiv.Perm (Fin 3))
    (hidx : ∀ i k k', dist ((D.tile i).pts k) ((D.tile i).pts k') = dist (D.model.pts (idx i k)) (D.model.pts (idx i k')))
    (hidxA : ∀ i v, D.model.angleAt (idx i v) = (D.tile i).angleAt v) (hregc : ∀ X, cnt D idx X 0 = cnt D idx X 1)
    (hnc : NotComb (slen D 0) (slen D 1) (slen D 2)) (i : Fin M)
    (hnormal : ∀ V : Plane, (∃ j k, (D.tile j).pts k = V) → (∃ t : ℝ, 0 < t ∧ t < 1 ∧ V = (1 - t) • P.v i + t • P.v (i + 1)) →
      (cnt D idx V 0 = cnt D idx V 1 ∧ cnt D idx V 0 = cnt D idx V 2) ∧ ∀ H', ¬ GaEdge D.toRegionDissection (slen D 0) V H')
    {L : List (Fin N × Plane × Plane)} (W : WalkT D.toRegionDissection (toV2 (P.e i)) (P.v i) (P.v (i + 1)) L)
    {a b : Fin 3} (hab : (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1))
    (h0 : ∃ e ∈ L, TyAt D idx e.1 e.2.1 a ∧ TyAt D idx e.1 e.2.2 b) :
    (∀ e ∈ L, TyAt D idx e.1 e.2.1 a ∧ TyAt D idx e.1 e.2.2 b) ∧ ∃ m : ℕ, 0 < m ∧ P.side i = m * slen D 0 := by
  classical
  haveI : HasFansC D.toRegionDissection := hasFansC_poly _ P hreg
  have hC : CaseA D idx := ⟨hidx, hidxA, hnc, hregc⟩
  have hnormv : ∀ V : Plane, (∃ j k, (D.tile j).pts k = V) → (∃ t : ℝ, 0 < t ∧ t < 1 ∧ V = (1 - t) • P.v i + t • P.v (i + 1)) →
      cnt D idx V 0 = 1 ∧ cnt D idx V 1 = 1 ∧ cnt D idx V 2 = 1 := by
    intro V hv ⟨t, ht0, ht1, hVt⟩
    exact edge_normal_counts D P hreg idx hidxA i ht0 ht1 hVt hv (hnormal V hv ⟨t, ht0, ht1, hVt⟩).1
  have hno : ∀ V : Plane, (∃ j k, (D.tile j).pts k = V) → (∃ t : ℝ, 0 < t ∧ t < 1 ∧ V = (1 - t) • P.v i + t • P.v (i + 1)) →
      ∀ H', ¬ GaEdge D.toRegionDissection (slen D 0) V H' := fun V hv ht => (hnormal V hv ht).2
  have hU : ∃ s : ℝ, 0 ≤ s ∧ toV2 (P.v i - P.v i) = (s * (toV2 (P.e i)).1, s * (toV2 (P.e i)).2) :=
    ⟨0, le_rfl, by unfold toV2; ext <;> simp⟩
  have local_step : ∀ (e e2 : Fin N × Plane × Plane) (t : ℝ), 0 < t → t < 1 → e.2.2 = (1 - t) • P.v i + t • P.v (i + 1) → e2.2.1 = e.2.2 →
      TriStep (D.tile e.1) (toV2 (P.e i)) e.2.1 e.2.2 → TriStep (D.tile e2.1) (toV2 (P.e i)) e2.2.1 e2.2.2 →
      ∀ kk1 f1 kk2 f2 : Fin 3, (D.tile e.1).pts kk1 = e.2.1 → (D.tile e.1).pts f1 = e.2.2 → (D.tile e2.1).pts kk2 = e2.2.1 → (D.tile e2.1).pts f2 = e2.2.2 →
      (((idx e.1 kk1 = 1 ∧ idx e.1 f1 = 2) ∨ (idx e.1 kk1 = 2 ∧ idx e.1 f1 = 1)) → idx e2.1 kk2 = idx e.1 kk1 ∧ idx e2.1 f2 = idx e.1 f1) ∧
      (((idx e2.1 kk2 = 1 ∧ idx e2.1 f2 = 2) ∨ (idx e2.1 kk2 = 2 ∧ idx e2.1 f2 = 1)) → idx e2.1 kk2 = idx e.1 kk1 ∧ idx e2.1 f2 = idx e.1 f1) := by
    intro e e2 t ht0 ht1 hVt hX2 hS1 hS2 kk1 f1 kk2 f2 hk1 hf1 hk2 hf2
    have := edge_consec_a D P hreg idx hC i hnormv hno ht0 ht1 hVt (U := e.2.1) (U'' := e2.2.2) (j1 := e.1) (j2 := e2.1) hS1 (by rw [← hX2]; exact hS2)
      kk2 f2 f1 kk1 (by rw [← hX2, ← hk2]) (by rw [hf2]) hf1 hk1
    exact ⟨this.1, this.2.2.2⟩
  have hall : ∀ e ∈ L, TyAt D idx e.1 e.2.1 a ∧ TyAt D idx e.1 e.2.2 b := by
    obtain ⟨e1, he1, hR1⟩ := h0
    refine walk_prop_any D.toRegionDissection P hreg i (fun e => TyAt D idx e.1 e.2.1 a ∧ TyAt D idx e.1 e.2.2 b) ?_ ?_ rfl W hU e1 he1 hR1
    · intro e e2 t ht0 ht1 hVt hX2 hS1 hS2 hRe
      obtain ⟨kk1, f1, hk1, hf1⟩ := step_idx hS1
      obtain ⟨kk2, f2, hk2, hf2⟩ := step_idx hS2
      have ls := (local_step e e2 t ht0 ht1 hVt hX2 hS1 hS2 kk1 f1 kk2 f2 hk1 hf1 hk2 hf2).1
      have ha : idx e.1 kk1 = a := (tyAt_iff hk1 a).mp hRe.1
      have hb : idx e.1 f1 = b := (tyAt_iff hf1 b).mp hRe.2
      have := ls (by rw [ha, hb]; exact hab)
      exact ⟨(tyAt_iff hk2 a).mpr (by rw [this.1, ha]), (tyAt_iff hf2 b).mpr (by rw [this.2, hb])⟩
    · intro e e2 t ht0 ht1 hVt hX2 hS1 hS2 hRe2
      obtain ⟨kk1, f1, hk1, hf1⟩ := step_idx hS1
      obtain ⟨kk2, f2, hk2, hf2⟩ := step_idx hS2
      have ls := (local_step e e2 t ht0 ht1 hVt hX2 hS1 hS2 kk1 f1 kk2 f2 hk1 hf1 hk2 hf2).2
      have ha : idx e2.1 kk2 = a := (tyAt_iff hk2 a).mp hRe2.1
      have hb : idx e2.1 f2 = b := (tyAt_iff hf2 b).mp hRe2.2
      have := ls (by rw [ha, hb]; exact hab)
      exact ⟨(tyAt_iff hk1 a).mpr (by rw [← this.1, ha]), (tyAt_iff hf1 b).mpr (by rw [← this.2, hb])⟩
  refine ⟨hall, ?_⟩
  have hlen : ∀ e ∈ L, dist e.2.1 e.2.2 = slen D 0 := fun e he =>
    step_len_pair D idx hidx (walkT_mem_step W e he) hab (hall e he).1 (hall e he).2
  have hsum := walkT_dist_sum W
  have hsumA : (L.map fun e => dist e.2.1 e.2.2).sum = (L.map fun e => dist e.2.1 e.2.2).length • slen D 0 :=
    List.sum_eq_card_nsmul _ _ (fun x hx => by
      obtain ⟨e', he', rfl⟩ := List.mem_map.mp hx
      exact hlen e' he')
  rw [List.length_map, nsmul_eq_mul] at hsumA
  obtain ⟨e1, he1, -⟩ := h0
  refine ⟨L.length, List.length_pos_of_mem he1, ?_⟩
  rw [ConvPoly.side, ← hsum, hsumA]

theorem notComb_swap {a b c : ℝ} (h : NotComb a b c) : NotComb a c b := by
  intro r p q hr e
  exact h r q p hr (by linarith)

/-- **Printed Lemma 4.4 (ii) for a side of a convex polygon, hypotheses of the print.**  `c = slen 2` is not a nonnegative rational combination of `a, b`, regular tiling, `XY` = edge `i` of `P`,
every tiling vertex in the interior of `XY` normal.  (The print's "no edge of `Gamma_c` starts from V" is not assumed: it holds automatically, `gc_no_boundary`.)  If the FIRST triangle of the
walk along `XY` has the type pair `(alpha, beta)` or `(beta, alpha)` on `XY`, every triangle of the walk has that pair and `|XY| = k c`, `k` a positive integer.  DIFFERENCE: first tile only. -/
theorem lemma44_ii_poly_print (D : CongruentRegionDissection N) (P : ConvPoly M) (hreg : D.region = P.carrier)
    (idx : Fin N → Equiv.Perm (Fin 3))
    (hidx : ∀ i k k', dist ((D.tile i).pts k) ((D.tile i).pts k') = dist (D.model.pts (idx i k)) (D.model.pts (idx i k')))
    (hidxA : ∀ i v, D.model.angleAt (idx i v) = (D.tile i).angleAt v) (hregc : ∀ X, cnt D idx X 0 = cnt D idx X 1)
    (hnc : NotComb (slen D 2) (slen D 0) (slen D 1)) (i : Fin M)
    (hnormal : ∀ V : Plane, (∃ j k, (D.tile j).pts k = V) → (∃ t : ℝ, 0 < t ∧ t < 1 ∧ V = (1 - t) • P.v i + t • P.v (i + 1)) →
      cnt D idx V 0 = cnt D idx V 1 ∧ cnt D idx V 0 = cnt D idx V 2)
    {L : List (Fin N × Plane × Plane)} (W : WalkT D.toRegionDissection (toV2 (P.e i)) (P.v i) (P.v (i + 1)) L)
    {e0 : Fin N × Plane × Plane} (hf : L.head? = some e0)
    {a b : Fin 3} (hab : (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0)) (h0 : TyAt D idx e0.1 e0.2.1 a ∧ TyAt D idx e0.1 e0.2.2 b) :
    (∃ m : ℕ, 0 < m ∧ P.side i = m * slen D 2) := by
  classical
  haveI : HasFansC D.toRegionDissection := hasFansC_poly _ P hreg
  have hC : CaseC D idx := ⟨hidx, hidxA, hregc, notComb_swap hnc⟩
  have hnormv : ∀ V : Plane, (∃ j k, (D.tile j).pts k = V) → (∃ t : ℝ, 0 < t ∧ t < 1 ∧ V = (1 - t) • P.v i + t • P.v (i + 1)) →
      cnt D idx V 0 = 1 ∧ cnt D idx V 1 = 1 ∧ cnt D idx V 2 = 1 := by
    intro V hv ⟨t, ht0, ht1, hVt⟩
    exact edge_normal_counts D P hreg idx hidxA i ht0 ht1 hVt hv (hnormal V hv ⟨t, ht0, ht1, hVt⟩)
  exact edge_multiple_c D P hreg idx hC i hnormv W hf hab h0

end Wk30L44
end Erdos634.Draft.LaczFormal.RG
