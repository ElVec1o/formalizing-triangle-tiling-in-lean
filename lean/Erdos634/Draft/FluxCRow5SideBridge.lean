-- Draft/FluxCRow5SideBridge.lean — SCOPING task, private, 2026-09-26. Not imported into All.lean;
-- no existing file edited; no commits.
--
-- TASK (private orchestrator dispatch): scope AUDIT.md row5/§7 (L1)-(L4), the geometric layer
-- Theorem E's side decomposition needs, and attempt a SMALL proof-of-concept if tractable.
--
-- SURVEY DONE FIRST (Rule 0.5): grepped `Draft/*.lean` and `lean/Erdos634/*.lean` for
-- "row5_side", "FluxCRow5SideBridge", "side_walk.*row5" — no hits. Read in full before writing
-- anything: `internal working notes` §7 (this file's (L1)-(L4) are lines 210-213 /
-- 501-505), `Draft/FluxCRow5Bridge.lean` (the corner bridge, P76), `Draft/FluxCRow5Complete.lean`
-- (the consumer, `Row5.twoPiThree_forces_le_three` / `Row5.sixty_forces_not_gt_three`, lines
-- 205-289), `Draft/FluxCRow5.lean` (`Tri.oppLen`, `Row5.equilateral_boundary`, `Row5.area`), and
-- `EdgeWordConversion.lean`/`EdgeChain.lean` (`sideLen`, `side_walk_abc`, `side_walk_congruent`).
--
-- FINDING, stated precisely (the scoping answer).
-- AUDIT.md §7 lists FOUR blockers under "geometric layer (the real cost)":
--   (L1) the flux functional Φ_w on an oriented placement of a real CongruentDissection;
--   (L2) the direction-grid lemma (uniqueness of (j mod 6, k)) for a real dissection;
--   (L3) the equilateral boundary directions / "a tile edge on a side points along the side";
--   (L4) E7b's step from "all ε equal" to "no c-edge on ∂", which needs (L1) at edge level.
-- `FluxCRow5Complete.lean`'s own header (and P76) attribute the SIDE DECOMPOSITION `S = pa+qb+rc`
-- (AUDIT.md's E8, the hypothesis `hside` of `Row5.twoPiThree_forces_le_three` /
-- `Row5.sixty_forces_not_gt_three`) to this SAME (L1)-(L4) block, calling it "a separate,
-- still-unbuilt geometric promotion".
--
-- THAT ATTRIBUTION IS TOO PESSIMISTIC FOR THE EXISTENCE PART OF `hside` (not for E7b's `r = 0`,
-- see below). Generic corpus machinery ALREADY supplies exactly "a side is partitioned into edges
-- of types a, b, c" for ANY `CongruentDissection`, with NO dependence on the flux functional or the
-- direction grid: `Geometry.Dissection.side_walk_abc` (`EdgeChain.lean:645`, VERIFIED, standard
-- axioms) plus `EdgeWordConversion.side_walk_congruent` (`EdgeWordConversion.lean:139`, VERIFIED,
-- standard axioms), which discharges `side_walk_abc`'s edge-length hypothesis automatically for a
-- `CongruentDissection` via `edge_length_trichotomy`. This is precisely the P82 pattern the task
-- asked about ("does existing generic machinery already give this for ANY tile relation") — the
-- answer for the SIDE-DECOMPOSITION EXISTENCE STATEMENT is YES, and it was already used for this
-- exact purpose in row 4/14/15 (`Interface.lean`'s own note on `side_walk_abc` discharging
-- `BaseBeta.walk_base`/`walk_side`).
--
-- THE ONLY REAL WORK IS A NAMING RECONCILIATION, done below, not new geometry: `EdgeWordConversion
-- .sideLen D i := dist (D.model.pts i) (D.model.pts (i+1))` (adjacent-vertex convention) versus
-- `Tri.oppLen T k := dist (T.pts (k+1)) (T.pts (k+2))` (opposite-vertex convention, what
-- `Row5.area`/`Row5.equilateral_boundary`/the `Row5Bridge` corner file all use for the tile's a, b,
-- c). These are related by a FIXED, definitional index shift (`sideLen D i = oppLen D.model
-- (i-1)`), proved by `decide` on the two `Fin 3` shifts below — genuinely not the kind of
-- open-ended "existential permutation bookkeeping" that `FluxCRow5Bridge.lean`'s header
-- deliberately declined to attempt for `hα'/hβ'/hγ'` (that permutation is unknown a priori; this
-- one is the fixed shift baked into the two definitions and needs no case split).
--
-- WHAT THIS FILE DOES: builds `row5_side_decomposition`/`row5_side_decomposition_int`, the E8
-- EXISTENCE half of `hside` (`S = p•a + q•b + r•c`, `p, q, r ≥ 0`), for a real `CongruentDissection`
-- whose target has a side of length `S` and whose model has opposite-side lengths `a, b, c` — no
-- angle, tile-relation, or irrationality hypothesis needed, since `side_walk_abc` never uses them.
--
-- WHAT THIS FILE DOES NOT DO (named precisely, not glossed over):
-- * It does NOT derive the SIGN/VANISHING half `r = 0` that `Row5.sixty_forces_not_gt_three` also
--   needs (`hr0`) — that is exactly E7b, i.e. (L1)/(L4) above, genuinely unbuilt, genuinely needs
--   the flux functional at edge level. The existence half built here is unconditional and applies
--   on BOTH branches; only the `π/3` branch's extra `r = 0` fact remains blocked on (L1)/(L4).
-- * It does NOT derive that all three target sides equal `S` (equilateral) from `hP : ∀ k,
--   D.target.angleAt k = π/3` — that is `Row5.equilateral_boundary`'s own law-of-sines argument,
--   already built in `FluxCRow5.lean`; the theorem below takes the single side length `S` as an
--   explicit hypothesis (which `equilateral_boundary` supplies) rather than re-deriving it, to keep
--   this file's geometric content limited to the reconciliation stated above.
-- * It does NOT assemble a full instance of `Row5.twoPiThree_forces_le_three` (that needs `hc2`,
--   `hD`, `hab2` from `Row5.area`/`Row5.equilateral_boundary`'s closed forms, threading several
--   files together) — out of scope for a small POC; `row5_side_decomposition_int`'s conclusion is
--   stated in exactly `hside`'s shape so that assembly is now bookkeeping, not new geometry.
-- * It does NOT touch `FluxCRow5Bridge.lean`'s corner-count layer (a different sub-bridge; P76).
-- * Non-vacuity: unconditional in its own right (no dissection existence needed to state or prove
--   it); as always, no real `CongruentDissection` of an equilateral target by an irrational π/3 or
--   2π/3 tile is known in the corpus, so composing this with Theorem E's full hypothesis set
--   inherits the same standing conditionality as `FluxCRow5Complete.lean`/`FluxCRow5Bridge.lean`
--   (not a new gap).
import Erdos634.EdgeWordConversion
import Erdos634.Draft.FluxCRow5

namespace Erdos634.Row5SideBridge

open Erdos634.Geometry

variable {N : ℕ}

/-- **Naming reconciliation.** `EdgeWordConversion.sideLen`'s adjacent-vertex convention and
`Tri.oppLen`'s opposite-vertex convention differ by the fixed shift `i ↦ i - 1` on `Fin 3` — a
`decide`-checkable fact about the two `Fin 3` indices, not a new geometric input. -/
theorem sideLen_eq_oppLen (D : CongruentDissection N) :
    Erdos634.EdgeWordConversion.sideLen D 0 = D.model.oppLen 2 ∧
    Erdos634.EdgeWordConversion.sideLen D 1 = D.model.oppLen 0 ∧
    Erdos634.EdgeWordConversion.sideLen D 2 = D.model.oppLen 1 := by
  have h20 : (2 : Fin 3) + 1 = 0 := by decide
  have h21 : (2 : Fin 3) + 2 = 1 := by decide
  have h01 : (0 : Fin 3) + 1 = 1 := by decide
  have h02 : (0 : Fin 3) + 2 = 2 := by decide
  have h11 : (1 : Fin 3) + 1 = 2 := by decide
  have h12 : (1 : Fin 3) + 2 = 0 := by decide
  refine ⟨?_, ?_, ?_⟩
  · show dist (D.model.pts 0) (D.model.pts 1) = dist (D.model.pts (2 + 1)) (D.model.pts (2 + 2))
    rw [h20, h21]
  · show dist (D.model.pts 1) (D.model.pts (1 + 1)) = dist (D.model.pts (0 + 1)) (D.model.pts (0 + 2))
    rw [h01, h02, h11]
  · show dist (D.model.pts 2) (D.model.pts (2 + 1)) = dist (D.model.pts (1 + 1)) (D.model.pts (1 + 2))
    rw [h20, h11, h12]

/-- **The E8 side-decomposition EXISTENCE half, unconditional.** For a real `CongruentDissection`
whose target's `0`-side has length `S` and whose model's opposite-side lengths are `a, b, c`, `S`
is a nonnegative-integer combination of `a, b, c` — the shape `Row5.twoPiThree_forces_le_three` /
`Row5.sixty_forces_not_gt_three` need for `hside`, built here from `side_walk_abc` alone (no angle
or tile-relation hypothesis). -/
theorem row5_side_decomposition (D : CongruentDissection N) (a b c S : ℝ)
    (ha : D.model.oppLen 0 = a) (hb : D.model.oppLen 1 = b) (hc : D.model.oppLen 2 = c)
    (hS : dist (D.target.pts 0) (D.target.pts 1) = S) :
    ∃ p q r : ℕ, S = (p : ℝ) * a + (q : ℝ) * b + (r : ℝ) * c ∧ p + q + r ≤ 3 * N := by
  obtain ⟨P, Q, R, hPQR, hcard⟩ := Erdos634.EdgeWordConversion.side_walk_congruent D 0
  obtain ⟨e0, e1, e2⟩ := sideLen_eq_oppLen D
  have h01 : (0 : Fin 3) + 1 = 1 := by decide
  rw [h01] at hPQR
  rw [e0, e1, e2, ha, hb, hc, hS] at hPQR
  exact ⟨Q, R, P, by linarith [hPQR], by omega⟩

/-- **The ℤ form, matching `Row5.twoPiThree_forces_le_three`'s `hside`/`hp0`/`hq0` exactly.** -/
theorem row5_side_decomposition_int (D : CongruentDissection N) (a b c S : ℝ)
    (ha : D.model.oppLen 0 = a) (hb : D.model.oppLen 1 = b) (hc : D.model.oppLen 2 = c)
    (hS : dist (D.target.pts 0) (D.target.pts 1) = S) :
    ∃ p q r : ℤ, 0 ≤ p ∧ 0 ≤ q ∧ S = (p : ℝ) * a + (q : ℝ) * b + (r : ℝ) * c := by
  obtain ⟨p, q, r, heq, -⟩ := row5_side_decomposition D a b c S ha hb hc hS
  exact ⟨(p : ℤ), (q : ℤ), (r : ℤ), by positivity, by positivity, by push_cast; exact heq⟩

end Erdos634.Row5SideBridge

#print axioms Erdos634.Row5SideBridge.sideLen_eq_oppLen
#print axioms Erdos634.Row5SideBridge.row5_side_decomposition
#print axioms Erdos634.Row5SideBridge.row5_side_decomposition_int
