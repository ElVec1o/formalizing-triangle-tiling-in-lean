import Erdos634.Draft.L95CFig5Fail
import Erdos634.Draft.L95CFig7Fail
import Erdos634.Draft.L95CFig7Swap
import Erdos634.Draft.LaczFormalL34Final

/-!
# L95C PrintedGaps: Stage B package (Laczkovich DM 140 (1995), Figs. 5 and 7), 2026-10-26

NOTE / UNAUDITED.  Credit: Laczkovich (Discrete Math. 140 (1995) 79-94), Beeson (arXiv 1206.2229, Thm 23/24, Lemma 52), Beeson-Zhang, Zhang, Roșu,
Paliy, Herdt.  Formalization debt, not progress on the /goal outcomes.

`L95C_printed_gaps` collects, as ONE statement, the results of `L95CFig5Fail`, `L95CFig7Fail`, `L95CFig7Swap`.  Every conjunct is relative to the READING of the
printed drawing stated in the docstring of the module that proves it (points, tiles, angle labels); nothing here says "the printed figure is wrong".

1. Fig. 5, first picture (target `(alpha, alpha+beta, alpha+beta)`; four of the five targets of Thm 2.4): the configuration read as in `L95CFig5Fail` has `M` on the
   segment `O BL` iff `N(a0) = a0^4 - (1 - a0^2)^3 >= 0`; for `N(a0) < 0` two of its pieces (the trapezoid and the tile `O M R2`) share an interior point;
   concrete certificates: tile `(2,3,4)` fails (`|OBL| = 4/3`, `|OM| = 9`), tile `(20,9,25)` closes.
2. Fig. 7, fifth picture (equilateral target) and second picture (target `(2 alpha, 2 beta, alpha + beta)`): the configurations read as in `L95CFig7Fail` close iff
   `b <= a` (`alpha >= beta`, `alpha >= pi/6`: `L95CFig7Swap.sin_cmp_iff`); for `a < b` two pieces share an interior point; concrete certificates for the
   tile `(3,5,7)` with `alpha` opposite 3 (fifth picture `|ZM| / |ZBL| = 125/27`).
3. The existing Lean theorems cover the failing ranges by other means: `LaczL28.thm24_all_triples` (all five triples of Thm 2.4, using Beeson's Thm 24 for `N < 0`),
   `LaczL34.thm25_all_triples`, `LaczL35.thm25_printed` (the printed Thm 2.5, with the exchange `alpha <-> beta` of `L95CFig7Swap`), and `fig7_swap_reduction`.
-/

namespace Erdos634.L95C

open Erdos634.L95C.Chart Erdos634.L95C.Fig5 Erdos634.L95C.Fig7

theorem L95C_printed_gaps :
    -- (1) Fig. 5(1): closure iff N >= 0, overlap for N < 0
    (∀ a0 c : ℚ, 0 < a0 → a0 < 1 → 0 < c →
      ((∃ s : ℚ, 0 ≤ s ∧ s ≤ 1 ∧ Fig5.pM a0 c = (s * (Fig5.pBL a0 c).1, s * (Fig5.pBL a0 c).2)) ↔ 0 ≤ Fig5.Nfun a0)) ∧
    (∀ a0 c : ℚ, 0 < a0 → a0 < 1 → 0 < c → Fig5.Nfun a0 < 0 →
      ConvQuad (Fig5.pBL a0 c) (Fig5.pM a0 c) (Fig5.pR2 a0 c) (Fig5.pBR a0 c) ∧
      ∃ q : Pt, IntQuad (Fig5.pBL a0 c) (Fig5.pM a0 c) (Fig5.pR2 a0 c) (Fig5.pBR a0 c) q ∧ IntTri Fig5.pO (Fig5.pM a0 c) (Fig5.pR2 a0 c) q) ∧
    (type_of% @Fig5.fig5_fail_tile234) ∧ (type_of% @Fig5.fig5_closes_tile_20_9_25) ∧ (type_of% @Fig5.fig5_dichotomy) ∧
    -- (2) Fig. 7: fifth and second picture close iff b <= a, overlap for a < b
    (∀ a b : ℚ, 0 < a → 0 < b → ((∃ s : ℚ, 0 ≤ s ∧ s ≤ 1 ∧ Fig7.eM a b = (s * (Fig7.eBL a).1, s * (Fig7.eBL a).2)) ↔ b ≤ a)) ∧
    (∀ a b : ℚ, 0 < a → 0 < b → a < b →
      ConvQuad (Fig7.eBL a) (Fig7.eM a b) (Fig7.eR2 b) (Fig7.eBR a b) ∧
      ∃ q : Pt, IntQuad (Fig7.eBL a) (Fig7.eM a b) (Fig7.eR2 b) (Fig7.eBR a b) q ∧ IntTri Fig7.eZ (Fig7.eM a b) (Fig7.eR2 b) q) ∧
    (type_of% @Fig7.fig7s_L1_on_segment_iff) ∧ (type_of% @Fig7.fig7s_overlap_of_lt) ∧
    (type_of% @Fig7.fig7e_fail_tile357) ∧ (type_of% @Fig7.fig7e_closes_tile537) ∧
    (type_of% @Fig7.fig7s_fail_tile357) ∧ (type_of% @Fig7.fig7s_closes_tile537) ∧
    (∀ α : ℝ, 0 < α → α < Real.pi / 3 → ((Real.sin (Real.pi / 3 - α) / Real.sin α) ^ 3 ≤ 1 ↔ Real.pi / 6 ≤ α)) ∧
    (type_of% @Swap.H_swap_iff) ∧ (type_of% @Swap.fig7_swap_reduction) ∧
    -- (3) the existing Lean theorems that cover the failing ranges by other means
    (type_of% @Erdos634.LaczL28.thm24_all_triples) ∧ (type_of% @Erdos634.LaczL28.N_ne_zero) ∧
    (type_of% @Erdos634.LaczL34.thm25_all_triples) ∧ (type_of% @Erdos634.LaczL35.thm25_printed) :=
  ⟨fun a0 c h0 h1 hc => Fig5.fig5_M_on_segment_iff a0 c h0 h1 hc,
   fun a0 c h0 h1 hc hN => Fig5.fig5_overlap_of_neg a0 c h0 h1 hc hN,
   @Fig5.fig5_fail_tile234, @Fig5.fig5_closes_tile_20_9_25, @Fig5.fig5_dichotomy,
   fun a b ha hb => Fig7.fig7e_M_on_segment_iff a b ha hb,
   fun a b ha hb hab => Fig7.fig7e_overlap_of_lt a b ha hb hab,
   @Fig7.fig7s_L1_on_segment_iff, @Fig7.fig7s_overlap_of_lt,
   @Fig7.fig7e_fail_tile357, @Fig7.fig7e_closes_tile537, @Fig7.fig7s_fail_tile357, @Fig7.fig7s_closes_tile537,
   fun α h0 h1 => Swap.ratio_cube_iff α h0 h1,
   @Swap.H_swap_iff, @Swap.fig7_swap_reduction,
   @Erdos634.LaczL28.thm24_all_triples, @Erdos634.LaczL28.N_ne_zero,
   @Erdos634.LaczL34.thm25_all_triples, @Erdos634.LaczL35.thm25_printed⟩

end Erdos634.L95C

#print axioms Erdos634.L95C.L95C_printed_gaps
