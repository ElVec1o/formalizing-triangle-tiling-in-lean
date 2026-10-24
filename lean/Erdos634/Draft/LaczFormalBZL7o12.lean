-- Draft/LaczFormalBZL7o12.lean -- Case O, FINAL ASSEMBLY for the Beeson-Zhang L7 polygon setting: `caseO_impossible`.
-- Setting: PolyTiling T of a convex M-gon by the tile (alpha, pi/3 - alpha, 2 pi/3) with opposite sides (a, b, c), alpha not in Q pi, NoGammaCorner, c not commensurable with a.
-- Conclusion: every corner angle is d alpha + e pi/3 with d EVEN (so Case O does not occur).  Uses `bz_poly_ab_comm`, `bz_poly_sides_all_c`, `poly_angles_int`, `caseO_poly`.
-- NAMED OPEN INPUT `hshoe` (not in Lean): the shoelace sum of the edge vectors equals 2 * area = N a b sqrt3 / 2 (shoelace formula for ConvPoly + tile area a b sin gamma / 2 + area additivity).
-- NOTE, UNAUDITED.  Credit: Laczkovich (DCG 48 (2012) Thm 2.1), Beeson-Zhang (arXiv 2604.01314).
import Erdos634.Draft.LaczFormalBZL7o11
import Erdos634.Draft.ThmIsoShBridge
import Erdos634.Draft.ADMCore

set_option maxHeartbeats 800000

open scoped Classical Fin.NatCast
open Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal.Graph Erdos634.Draft.LaczFormal.Thm21 Erdos634.TilePlacement
open Erdos634.Draft.LaczFormal.RG

namespace Erdos634.Draft.LaczFormal.CaseO

variable {N M : ℕ} [NeZero M]

theorem caseO_impossible (T : PolyTiling N M) {α a b c : ℝ} (hα : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi)
    (h : T.C.model.TwoPiThreeData α a b c) (hn : NoGammaCorner T.C T.P) (hac : ¬ Comm a c)
    (hshoe : ∑ j : Fin M, ∑ k : Fin M, (if j < k then cross2 (T.P.e j) (T.P.e k) else 0) = (N : ℝ) * a * b * Real.sqrt 3 / 2) :
    ∃ dF eF : Fin M → ℤ, (∀ i, T.P.angle i = dF i * α + eF i * (Real.pi / 3)) ∧ ∀ i, Even (dF i) := by
  obtain ⟨p, q, hp, hq, hpq⟩ := bz_poly_ab_comm T hα h hn
  have hsides := bz_poly_sides_all_c T hα h hn hac
  obtain ⟨hcos, hc, ha, hb⟩ := cos_alpha_of_TwoPiThree T.C.model h
  have hc2 := Erdos634.Draft.ADMCore.twoPiThree_c_sq' h
  have hsinpos : 0 < Real.sin α := by
    obtain ⟨σ, h0, -⟩ := h
    rw [← h0]; exact sin_angleAt_pos _ _
  choose dF eF hang using poly_angles_int T h hn
  choose mF hm hside using hsides
  -- normalisation: b = lam * p, a = lam * q, c = lam * sqrt K
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  set lam : ℝ := b / p with hlam
  have hlam0 : 0 < lam := by positivity
  have hb0 : 0 < b := hb
  have hb' : b = lam * p := by rw [hlam]; field_simp
  have ha' : a = lam * q := by
    rw [hlam]; field_simp; linarith
  set K : ℕ := p * p + q * q + p * q with hKdef
  have hKpos : (0 : ℝ) < K := by positivity
  have hcK : c = lam * Real.sqrt K := by
    have h1 : c ^ 2 = (lam * Real.sqrt K) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hKpos.le, hc2, ha', hb', hKdef]; push_cast; ring
    exact (sq_eq_sq₀ hc.le (by positivity)).1 h1
  have hKns : ¬ IsSquare K := by
    rintro ⟨r, hr⟩
    apply hac
    have hr0 : 0 < r := by
      rcases Nat.eq_zero_or_pos r with h0 | h0
      · exfalso; subst h0; simp at hr; have : 0 < K := by positivity
        omega
      · exact h0
    refine ⟨r, q, hr0, hq, ?_⟩
    have : Real.sqrt K = r := by
      have : (K : ℝ) = (r : ℝ) * r := by exact_mod_cast hr
      rw [this, Real.sqrt_mul_self (by positivity)]
    rw [hcK, ha', this]; ring
  have hsc := Real.sin_sq_add_cos_sq α
  have h1 : Real.cos α ^ 2 * (4 * c ^ 2) = (a + 2 * b) ^ 2 := by
    rw [hcos, div_pow, div_mul_eq_mul_div, div_eq_iff (by positivity)]; ring
  have hX : Real.sin α ^ 2 * (4 * c ^ 2) = 3 * a ^ 2 := by
    linear_combination (4 * c ^ 2) * hsc - h1 + 4 * hc2
  have hsin : Real.sin α = Real.sqrt 3 * a / (2 * c) := by
    have h3 : (Real.sin α * (2 * c)) ^ 2 = (Real.sqrt 3 * a) ^ 2 := by
      have e : (Real.sqrt 3 * a) ^ 2 = 3 * a ^ 2 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]
      rw [e]; linear_combination hX
    have h4 : Real.sin α * (2 * c) = Real.sqrt 3 * a :=
      (sq_eq_sq₀ (by positivity) (by positivity)).1 h3
    field_simp; linarith
  have hsK : (0 : ℝ) < Real.sqrt K := Real.sqrt_pos.2 hKpos
  have hcos' : Real.cos α = (2 + ((q : ℚ) / p : ℚ)) / (2 * (Real.sqrt K / p)) := by
    rw [hcos, ha', hb', hcK]; push_cast; field_simp; ring
  have hsin' : Real.sin α = (((q : ℚ) / p : ℚ) : ℝ) * Real.sqrt 3 / (2 * (Real.sqrt K / p)) := by
    rw [hsin, ha', hcK]; push_cast; field_simp
  have hnorm : ∀ i : Fin M, ‖T.P.e i‖ = T.P.side i := by
    intro i; unfold ConvPoly.side ConvPoly.e; rw [dist_comm, dist_eq_norm]
  have hside' : ∀ i : Fin M, ‖T.P.e i‖ = mF i * (b * (Real.sqrt K / p)) := by
    intro i
    rw [hnorm, hside i, hcK, hb']; field_simp
  have harea : ∑ j : Fin M, ∑ k : Fin M, (if j < k then cross2 (T.P.e j) (T.P.e k) else 0)
      = b ^ 2 * ((((N : ℚ) * q / (2 * p) : ℚ) : ℝ) * Real.sqrt 3) := by
    rw [hshoe]; push_cast
    rw [ha', hb']; field_simp
  have key := caseO_poly T.P p q K hp hKns α hα hcos' hsin' dF eF hang mF hm hb0 hside' _ harea
  exact ⟨dF, eF, hang, key⟩

#print axioms Erdos634.Draft.LaczFormal.CaseO.caseO_impossible

end Erdos634.Draft.LaczFormal.CaseO
