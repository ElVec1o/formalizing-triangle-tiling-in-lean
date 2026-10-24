import Mathlib
import Erdos634.Realizable
import Erdos634.CollarContainM4

/-!
# Beeson map batch 18d: Lemma 50 (arXiv 1206.2229 v4), scaling preserves a tiling

NOTE, UNAUDITED.  Credit: Michael Beeson (1206.2229 v4 Lemma 50 and the Remark after it), Beeson-Rosu, Beeson-Zhang, Zhang,
Laczkovich, Paliy.  Formalization debt, not progress on the /goal outcomes.

* `lemma50_scale`: if `D` is an `N`-tiling by a congruent tile, then for every `κ > 0` there is an `N`-tiling `D'` (same `N`)
  with all side lengths of the model, the target and every tile multiplied by `κ` (the homothety dissection
  `Realizable.scaleDissection`, which is a `CongruentDissection`, so "still a tiling").
* `lemma50_sides`: the integrality half in the printed form: model sides `(a,b,c)` (edges `|P1P2|, |P2P0|, |P0P1|` named
  by hypotheses), `s = a/c = a0/c0` with `b c = c^2 - a^2` (Lemma 3); scaling by `κ = c0^2/c` gives model sides
  `(a0 c0, c0^2 - a0^2, c0^2)`.
* Witness `wit_lemma50`: `D` the one-tile dissection of `Δ_4 = CollarContainM4.delta4`; numerically `(6,5,9)`, `s = 2/3`.
-/

namespace Erdos634.BeesonMap18d

open Erdos634.Geometry Erdos634.Realizable

theorem lemma50_scale {N : ℕ} (D : CongruentDissection N) (κ : ℝ) (hκ : 0 < κ) :
    ∃ D' : CongruentDissection N,
      (∀ i j, dist (D'.model.pts i) (D'.model.pts j) = κ * dist (D.model.pts i) (D.model.pts j)) ∧
      (∀ i j, dist (D'.target.pts i) (D'.target.pts j) = κ * dist (D.target.pts i) (D.target.pts j)) ∧
      (∀ t i j, dist ((D'.tile t).pts i) ((D'.tile t).pts j) = κ * dist ((D.tile t).pts i) ((D.tile t).pts j)) := by
  have hr : κ ≠ 0 := hκ.ne'
  refine ⟨scaleDissection (D.target.pts 0) κ hr D, fun i j => ?_, fun i j => ?_, fun t i j => ?_⟩
  · rw [scaleDissection_model_pts, scaleDissection_model_pts, homothetyEquiv_dist, abs_of_pos hκ]
  · rw [scaleDissection_target_pts, scaleDissection_target_pts, homothetyEquiv_dist, abs_of_pos hκ]
  · show dist ((homothetyEquiv _ κ hr) ((D.tile t).pts i)) ((homothetyEquiv _ κ hr) ((D.tile t).pts j)) = _
    rw [homothetyEquiv_dist, abs_of_pos hκ]

theorem lemma50_sides {N : ℕ} (D : CongruentDissection N) (a b c : ℝ) (a0 c0 : ℕ) (hc : 0 < c) (hc0 : 0 < c0)
    (hbc : b * c = c ^ 2 - a ^ 2) (hs : a * c0 = a0 * c)
    (ha : dist (D.model.pts 1) (D.model.pts 2) = a) (hb : dist (D.model.pts 2) (D.model.pts 0) = b)
    (hcc : dist (D.model.pts 0) (D.model.pts 1) = c) :
    ∃ D' : CongruentDissection N,
      dist (D'.model.pts 1) (D'.model.pts 2) = a0 * c0 ∧ dist (D'.model.pts 2) (D'.model.pts 0) = (c0 : ℝ) ^ 2 - a0 ^ 2 ∧
      dist (D'.model.pts 0) (D'.model.pts 1) = (c0 : ℝ) ^ 2 := by
  have hc0' : (0 : ℝ) < c0 := by exact_mod_cast hc0
  obtain ⟨D', h1, -, -⟩ := lemma50_scale D ((c0 : ℝ) ^ 2 / c) (by positivity)
  refine ⟨D', ?_, ?_, ?_⟩
  · rw [h1, ha]; field_simp; nlinarith
  · rw [h1, hb]
    have hc2 : (c0 : ℝ) ^ 2 = c0 ^ 2 := rfl
    -- b = (c^2 - a^2)/c and a = a0 c / c0
    have ha' : a = a0 * c / c0 := by field_simp; linarith
    have hb' : b = (c ^ 2 - a ^ 2) / c := by field_simp; linarith
    rw [hb', ha']; field_simp
  · rw [h1, hcc]; field_simp

theorem wit_lemma50 : ∃ D : CongruentDissection 1, D.target = delta4 ∧
    (∃ a b c : ℝ, (0:ℝ) < c ∧ b * c = c ^ 2 - a ^ 2 ∧ a * 3 = 2 * c ∧ a = 6 ∧ b = 5 ∧ c = 9) := by
  refine ⟨{ target := delta4, tile := fun _ => delta4,
            covers := Set.iUnion_const _,
            interiors_disjoint := fun i j hij => absurd (Subsingleton.elim i j) hij,
            model := delta4,
            tiles_congruent := fun _ => Tri.Congruent.refl _ }, rfl, 6, 5, 9, by norm_num, by norm_num, by norm_num, rfl, rfl, rfl⟩

end Erdos634.BeesonMap18d

#print axioms Erdos634.BeesonMap18d.lemma50_scale
#print axioms Erdos634.BeesonMap18d.lemma50_sides
#print axioms Erdos634.BeesonMap18d.wit_lemma50
