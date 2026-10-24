import Erdos634.Draft.BeesonRF19C
import Erdos634.Draft.BeesonMap28c

/-!
# Beeson 1206.2229 v4, Lemma 25: assembly on a real `CongruentDissection`, and a witness

NOTE, UNAUDITED.  Credit: Michael Beeson (arXiv 1206.2229 v4, Lemmas 21, 22, 25), Beeson-Rosu, Zhang, Laczkovich, Paliy.  Formalization debt, not progress on the /goal outcomes.

`lemma25_agg` combines `BeesonRF19C` for a congruent dissection whose model sides are `A = |m1 m2|`, `B = |m0 m2|`, `C = |m0 m1|` (every tile edge is one of them,
`BeesonFan9.elen_cases`).  Hypothesis `h` is the per-tile value of printed Lemma 21 (`f = Phi_1`: `w0 = (1,1,1)`, `m_i = +-1`), not derived here.  The maximal-segment decomposition is NOT formalized
(see `BeesonRF19C`).  `lemma25_witness`: on the real 28-tiling (`BeesonMap28c.lemma24_witness`, `3 alpha + 2 beta = pi`) with `f = 0` all hypotheses hold (so the structure is satisfiable; a
nonzero `f` needs printed Lemma 21 for every tile, which the corpus has only as `BeesonFan4L21.tile_vals` with its own hypothesis).
-/

open scoped Classical

namespace Erdos634.Draft.BeesonRF19

open Erdos634.Geometry

variable {N : ℕ}

theorem lemma25_agg (D : CongruentDissection N) (f : Dir → ℤ) (hodd : ∀ d, f (Dir.neg d) = - f d)
    (m : Fin N → ℤ) (w0 : Fin 3 → ℤ)
    (h : ∀ i, ∑ k : Fin 3, f (D.eDir (i, k)) •
      ev D.toDissection (dist (D.model.pts 1) (D.model.pts 2)) (dist (D.model.pts 0) (D.model.pts 2))
        (dist (D.model.pts 0) (D.model.pts 1)) (i, k) = m i • w0) :
    (∀ d, dotv (dist (D.model.pts 1) (D.model.pts 2)) (dist (D.model.pts 0) (D.model.pts 2)) (dist (D.model.pts 0) (D.model.pts 1))
        (Vd D.toDissection (ev D.toDissection (dist (D.model.pts 1) (D.model.pts 2)) (dist (D.model.pts 0) (D.model.pts 2))
          (dist (D.model.pts 0) (D.model.pts 1))) d -
         Vd D.toDissection (ev D.toDissection (dist (D.model.pts 1) (D.model.pts 2)) (dist (D.model.pts 0) (D.model.pts 2))
          (dist (D.model.pts 0) (D.model.pts 1))) (Dir.neg d)) = 0) ∧
    (∑ i, m i) • w0 =
      ∑ j : Fin 3, f (D.target.leftUnit j) • (∑ e ∈ D.sideEdges j, ev D.toDissection (dist (D.model.pts 1) (D.model.pts 2))
        (dist (D.model.pts 0) (D.model.pts 2)) (dist (D.model.pts 0) (D.model.pts 1)) e) +
      ∑ e ∈ D.intEdges, f (D.eDir e) • ev D.toDissection (dist (D.model.pts 1) (D.model.pts 2))
        (dist (D.model.pts 0) (D.model.pts 2)) (dist (D.model.pts 0) (D.model.pts 1)) e ∧
    (2 : ℤ) • ∑ e ∈ D.intEdges, f (D.eDir e) • ev D.toDissection (dist (D.model.pts 1) (D.model.pts 2))
        (dist (D.model.pts 0) (D.model.pts 2)) (dist (D.model.pts 0) (D.model.pts 1)) e =
      ∑ d ∈ D.intEdges.image D.eDir ∪ (D.intEdges.image D.eDir).image Dir.neg,
        f d • (Vd D.toDissection (ev D.toDissection (dist (D.model.pts 1) (D.model.pts 2)) (dist (D.model.pts 0) (D.model.pts 2))
          (dist (D.model.pts 0) (D.model.pts 1))) d -
         Vd D.toDissection (ev D.toDissection (dist (D.model.pts 1) (D.model.pts 2)) (dist (D.model.pts 0) (D.model.pts 2))
          (dist (D.model.pts 0) (D.model.pts 1))) (Dir.neg d)) := by
  refine ⟨fun d => lemma25_nu_orth D.toDissection _ _ _ (fun e => ?_) d, ?_, lemma25_interior_regroup D.toDissection f hodd _⟩
  · exact Erdos634.Draft.BeesonFan9.elen_cases D e
  · rw [← lemma25_tiles D.toDissection f _ m w0 h]
    exact lemma25_split D.toDissection f _

theorem lemma25_witness : ∃ D : CongruentDissection 28, 3 * Erdos634.BeesonMap22a.mA D 0 + 2 * Erdos634.BeesonMap22a.mA D 1 = Real.pi ∧
    ∀ (f : Dir → ℤ), f = (fun _ => 0) → ∃ (m : Fin 28 → ℤ) (w0 : Fin 3 → ℤ), (∀ d, f (Dir.neg d) = - f d) ∧
      ∀ i, ∑ k : Fin 3, f (D.eDir (i, k)) •
        ev D.toDissection (dist (D.model.pts 1) (D.model.pts 2)) (dist (D.model.pts 0) (D.model.pts 2))
          (dist (D.model.pts 0) (D.model.pts 1)) (i, k) = m i • w0 := by
  obtain ⟨D, h1, -, -⟩ := Erdos634.Draft.BeesonMap28c.lemma24_witness
  refine ⟨D, h1, fun f hf => ⟨fun _ => 0, 0, ?_, ?_⟩⟩
  · intro d; subst hf; simp
  · intro i; subst hf; simp

end Erdos634.Draft.BeesonRF19

#print axioms Erdos634.Draft.BeesonRF19.lemma25_split
#print axioms Erdos634.Draft.BeesonRF19.lemma25_nu_orth
#print axioms Erdos634.Draft.BeesonRF19.lemma25_interior_regroup
#print axioms Erdos634.Draft.BeesonRF19.lemma25_agg
#print axioms Erdos634.Draft.BeesonRF19.lemma25_witness
