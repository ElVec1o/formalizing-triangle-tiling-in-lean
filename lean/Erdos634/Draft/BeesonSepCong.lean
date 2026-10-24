import Erdos634.Draft.BeesonSepReal
import Erdos634.Congruence

/-!
# `Cong`, `Sep`, `Model` of Beeson 1206.2229 Lemmas 29/30 discharged for every `CongruentDissection` with a scalene tile

NOTE, UNAUDITED.  Credit: Michael Beeson (arXiv 1206.2229 v4, Sect. 9, Lemmas 29, 30), Beeson-Rosu, Zhang, Laczkovich, Paliy.
Formalization debt, not progress on the /goal outcomes.

`BeesonCol6Step.lemma29_parallel` took `Cong M v`, `Sep v` and `M.distinct` as hypotheses.  For a `CongruentDissection D`:
* `Sep` : DERIVED (`BeesonSepReal.sep_of_dissection`, from `interiors_disjoint`), invariant under relabelling the vertices.
* `Cong` : DERIVED; the congruences `tiles_congruent` carry a vertex relabelling `σ_i`, so the tile family is relabelled
  `v i k = (tile i).pts ((σ i).symm k)` (this does not change `Sep`, `Conn` is label-free up to the same relabelling).
* `Model.distinct` : NOT derivable in general (isosceles models exist: the 4-tile ladder, the median cut); it IS the printed
  non-isosceles hypothesis, kept as `ScaleneTri D.model` and witnessed on the 28-tiling (`BeesonSepCongWit`).
-/

namespace Erdos634.BeesonSepCong
open Erdos634.Geometry Erdos634.BeesonCol6

/-- plane point as a pair of reals -/
def pc (x : Plane) : ℝ × ℝ := (x 0, x 1)

theorem sq_pc (x y : Plane) : BeesonCol6.sq (pc x - pc y) = dist x y ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg (fun i _ => sq_nonneg _))]
  simp [BeesonCol6.sq, pc, Fin.sum_univ_two, pow_two, Real.dist_eq, sq_abs]

/-- pairwise distinct side lengths (the printed "non-isosceles" hypothesis). -/
def ScaleneTri (T : Tri) : Prop :=
  ∀ p q p' q' : Fin 3, p ≠ q → p' ≠ q' → dist (T.pts p) (T.pts q) ^ 2 = dist (T.pts p') (T.pts q') ^ 2 →
    (p = p' ∧ q = q') ∨ (p = q' ∧ q = p')

/-- the model of a congruent dissection as a `BeesonCol6.Model` (needs scaleness). -/
noncomputable def modelOf (T : Tri) (h : ScaleneTri T) : Model where
  P := fun k => pc (T.pts k)
  nondeg := by
    have := T.det_ne_zero
    simpa [cr, pc, Tri.det] using this
  distinct := by
    intro p q p' q' hpq hpq' hl
    rw [sq_pc, sq_pc] at hl
    exact h p q p' q' hpq hpq' hl

/-- the isometry and relabelling witnessing `tiles_congruent i` -/
noncomputable def fI {N : ℕ} (D : CongruentDissection N) (i : Fin N) : Plane ≃ᵢ Plane :=
  Classical.choose (D.tiles_congruent i)
noncomputable def σI {N : ℕ} (D : CongruentDissection N) (i : Fin N) : Equiv.Perm (Fin 3) :=
  Classical.choose (Classical.choose_spec (D.tiles_congruent i))
theorem spec {N : ℕ} (D : CongruentDissection N) (i : Fin N) (k : Fin 3) :
    fI D i ((D.tile i).pts k) = D.model.pts (σI D i k) :=
  Classical.choose_spec (Classical.choose_spec (D.tiles_congruent i)) k

/-- relabelled tile family: vertices of tile `i` in the model's labelling. -/
noncomputable def vrel {N : ℕ} (D : CongruentDissection N) : Fin N → Fin 3 → ℝ × ℝ :=
  fun i k => pc ((D.tile i).pts ((σI D i).symm k))

theorem cong_of_congruent {N : ℕ} (D : CongruentDissection N) (h : ScaleneTri D.model) :
    Cong (modelOf D.model h) (vrel D) := by
  intro i p q
  have hp := spec D i ((σI D i).symm p)
  have hq := spec D i ((σI D i).symm q)
  rw [Equiv.apply_symm_apply] at hp hq
  show BeesonCol6.sq (pc _ - pc _) = BeesonCol6.sq (pc _ - pc _)
  rw [sq_pc, sq_pc, ← hp, ← hq, (fI D i).dist_eq]

theorem sep_of_congruent {N : ℕ} (D : CongruentDissection N) : Sep (vrel D) := by
  intro i j p q p' q' r r' hij hpq hpr hqr hpq' hpr' hqr' h1 h2
  exact BeesonSep.sep_of_dissection D.toDissection i j ((σI D i).symm p) ((σI D i).symm q) ((σI D j).symm p')
    ((σI D j).symm q') ((σI D i).symm r) ((σI D j).symm r') hij
    ((σI D i).symm.injective.ne hpq) ((σI D i).symm.injective.ne hpr) ((σI D i).symm.injective.ne hqr)
    ((σI D j).symm.injective.ne hpq') ((σI D j).symm.injective.ne hpr') ((σI D j).symm.injective.ne hqr') h1 h2

/-- **Lemma 29 (first sentence) for a real congruent dissection with a scalene tile**: `Cong`, `Sep` discharged. -/
theorem lemma29_real {N : ℕ} (D : CongruentDissection N) (h : ScaleneTri D.model) {C : Set (Fin N)} {S T : Fin N}
    (hr : ReachIn (vrel D) C S T) (a b a' b' : Fin 3) (hab : a ≠ b) (hab' : a' ≠ b')
    (hlen : BeesonCol6.sq (vrel D S b - vrel D S a) = BeesonCol6.sq (vrel D T b' - vrel D T a')) :
    cr (vrel D S b - vrel D S a) (vrel D T b' - vrel D T a') = 0 :=
  lemma29_parallel (cong_of_congruent D h) (sep_of_congruent D) hr a b a' b' hab hab' hlen

#print axioms Erdos634.BeesonSepCong.lemma29_real

end Erdos634.BeesonSepCong
