import Erdos634.Draft.BeesonL71D

/-!
# Beeson 1206.1974 v7, Lemma 7.2: the fan at `Q` has no sector straddling the end ray of another sector

NOTE, UNAUDITED.  Credit: Michael Beeson (1206.1974 v7, Lemma 7.2: "no other internal segment can pass through `Q`" / a tile sector does not cross a line of
tile edges through `Q`), Laczkovich (DCG 48 (2012), Sect. 4), Beeson-Rosu, Zhang, Paliy.  Formalization debt, not progress on the /goal outcomes.

`no_straddle`: for the sectors `(p s, q s)` of a family with pairwise disjoint open cones, the end ray `q y` of a sector `y` never lies in the OPEN cone of
a different sector `x` (otherwise points slightly clockwise of `q y` lie in both open cones).  `fan_no_straddle` is the statement for the fan `F : ExtFan D V kappa`
of any vertex `V` of a `Dissection`.  Since the start ray of the next sector is `Par` to the end ray of the previous one (`F.hP`), every spoke of the fan
is a boundary ray, never an interior ray, of every tile sector.
-/

open Erdos634.Geometry Erdos634.Draft.LaczFormal.Graph

namespace Erdos634.Draft.BeesonL72

variable {N : ℕ}

theorem no_straddle {ι : Type*} {p q : ι → V2} (hok : ∀ s, SecOK (p s) (q s)) (hdis : ∀ s t, s ≠ t → ∀ z, ¬ (inInt (p s) (q s) z ∧ inInt (p t) (q t) z))
    (x y : ι) (hxy : x ≠ y) : ¬ inInt (p x) (q x) (q y) := by
  rintro ⟨h1, h2⟩
  obtain ⟨d1, hd1, H1⟩ := minus_ray_int_of_int h1 h2
  obtain ⟨d2, hd2, H2⟩ := minus_ray_int (hok y)
  have hε : 0 < min d1 d2 / 2 := by positivity
  have hε1 : min d1 d2 / 2 < d1 := by have := min_le_left d1 d2; linarith
  have hε2 : min d1 d2 / 2 < d2 := by have := min_le_right d1 d2; linarith
  exact hdis x y hxy _ ⟨H1 _ hε hε1, H2 _ hε hε2⟩

theorem fan_no_straddle (D : Dissection N) {V : Plane} {κ : Type} [Fintype κ] (F : ExtFan D V κ) (x y : AtV D V) (hxy : x ≠ y) :
    ¬ inInt (F.p x) (F.q x) (F.q y) :=
  no_straddle F.hok (tiles_disjoint D V F.p F.q F.hloc) x y hxy

theorem witness_no_straddle : SecOK ((1 : ℝ), (0 : ℝ)) (0, 1) ∧ SecOK ((0 : ℝ), (1 : ℝ)) (-1, 0) ∧
    ¬ inInt ((1 : ℝ), (0 : ℝ)) (0, 1) (-1, 0) := by
  refine ⟨Or.inl (by unfold crs; norm_num), Or.inl (by unfold crs; norm_num), ?_⟩
  rintro ⟨h1, h2⟩
  unfold crs at h1
  norm_num at h1

end Erdos634.Draft.BeesonL72

#print axioms Erdos634.Draft.BeesonL72.no_straddle
#print axioms Erdos634.Draft.BeesonL72.fan_no_straddle
#print axioms Erdos634.Draft.BeesonL72.witness_no_straddle
