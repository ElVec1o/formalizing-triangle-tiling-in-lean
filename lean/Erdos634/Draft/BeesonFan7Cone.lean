import Erdos634.Draft.BeesonFan7Ray
import Erdos634.Draft.BeesonFanVertex
import Erdos634.Draft.LaczFormalGraphLocal

/-!
# SpokeLabels, part 2: a local cone determines its two bounding rays; every fan sector of a tile is its vertex / side sector

NOTE, UNAUDITED.  Credit: Michael Beeson (arXiv 1206.1974 v7), Beeson-Rosu, Zhang, Laczkovich, Paliy.
Formalization debt, not progress on the /goal outcomes.

* `cone_rays_par`: two proper sectors `SecOK p q`, `SecOK p' q'` with the same closed cone have parallel bounding rays (`Par p p'`, `Par q q'`).
* `localCone_rays_par`: the same for two `LocalCone` presentations of a tile at a point `V`.
* `fan_sector_spec`: for the sector `(p, q)` of a tile `T` at a boundary point `V` of `T` produced by any presentation `LocalCone T V p q` with
  `SecOK p q`, there is a `SectorSpec`-sector `(p0, q0)` with `Par p p0` and `Par q q0`: so `p` and `q` are the rays of the edge vectors of `T` at `V`
  (vertex case) or the edge line (straight case).
-/

namespace Erdos634.Draft.BeesonFan

open Erdos634.Geometry Erdos634.Draft.LaczFormal.Graph

theorem crs_antisymm (a b : V2) : crs a b = - crs b a := by unfold crs; ring

/-- First ray of a cone is determined by the cone. -/
theorem cone_first_par {p q p' q' : V2} (hs : SecOK p q) (hs' : SecOK p' q')
    (h : ∀ z, inCone p q z ↔ inCone p' q' z) : Par p p' := by
  have hp := hs.ne_p
  have hp' := hs'.ne_p
  have hc0 : 0 ≤ crs p q := crs_nonneg_of_secOK hs
  have hc0' : 0 ≤ crs p' q' := crs_nonneg_of_secOK hs'
  have hpin : inCone p q p := ⟨by unfold crs; linarith, hc0⟩
  have hpin' : inCone p' q' p' := ⟨by unfold crs; linarith, hc0'⟩
  have A := (h p).mp hpin
  have B : inCone p q p' := (h p').mpr hpin'
  have hpp : crs p p' = 0 := by
    have h1 := A.1
    have h2 := B.1
    rw [crs_antisymm p' p] at h1; linarith
  have hsq := crs_dt_sq p p'
  have hn : 0 < nsq p * nsq p' := mul_pos (nsq_pos hp) (nsq_pos hp')
  have hdt : dt p p' ≠ 0 := by
    intro h0; rw [hpp, h0] at hsq; nlinarith
  rcases lt_or_gt_of_ne hdt with hneg | hpos
  · exfalso
    have hcq : 0 < crs p q := by
      rcases hs with h1 | ⟨h1, h2⟩
      · exact h1
      · exfalso
        have hz : inCone p q (-p.2, p.1) := by
          refine ⟨?_, ?_⟩
          · unfold crs; dsimp only; nlinarith [nsq_pos hp, show nsq p = p.1^2 + p.2^2 from rfl]
          · unfold crs; dsimp only; unfold dt at h2; nlinarith
        have hz' := ((h _).mp hz).1
        unfold crs at hz'; unfold dt at hneg; dsimp only at hz'; nlinarith
    have key := id_crs p' p q
    have hpp' : crs p' p = 0 := by rw [crs_antisymm]; linarith
    rw [hpp'] at key
    have hdt' : dt p' p = dt p p' := by unfold dt; ring
    rw [hdt'] at key
    have hB2 : 0 ≤ nsq p * crs p' q := mul_nonneg (nsq_nonneg p) B.2
    nlinarith [mul_pos hcq (neg_pos.mpr hneg)]
  · exact ⟨hpp, hpos⟩

/-- Mirror in the `x`-axis. -/
def mir (a : V2) : V2 := (a.1, -a.2)

theorem secOK_mir {p q : V2} (h : SecOK p q) : SecOK (mir q) (mir p) := by
  unfold SecOK crs dt mir at *; dsimp only at *
  rcases h with h | ⟨h1, h2⟩
  · left; nlinarith
  · right; constructor <;> nlinarith

theorem inCone_mir {p q w : V2} : inCone (mir q) (mir p) (mir w) ↔ inCone p q w := by
  unfold inCone crs mir; dsimp only
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> nlinarith

theorem par_mir {u v : V2} (h : Par (mir u) (mir v)) : Par u v := by
  unfold Par crs dt mir at *; dsimp only at *
  exact ⟨by nlinarith [h.1], by nlinarith [h.2]⟩

theorem mir_mir (a : V2) : mir (mir a) = a := by unfold mir; ext <;> simp

/-- **Cone rigidity.**  Two proper sectors with the same closed cone have parallel bounding rays. -/
theorem cone_rays_par {p q p' q' : V2} (hs : SecOK p q) (hs' : SecOK p' q')
    (h : ∀ z, inCone p q z ↔ inCone p' q' z) : Par p p' ∧ Par q q' := by
  refine ⟨cone_first_par hs hs' h, par_mir ?_⟩
  refine cone_first_par (secOK_mir hs) (secOK_mir hs') fun z => ?_
  rw [← mir_mir z, inCone_mir, inCone_mir]
  exact h _

theorem localCone_cone_iff {T : Tri} {V : Plane} {p q p' q' : V2} (h1 : LocalCone T V p q) (h2 : LocalCone T V p' q')
    (z : V2) : inCone p q z ↔ inCone p' q' z := by
  obtain ⟨r1, hr1, e1⟩ := h1
  obtain ⟨r2, hr2, e2⟩ := h2
  obtain ⟨ε, hε, hd⟩ := exists_ptOf_small V z (lt_min hr1 hr2)
  have d1 : dist (ptOf V z ε) V < r1 := lt_of_lt_of_le hd (min_le_left _ _)
  have d2 : dist (ptOf V z ε) V < r2 := lt_of_lt_of_le hd (min_le_right _ _)
  rw [← inCone_smul_iff hε, ← inCone_smul_iff (p := p') (q := q') hε, ← toV2_ptOf V z ε, ← e1 _ d1, ← e2 _ d2]

theorem localCone_rays_par {T : Tri} {V : Plane} {p q p' q' : V2} (hs : SecOK p q) (hs' : SecOK p' q')
    (h1 : LocalCone T V p q) (h2 : LocalCone T V p' q') : Par p p' ∧ Par q q' :=
  cone_rays_par hs hs' (localCone_cone_iff h1 h2)

/-- **Every fan sector of a tile at a point of its boundary is the tile's own sector** (up to positive scalars of the rays): the rays
`p`, `q` are the rays of the two edges of `T` at the vertex `V = T.pts k` (in either order), or, if `V` is not a vertex, the two rays of the edge
line through `V`. -/
theorem fan_sector_spec (T : Tri) {V : Plane} (hV : V ∈ T.carrier) (hint : V ∉ interior T.carrier) {p q : V2}
    (hs : SecOK p q) (hl : LocalCone T V p q) :
    ∃ p0 q0 : V2, SectorSpec T V p0 q0 ∧ Par p p0 ∧ Par q q0 := by
  obtain ⟨p0, q0, hs0, hl0, -, hspec⟩ := local_sector T hV hint
  obtain ⟨a, b⟩ := localCone_rays_par hs hs0 hl hl0
  exact ⟨p0, q0, hspec, a, b⟩

end Erdos634.Draft.BeesonFan

#print axioms Erdos634.Draft.BeesonFan.cone_rays_par
#print axioms Erdos634.Draft.BeesonFan.fan_sector_spec
