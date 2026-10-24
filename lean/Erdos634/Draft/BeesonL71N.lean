import Erdos634.Draft.BeesonL71M

/-!
# Beeson 1206.1974 v7, Lemma 7.1 on a real `CongruentDissection`

NOTE, UNAUDITED.  Credit: Michael Beeson (1206.1974 v7, Lemma 7.1), Beeson-Rosu, Zhang, Laczkovich, Paliy.
Formalization debt, not progress on the /goal outcomes.

`lemma71_real`: for a link `XY` of `Gamma_c` (`LinkC`, Lean reading of Def. 6.1 in BeesonL71D) of a `CongruentDissection` by the right tile (`kR`, hypotenuse `c`),
with the printed hypothesis `L71Hyp alpha beta` and the EXTRA hypothesis `alpha <> beta`, there is an interior fan at `Y` with two
consecutive tiles `y`, `z` (sharing a ray: `Par (F.p z) (F.q y)`) such that exactly one of the two edges on that ray (squared lengths `nsq (F.q y)`, `nsq (F.p z)`)
is a `c` edge: an `a/c` or `b/c` edge at `Q = Y`.

WITNESS STATUS: none.  No real right-tile dissection of the corpus has a `LinkC`, so the hypotheses are not shown jointly satisfiable on a
real tiling (they are satisfiable separately: BeesonL71A/B/G witnesses); see PROGRESS_L71.md.
-/

open Erdos634.Geometry Erdos634.BeesonMap22a Erdos634.CertCoord Erdos634.Draft.LaczFormal.Graph Erdos634.Draft.BeesonFan
  Erdos634.BeesonL71

namespace Erdos634.Draft.BeesonL71

variable {N : ℕ}

theorem interior_of_link {D : Dissection N} {X Y W : Plane} (hXY : X ≠ Y) (hint : openSegment ℝ X Y ⊆ interior D.target.carrier)
    {t : ℝ} (ht : 0 < t) (hW : W = Y + t • (Y - X)) (hWc : W ∈ D.target.carrier) : Y ∈ interior D.target.carrier := by
  set M : Plane := (1 / 2 : ℝ) • X + (1 / 2 : ℝ) • Y with hM
  have hMi : M ∈ interior D.target.carrier := by
    apply hint
    exact ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, hM.symm⟩
  have hY : Y = ((2 * t) / (2 * t + 1)) • M + (1 / (2 * t + 1)) • W := by
    rw [hM, hW]
    ext i
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    field_simp
    ring
  have hseg : Y ∈ openSegment ℝ M W := ⟨(2 * t) / (2 * t + 1), 1 / (2 * t + 1), by positivity, by positivity,
    by field_simp, hY.symm⟩
  exact D.target.convex.openSegment_interior_closure_subset_interior hMi (subset_closure hWc) hseg

open scoped Classical in
theorem lemma71_real (D : CongruentDissection N) (kR : Fin 3) (hR : mA D kR = Real.pi / 2)
    (hαβ : mA D (kR + 1) ≠ mA D (kR + 2)) (hH : L71Hyp (mA D (kR + 1)) (mA D (kR + 2))) {c : ℝ}
    (hc : c = dist (D.model.pts (kR + 1)) (D.model.pts (kR + 2))) {X Y : Plane} (hL : LinkC D.toDissection c X Y) :
    ∃ F : ExtFan D.toDissection Y Empty, ∃ y z : AtV D.toDissection Y, Par (F.p z) (F.q y) ∧
      ((nsq (F.q y) = c ^ 2 ∧ nsq (F.p z) ≠ c ^ 2) ∨ (nsq (F.q y) ≠ c ^ 2 ∧ nsq (F.p z) = c ^ 2)) := by
  obtain ⟨⟨hXY, -, -, -, hopen⟩, -, σ, -, ⟨iΔ, mΔ, hSΔ, hOΔ, hendΔ⟩, hall, -, -, ⟨iE, mE, hOE, hnotc, hex⟩, -⟩ := hL
  have hc0 : 0 ≤ c := by rw [hc]; exact dist_nonneg
  -- Y is a vertex, and an interior point of the target
  have hvertE : ∃ k, (D.tile iE).pts k = Y := by
    rcases hex with ⟨h, -⟩ | ⟨h, -⟩
    · exact ⟨_, h⟩
    · exact ⟨_, h⟩
  have hvertΔ : ∃ k, (D.tile iΔ).pts k = Y := by
    rcases hendΔ with h | h
    · exact ⟨_, h⟩
    · exact ⟨_, h⟩
  have hintY : Y ∈ interior D.target.carrier := by
    rcases hex with ⟨-, t, ht, hW⟩ | ⟨-, t, ht, hW⟩
    · refine interior_of_link hXY hopen ht (W := (D.tile iE).pts (mE + 2)) hW ?_
      rw [← D.covers]
      exact Set.mem_iUnion.mpr ⟨iE, subset_convexHull ℝ _ ⟨_, rfl⟩⟩
    · refine interior_of_link hXY hopen ht (W := (D.tile iE).pts (mE + 1)) hW ?_
      rw [← D.covers]
      exact Set.mem_iUnion.mpr ⟨iE, subset_convexHull ℝ _ ⟨_, rfl⟩⟩
  have hvert : ∃ i k, (D.tile i).pts k = Y := by
    obtain ⟨k, hk⟩ := hvertΔ; exact ⟨iΔ, k, hk⟩
  obtain ⟨F⟩ := extFan_interior D.toDissection Y hvert hintY
  have memE : Y ∈ (D.tile iE).carrier := by
    obtain ⟨k, hk⟩ := hvertE; rw [← hk]; exact subset_convexHull ℝ _ ⟨k, rfl⟩
  have memΔ : Y ∈ (D.tile iΔ).carrier := by
    obtain ⟨k, hk⟩ := hvertΔ; rw [← hk]; exact subset_convexHull ℝ _ ⟨k, rfl⟩
  set sE : AtV D.toDissection Y := ⟨iE, memE⟩ with hsE
  set sΔ : AtV D.toDissection Y := ⟨iΔ, memΔ⟩ with hsΔ
  have hXY' : X ≠ Y := hXY
  -- c-ness of the two end edges
  have hcΔ : dist ((D.tile iΔ).pts (mΔ + 1)) ((D.tile iΔ).pts (mΔ + 2)) = c := hall iΔ mΔ hSΔ hOΔ
  have hncE : dist ((D.tile iE).pts (mE + 1)) ((D.tile iE).pts (mE + 2)) ≠ c := hnotc
  have hsqne : dist ((D.tile iE).pts (mE + 1)) ((D.tile iE).pts (mE + 2)) ^ 2 ≠ c ^ 2 := by
    have hd0 : 0 ≤ dist ((D.tile iE).pts (mE + 1)) ((D.tile iE).pts (mE + 2)) := dist_nonneg
    generalize dist ((D.tile iE).pts (mE + 1)) ((D.tile iE).pts (mE + 2)) = d at hncE hd0 ⊢
    intro h
    rcases lt_or_gt_of_ne hncE with h' | h' <;> nlinarith
  have hsΔend := supp_end D.toDissection F sΔ hXY' mΔ hSΔ hendΔ hvertΔ σ hOΔ
  have hsEend := ext_end D.toDissection F sE hXY' mE hvertE σ hOE hex
  have hnegXY : (-(toV2 (Y - X)).1, -(toV2 (Y - X)).2) = toV2 (X - Y) := by simp [toV2]
  have hnegYX : (-(toV2 (X - Y)).1, -(toV2 (X - Y)).2) = toV2 (Y - X) := by simp [toV2]
  cases σ
  · -- Side false: s = tile on XY (p-spoke along X - Y), t = extension tile (q-spoke along Y - X)
    obtain ⟨hP, hnP⟩ := hsΔend.2 rfl
    obtain ⟨hQ, hnQ⟩ := hsEend.2 rfl
    have key := lemma71_fan D F kR hR hαβ hH hc sΔ sE (u := toV2 (X - Y)) hP (by rw [hnegYX]; exact hQ) hvertΔ
      (Or.inr ⟨by rw [hnP, hcΔ], by rw [hnQ]; exact hsqne⟩)
    obtain ⟨a, r, j, hj, y, z, hy, hz, hres⟩ := key
    refine ⟨F, y, z, ?_, hres⟩
    have := F.hP (a + j)
    rw [hy, hz] at this
    exact this
  · obtain ⟨hP, hnP⟩ := hsEend.1 rfl
    obtain ⟨hQ, hnQ⟩ := hsΔend.1 rfl
    have key := lemma71_fan D F kR hR hαβ hH hc sE sΔ (u := toV2 (Y - X)) hP (by rw [hnegXY]; exact hQ) hvertE
      (Or.inl ⟨by rw [hnP]; exact hsqne, by rw [hnQ, hcΔ]⟩)
    obtain ⟨a, r, j, hj, y, z, hy, hz, hres⟩ := key
    refine ⟨F, y, z, ?_, hres⟩
    have := F.hP (a + j)
    rw [hy, hz] at this
    exact this

end Erdos634.Draft.BeesonL71

#print axioms Erdos634.Draft.BeesonL71.lemma71_real
