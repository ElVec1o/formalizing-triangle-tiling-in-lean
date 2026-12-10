import Mathlib
import Erdos634.Draft.Wk24L63Print
import Erdos634.Draft.LaczFormalRG12GKite

/-!
# Wk26L62Kite: Laczkovich, DCG 48 (2012), Lemma 6.2, the clause "unless alpha = beta, when each kite is a parallelogram" (2026-11-22)

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  No label is raised by this file.
Credit: Miklos Laczkovich (DCG 48 (2012), Lemma 6.2 and Lemma 4.8), Beeson, Beeson-Zhang.

Printed Lemma 6.2: "Suppose that a and b are commensurable, c is not a rational multiple of a, and P = N.  Then among the pairs described above only parallelograms can occur.  More
precisely, there are no kites, unless alpha = beta when each kite is a parallelogram."  The "pairs described above" are the pairs of tiles with their side c in the interior of the polygon
(Lemma 4.8): each pair is a parallelogram of sides a, b and angles gamma, alpha + beta, or a kite of sides a, b and angles 2 beta, gamma, 2 alpha, gamma.  In the Lean development a kite pair
is `RG.GKite D idx X Y` (two distinct tiles on opposite sides of the segment `XY`, each with `XY` as a side, alpha at `X` and beta at `Y` in both).

THIS FILE: the clause "alpha = beta: each kite is a parallelogram", as a statement about `GKite`:
* `kite_parallelogram` (core; hypotheses only the distance labelling `hidx` of `CaseC`, `alpha = beta` for the model, and `GKite`): the two tiles of the kite have vertex sets `{X, Y, A}` and `{X, Y, B}`,
  with `X + Y = A + B` (the diagonals `XY` and `AB` bisect each other: `X A Y B` is a parallelogram) and `X, Y, A` not collinear.
* `lemma62_alpha_eq_beta_print`: the same in the printed context (regular polygon tiling, Case II hypotheses, `Comm a b`, `not Comm a c`, `P = N` in the form of `lemma63_print`, `alpha = beta`).
  The context hypotheses are NOT used by the proof (the clause is local geometry: a = b by the isosceles triangle, both apexes are equidistant from X and Y).
* `Wk26L62KiteWit.kite_witness`: a real two-tile dissection (a square cut along a diagonal, `alpha = beta = pi/4`) carrying a `GKite` edge, so the hypotheses of the core are satisfiable.

NOT covered here (named): (1) the first clause (alpha != beta: no kites at all).  The Lean `IIcNoKites` (`iicNoKites_proved`) states `kiteB = empty` (no kite vertex without a straight line of tile sides)
under `AngGen` (generic angles), which is NOT "there is no GKite pair": the printed clause ranges over all kite pairs and all alpha != beta, so the Lean theorem is weaker in both respects.  (2) A witness of the
printed-context wrapper with an actual kite: the hypotheses of the wrapper are satisfied by the regular octagon of `IsoWit` (class IIc, alpha = beta) but it has no kite pair; a Case IIc alpha = beta polygon tiling
with a kite pair has not been built (no claim that one exists).  The geometric core is witnessed by the square, which is not in Case IIc.
-/

open scoped Classical
open Erdos634.Geometry Erdos634.RegionDissection Erdos634.TilePlacement Erdos634.Draft.LaczFormal.Graph Erdos634.Draft.LaczFormal.RG
  Erdos634.Draft.LaczFormal.Thm21

namespace Erdos634.Draft.Wk26L62Kite

/-- pure algebra of the reflection: two points on the perpendicular bisector of `XY`, equidistant from `X`, on opposite sides of `XY`, sum to `X + Y`. -/
theorem alg2 (u0 u1 p0 p1 q0 q1 : ℝ) (hs : 0 < u0 ^ 2 + u1 ^ 2)
    (hp : p0 * u0 + p1 * u1 = 0) (hq : q0 * u0 + q1 * u1 = 0) (hn : p0 ^ 2 + p1 ^ 2 = q0 ^ 2 + q1 ^ 2)
    (cp : 0 < u0 * p1 - u1 * p0) (cq : u0 * q1 - u1 * q0 < 0) : p0 + q0 = 0 ∧ p1 + q1 = 0 := by
  have nrm : ∀ p0 p1 : ℝ, p0 * u0 + p1 * u1 = 0 →
      (u0 ^ 2 + u1 ^ 2) * (p0 ^ 2 + p1 ^ 2) = (u0 * p1 - u1 * p0) ^ 2 := by
    intro p0 p1 hp
    have h0 : (u0 ^ 2 + u1 ^ 2) * p0 = -u1 * (u0 * p1 - u1 * p0) := by linear_combination u0 * hp
    have h1 : (u0 ^ 2 + u1 ^ 2) * p1 = u0 * (u0 * p1 - u1 * p0) := by linear_combination u1 * hp
    have h2 : (u0 ^ 2 + u1 ^ 2) * ((u0 ^ 2 + u1 ^ 2) * (p0 ^ 2 + p1 ^ 2))
        = (u0 ^ 2 + u1 ^ 2) * (u0 * p1 - u1 * p0) ^ 2 := by
      linear_combination ((u0 ^ 2 + u1 ^ 2) * p0 - u1 * (u0 * p1 - u1 * p0)) * h0
        + ((u0 ^ 2 + u1 ^ 2) * p1 + u0 * (u0 * p1 - u1 * p0)) * h1
    exact mul_left_cancel₀ hs.ne' h2
  have e1 := nrm p0 p1 hp
  have e2 := nrm q0 q1 hq
  have hc : (u0 * p1 - u1 * p0) ^ 2 = (u0 * q1 - u1 * q0) ^ 2 := by rw [← e1, ← e2, hn]
  have hc2 : u0 * p1 - u1 * p0 + (u0 * q1 - u1 * q0) = 0 := by
    have : (u0 * p1 - u1 * p0 - (u0 * q1 - u1 * q0)) * (u0 * p1 - u1 * p0 + (u0 * q1 - u1 * q0)) = 0 := by
      linear_combination hc
    rcases mul_eq_zero.mp this with h | h
    · exfalso; linarith
    · exact h
  have h0 : (u0 ^ 2 + u1 ^ 2) * p0 = -u1 * (u0 * p1 - u1 * p0) := by linear_combination u0 * hp
  have h1 : (u0 ^ 2 + u1 ^ 2) * p1 = u0 * (u0 * p1 - u1 * p0) := by linear_combination u1 * hp
  have k0 : (u0 ^ 2 + u1 ^ 2) * q0 = -u1 * (u0 * q1 - u1 * q0) := by linear_combination u0 * hq
  have k1 : (u0 ^ 2 + u1 ^ 2) * q1 = u0 * (u0 * q1 - u1 * q0) := by linear_combination u1 * hq
  constructor
  · apply mul_left_cancel₀ hs.ne'
    linear_combination h0 + k0 - u1 * hc2
  · apply mul_left_cancel₀ hs.ne'
    linear_combination h1 + k1 + u0 * hc2

/-- coordinate form: `A` and `B` at the same distance from `X` and from `Y`, on opposite sides of `XY`. -/
theorem alg3 (x0 x1 y0 y1 a0 a1 b0 b1 r : ℝ) (hs : 0 < (y0 - x0) ^ 2 + (y1 - x1) ^ 2)
    (hXA : (a0 - x0) ^ 2 + (a1 - x1) ^ 2 = r) (hYA : (a0 - y0) ^ 2 + (a1 - y1) ^ 2 = r)
    (hXB : (b0 - x0) ^ 2 + (b1 - x1) ^ 2 = r) (hYB : (b0 - y0) ^ 2 + (b1 - y1) ^ 2 = r)
    (cA : 0 < (y0 - x0) * (a1 - x1) - (y1 - x1) * (a0 - x0))
    (cB : (y0 - x0) * (b1 - x1) - (y1 - x1) * (b0 - x0) < 0) :
    a0 + b0 = x0 + y0 ∧ a1 + b1 = x1 + y1 := by
  have hp : (a0 - (x0 + y0) / 2) * (y0 - x0) + (a1 - (x1 + y1) / 2) * (y1 - x1) = 0 := by
    linear_combination (1 / 2) * hXA - (1 / 2) * hYA
  have hq : (b0 - (x0 + y0) / 2) * (y0 - x0) + (b1 - (x1 + y1) / 2) * (y1 - x1) = 0 := by
    linear_combination (1 / 2) * hXB - (1 / 2) * hYB
  have hn : (a0 - (x0 + y0) / 2) ^ 2 + (a1 - (x1 + y1) / 2) ^ 2
      = (b0 - (x0 + y0) / 2) ^ 2 + (b1 - (x1 + y1) / 2) ^ 2 := by
    linear_combination hXA - hXB - hp + hq
  have cp : 0 < (y0 - x0) * (a1 - (x1 + y1) / 2) - (y1 - x1) * (a0 - (x0 + y0) / 2) := by
    have : (y0 - x0) * (a1 - (x1 + y1) / 2) - (y1 - x1) * (a0 - (x0 + y0) / 2)
        = (y0 - x0) * (a1 - x1) - (y1 - x1) * (a0 - x0) := by ring
    rw [this]; exact cA
  have cq : (y0 - x0) * (b1 - (x1 + y1) / 2) - (y1 - x1) * (b0 - (x0 + y0) / 2) < 0 := by
    have : (y0 - x0) * (b1 - (x1 + y1) / 2) - (y1 - x1) * (b0 - (x0 + y0) / 2)
        = (y0 - x0) * (b1 - x1) - (y1 - x1) * (b0 - x0) := by ring
    rw [this]; exact cB
  obtain ⟨e0, e1⟩ := alg2 (y0 - x0) (y1 - x1) _ _ _ _ hs hp hq hn cp cq
  constructor <;> linarith

theorem sq_dist (x y : Plane) : dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
  simp [Real.dist_eq, sq_abs]

theorem par_sign {u d w : V2} (hp : Par u d) (h : 0 < crs d w) : 0 < crs u w := by
  obtain ⟨h1, h2⟩ := hp
  have hd0 : d ≠ 0 := by
    rintro rfl
    simp [dt] at h2
  have hd : 0 < nsq d := nsq_pos hd0
  have key : nsq d * crs u w = dt u d * crs d w + crs u d * dt d w := by unfold nsq crs dt; ring
  rw [h1, zero_mul, add_zero] at key
  have : 0 < nsq d * crs u w := by rw [key]; exact mul_pos h2 h
  exact (mul_pos_iff_of_pos_left hd).mp this

theorem lab2 (p : Equiv.Perm (Fin 3)) {a b c : Fin 3} (hac : a ≠ c) (hbc : b ≠ c) (ha : p a = 0) (hb : p b = 1) :
    p c = 2 := by
  have h0 : p c ≠ 0 := fun h => hac (p.injective (ha.trans h.symm))
  have h1 : p c ≠ 1 := fun h => hbc (p.injective (hb.trans h.symm))
  revert h0 h1
  generalize p c = z
  revert z
  decide

theorem fin3_cases3 : ∀ kk f g k : Fin 3, f ≠ kk → g ≠ kk → g ≠ f → (k = kk ∨ k = f ∨ k = g) := by decide

theorem range_eq3 (T : Tri) {kk f g : Fin 3} (h1 : f ≠ kk) (h2 : g ≠ kk) (h3 : g ≠ f) :
    Set.range T.pts = {T.pts kk, T.pts f, T.pts g} := by
  ext x
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨k, rfl⟩
    rcases fin3_cases3 kk f g k h1 h2 h3 with rfl | rfl | rfl <;> simp
  · rintro (rfl | rfl | rfl) <;> exact ⟨_, rfl⟩

theorem iso_model (M : Tri) (h : M.angleAt 0 = M.angleAt 1) : dist (M.pts 2) (M.pts 0) = dist (M.pts 2) (M.pts 1) := by
  have hne : ¬ Collinear ℝ ({M.pts 0, M.pts 2, M.pts 1} : Set Plane) := by
    have h1 := affineIndependent_iff_not_collinear.mp M.indep
    have e : Set.range M.pts = {M.pts 0, M.pts 2, M.pts 1} := by
      rw [range_eq3 M (kk := 0) (f := 2) (g := 1) (by decide) (by decide) (by decide)]
    rwa [e] at h1
  have hpi : EuclideanGeometry.angle (V := Plane) (M.pts 0) (M.pts 2) (M.pts 1) ≠ Real.pi :=
    EuclideanGeometry.angle_ne_pi_of_not_collinear hne
  have h' : EuclideanGeometry.angle (V := Plane) (M.pts 2) (M.pts 0) (M.pts 1)
      = EuclideanGeometry.angle (V := Plane) (M.pts 2) (M.pts 1) (M.pts 0) := by
    have a0 : M.angleAt 0 = EuclideanGeometry.angle (V := Plane) (M.pts 1) (M.pts 0) (M.pts 2) := rfl
    have a1 : M.angleAt 1 = EuclideanGeometry.angle (V := Plane) (M.pts 2) (M.pts 1) (M.pts 0) := rfl
    rw [a0, a1] at h
    rw [← h, EuclideanGeometry.angle_comm]
  exact EuclideanGeometry.dist_eq_of_angle_eq_angle_of_angle_ne_pi h' hpi

set_option maxHeartbeats 1600000 in
/-- **Core of the printed clause "alpha = beta: each kite is a parallelogram".**  If the model has `alpha = beta` and `XY` is a kite pair (`GKite`), the two tiles have vertex sets
`{X, Y, A}` and `{X, Y, B}`, the diagonals `XY` and `AB` bisect each other (`X + Y = A + B`), and `X, Y, A` are not collinear: `X A Y B` is a parallelogram (a rhombus). -/
theorem kite_parallelogram {N : ℕ} (D : CongruentRegionDissection N) (idx : Fin N → Equiv.Perm (Fin 3))
    (hidx : ∀ i k k', dist ((D.tile i).pts k) ((D.tile i).pts k')
      = dist (D.model.pts (idx i k)) (D.model.pts (idx i k')))
    (hab : D.model.angleAt 0 = D.model.angleAt 1) {X Y : Plane} (h : GKite D idx X Y) :
    ∃ (i j : Fin N) (A B : Plane), i ≠ j ∧ Set.range (D.tile i).pts = {X, Y, A} ∧
      Set.range (D.tile j).pts = {X, Y, B} ∧ X + Y = A + B ∧ ¬ Collinear ℝ ({X, Y, A} : Set Plane) := by
  obtain ⟨i, j, d, kk, f, kk', f', hij, hs1, hs2, hX, hY, l0, l1, hY', hX', l1', l0'⟩ := h
  obtain ⟨kk0, f0, g, hk0, hf0, hfk, hgk, hgf, hpar, hcr⟩ := hs1
  obtain ⟨kk1, f1, g', hk1, hf1, hfk', hgk', hgf', hpar', hcr'⟩ := hs2
  have ekk : kk0 = kk := (D.tile i).indep.injective (hk0.trans hX.symm)
  have eff : f0 = f := (D.tile i).indep.injective (hf0.trans hY.symm)
  have ekk' : kk1 = kk' := (D.tile j).indep.injective (hk1.trans hY'.symm)
  have eff' : f1 = f' := (D.tile j).indep.injective (hf1.trans hX'.symm)
  rw [ekk, eff] at hfk
  rw [ekk] at hgk
  rw [eff] at hgf
  rw [ekk', eff'] at hfk'
  rw [ekk'] at hgk'
  rw [eff'] at hgf'
  have hA2 : idx i g = 2 := lab2 (idx i) (a := kk) (b := f) hgk.symm hgf.symm l0 l1
  have hB2 : idx j g' = 2 := lab2 (idx j) (a := f') (b := kk') hgf'.symm hgk'.symm l0' l1'
  set A := (D.tile i).pts g with hA
  set B := (D.tile j).pts g' with hB
  have dXA : dist X A = dist (D.model.pts 0) (D.model.pts 2) := by
    have := hidx i kk g; rw [hX, l0, hA2] at this; exact this
  have dYA : dist Y A = dist (D.model.pts 1) (D.model.pts 2) := by
    have := hidx i f g; rw [hY, l1, hA2] at this; exact this
  have dYB : dist Y B = dist (D.model.pts 1) (D.model.pts 2) := by
    have := hidx j kk' g'; rw [hY', l1', hB2] at this; exact this
  have dXB : dist X B = dist (D.model.pts 0) (D.model.pts 2) := by
    have := hidx j f' g'; rw [hX', l0', hB2] at this; exact this
  have iso := iso_model D.model hab
  rw [dist_comm, dist_comm (D.model.pts 2) (D.model.pts 1)] at iso
  have hXA := sq_dist X A
  have hYA := sq_dist Y A
  have hXB := sq_dist X B
  have hYB := sq_dist Y B
  rw [dXA] at hXA
  rw [dYA, ← iso] at hYA
  rw [dXB] at hXB
  rw [dYB, ← iso] at hYB
  -- the sides
  have hXY : X ≠ Y := by
    intro e
    have : kk = f := (D.tile i).indep.injective (hX.trans (e.trans hY.symm))
    exact hfk this.symm
  have hs : 0 < (Y 0 - X 0) ^ 2 + (Y 1 - X 1) ^ 2 := by
    have h1 : 0 < dist Y X := dist_pos.mpr hXY.symm
    have h2 := sq_dist Y X
    have h3 : 0 < dist Y X ^ 2 := by positivity
    linarith
  have cA : 0 < (Y 0 - X 0) * (A 1 - X 1) - (Y 1 - X 1) * (A 0 - X 0) := by
    have := par_sign hpar hcr
    simpa [crs, toV2] using this
  have cB : (Y 0 - X 0) * (B 1 - X 1) - (Y 1 - X 1) * (B 0 - X 0) < 0 := by
    have := par_sign hpar' hcr'
    simp only [crs, toV2, neg2, PiLp.sub_apply] at this
    nlinarith
  obtain ⟨s0, s1⟩ := alg3 (X 0) (X 1) (Y 0) (Y 1) (A 0) (A 1) (B 0) (B 1) (dist (D.model.pts 0) (D.model.pts 2) ^ 2) hs
    (by linear_combination -hXA) (by linear_combination -hYA) (by linear_combination -hXB)
    (by linear_combination -hYB) cA cB
  have hsum : X + Y = A + B := by
    have e0 : (X + Y) 0 = (A + B) 0 := by simp only [PiLp.add_apply]; linarith
    have e1 : (X + Y) 1 = (A + B) 1 := by simp only [PiLp.add_apply]; linarith
    ext k
    fin_cases k
    · exact e0
    · exact e1
  have r1 : Set.range (D.tile i).pts = {X, Y, A} := by
    rw [range_eq3 (D.tile i) hfk hgk hgf, hX, hY]
  have r2 : Set.range (D.tile j).pts = {X, Y, B} := by
    rw [range_eq3 (D.tile j) hfk' hgk' hgf', hX', hY', Set.insert_comm]
  refine ⟨i, j, A, B, hij, r1, r2, hsum, ?_⟩
  have h1 := affineIndependent_iff_not_collinear.mp (D.tile i).indep
  rwa [r1] at h1

/-- **Printed Laczkovich Lemma 6.2, the clause `alpha = beta`**, in the printed context (Case II, subcase IIc, regular tiling of the polygon `P`, `P = N`): when `alpha = beta`, every kite pair is a parallelogram.
(`CaseC` supplies the distance labelling `idx`; the context hypotheses are not used by the proof.) -/
theorem lemma62_alpha_eq_beta_print {N M : ℕ} [NeZero M] (T : PolyTiling N M) (hreg : RegularPQ T.C)
    (h1 : angleAt T.C.model 2 < Real.pi / 2) (h3 : angleAt T.C.model 2 ≠ Real.pi / 3)
    (hab : Comm (slen T.C 0) (slen T.C 1)) (hac : ¬ Comm (slen T.C 0) (slen T.C 2))
    (hP : ∀ j : Fin M, T.P.angle j = angleAt T.C.model 0 + angleAt T.C.model 1)
    (hαβ : angleAt T.C.model 0 = angleAt T.C.model 1)
    (idx : Fin N → Equiv.Perm (Fin 3)) (hC : CaseC T.C idx) {X Y : Plane} (hk : GKite T.C idx X Y) :
    ∃ (i j : Fin N) (A B : Plane), i ≠ j ∧ Set.range (T.C.tile i).pts = {X, Y, A} ∧
      Set.range (T.C.tile j).pts = {X, Y, B} ∧ X + Y = A + B ∧ ¬ Collinear ℝ ({X, Y, A} : Set Plane) :=
  kite_parallelogram T.C idx hC.hidx hαβ hk

end Erdos634.Draft.Wk26L62Kite

#print axioms Erdos634.Draft.Wk26L62Kite.kite_parallelogram
#print axioms Erdos634.Draft.Wk26L62Kite.lemma62_alpha_eq_beta_print
