import Mathlib
import Erdos634.Draft.BRPFW4Atoms
import Erdos634.Draft.ThmDHalfNear
import Erdos634.Draft.BeesonRowSect10

/-!
# BRPF W4, session S3 (C4 part 4): the fan layer for the paper's tile `(alpha, beta, gamma = 2 alpha + beta)`

NOTE, UNAUDITED.  Credit: Michael Beeson and Rosu (Lemmas 32, 33: the fans at the vertices of a row), Laczkovich, Bonfioli, Zhang, Paliy, Herdt.  Formalization debt.

Re-derivation for the paper's tile of the fan layer of `APrimeLeg`/`ThmDHalfFan`/`ThmDHalfNear` (written for `gamma = 2 alpha`, angles `alpha, pi - 3 alpha, 2 alpha`).
A straight angle `pi = 3 alpha + 2 beta` is filled by counts `(x, y, z)` of `(alpha, beta, gamma)` with `x + 2 z = 3` and `y + z = 2` (`atoms_sector`/Lemma 23):
only `(3, 2, 0)` and `(1, 1, 1)`.  So `FanB c := c.1 + 2 c.2.2 = 3 /\ c.2.1 + c.2.2 = 2`; two `gamma` in a half-plane fan are impossible (`no_two_gammaB`); two `beta` are NOT (unlike the old tile).
The half-plane geometry (`halfplane_equation`, `not_straddle`, `hcov_of_segments`) is tile-independent and imported.
-/

open scoped Classical
open Metric MeasureTheory Erdos634.Geometry Erdos634.Draft.APrimeSeat1 Erdos634.Draft.ThmDHalf

namespace Erdos634.Draft.BRPFW4

/-- the straight-angle count condition for the paper's tile -/
abbrev FanB (c : Cnt) : Prop := c.1 + 2 * c.2.2 = 3 ∧ c.2.1 + c.2.2 = 2

noncomputable def angValB (α β : ℝ) : Ang → ℝ
  | .al => α | .be => β | .ga => 2 * α + β

noncomputable def cvalB (α β : ℝ) (c : Cnt) : ℝ := (c.1 : ℝ) * α + (c.2.1 : ℝ) * β + (c.2.2 : ℝ) * (2 * α + β)

theorem cvalB_add (α β : ℝ) (a b : Cnt) : cvalB α β (Cnt.add a b) = cvalB α β a + cvalB α β b := by
  simp only [cvalB, Cnt.add]; push_cast; ring

theorem cvalB_ang (α β : ℝ) (a : Ang) : cvalB α β a.cnt = angValB α β a := by
  cases a <;> simp [cvalB, angValB, Ang.cnt]

theorem fan_of_cvalB {α β : ℝ} (h3 : 3 * α + 2 * β = Real.pi) (H1 : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi) (c : Cnt)
    (h : cvalB α β c = Real.pi) : FanB c := by
  obtain ⟨x, y, z⟩ := c
  have h' : (x : ℝ) * α + y * β + z * (2 * α + β) = ((3 : ℕ) : ℝ) * α + ((2 : ℕ) : ℝ) * β := by
    simp only [cvalB] at h; push_cast; linarith
  have := Erdos634.BeesonRow.lemma23_sector α β h3 H1 x y z 3 2 h'
  exact ⟨this.1, this.2⟩

/-- the half-plane fan for the paper's tile -/
theorem halfplane_junction_fanB {N : ℕ} (D : Dissection N) (model : Tri)
    (hcong : ∀ i, model.Congruent (D.tile i)) {α β : ℝ} (h3 : 3 * α + 2 * β = Real.pi)
    (H1 : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi) (hα : 0 < α) (hβ : 0 < β)
    (hA0 : cornerAngle (model.pts 1) (model.pts 0) (model.pts 2) = α)
    (hA1 : cornerAngle (model.pts 2) (model.pts 1) (model.pts 0) = β)
    (hA2 : cornerAngle (model.pts 0) (model.pts 2) (model.pts 1) = 2 * α + β)
    (p u : Plane) (hu : u ≠ 0) {r0 : ℝ} (hr0 : 0 < r0)
    (hfill : LeftHP p u ∩ ball p r0 ⊆ D.target.carrier)
    (S : Finset (Fin N))
    (hS : ∀ i ∈ S, (D.tile i).carrier ∩ ball p r0 ⊆ LeftHP p u)
    (hout : ∀ i, i ∉ S → volume ((D.tile i).carrier ∩ ball p r0 ∩ LeftHP p u) = 0)
    (tW tE : Fin N) (hW : tW ∈ S) (hE : tE ∈ S) (hWE : tW ≠ tE) (a a' : Ang)
    (hWa : (D.tile tW).localAngle p = angValB α β a) (hEa : (D.tile tE).localAngle p = angValB α β a') :
    ∃ m : Cnt, FanB (Cnt.add (Cnt.add a.cnt a'.cnt) m) := by
  have hpos : ∀ b : Ang, 0 < angValB α β b := by
    intro b; cases b <;> simp only [angValB] <;> linarith
  obtain ⟨x, y, z, hxyz⟩ := halfplane_equation D model hcong p u hu hr0 hfill S hS hout tW tE hW hE hWE
    (by rw [hWa]; exact hpos _) (by rw [hEa]; exact hpos _)
  rw [hA0, hA1, hA2, hWa, hEa] at hxyz
  refine ⟨(x, y, z), fan_of_cvalB h3 H1 _ ?_⟩
  rw [cvalB_add, cvalB_add, cvalB_ang, cvalB_ang]
  simp only [cvalB]
  linarith

theorem no_two_gammaB (a a' : Ang) (m : Cnt) (hF : FanB (Cnt.add (Cnt.add a.cnt a'.cnt) m))
    (h : a = Ang.ga ∧ a' = Ang.ga) : False := by
  obtain ⟨rfl, rfl⟩ := h
  obtain ⟨x, y, z⟩ := m
  obtain ⟨h1, h2⟩ := hF
  simp only [Cnt.add, Ang.cnt] at h1 h2
  omega

/-- the far-side fan at a point of an interior line, for the paper's tile -/
theorem farside_fan_vertexB {N : ℕ} (D : Dissection N) (model : Tri)
    (hcong : ∀ i, model.Congruent (D.tile i)) {α β : ℝ} (h3 : 3 * α + 2 * β = Real.pi)
    (H1 : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi) (hα : 0 < α) (hβ : 0 < β)
    (hA0 : cornerAngle (model.pts 1) (model.pts 0) (model.pts 2) = α)
    (hA1 : cornerAngle (model.pts 2) (model.pts 1) (model.pts 0) = β)
    (hA2 : cornerAngle (model.pts 0) (model.pts 2) (model.pts 1) = 2 * α + β)
    (p u : Plane) (hu : u ≠ 0) {r0 : ℝ} (hr0 : 0 < r0)
    (hball : ball p r0 ⊆ D.target.carrier)
    (hcov : ∀ c : Plane, cross u (c - p) = 0 → c ∈ ball p r0 →
      ∃ j, c ∈ (D.tile j).carrier ∧ (D.tile j).carrier ⊆ RightHP p u)
    (tW tE : Fin N) (hWE : tW ≠ tE)
    (hWL : (D.tile tW).carrier ⊆ LeftHP p u) (hEL : (D.tile tE).carrier ⊆ LeftHP p u)
    (a a' : Ang)
    (hWa : (D.tile tW).localAngle p = angValB α β a) (hEa : (D.tile tE).localAngle p = angValB α β a') :
    ∃ m : Cnt, FanB (Cnt.add (Cnt.add a.cnt a'.cnt) m) := by
  classical
  let S : Finset (Fin N) := Finset.univ.filter fun i => (D.tile i).carrier ∩ ball p r0 ⊆ LeftHP p u
  have hmemS : ∀ i, i ∈ S ↔ (D.tile i).carrier ∩ ball p r0 ⊆ LeftHP p u := by
    intro i; simp [S]
  refine halfplane_junction_fanB D model hcong h3 H1 hα hβ hA0 hA1 hA2 p u hu hr0
    (fun y hy => hball hy.2) S (fun i hi => (hmemS i).mp hi) ?_ tW tE
    ((hmemS tW).mpr (fun y hy => hWL hy.1)) ((hmemS tE).mpr (fun y hy => hEL hy.1)) hWE a a' hWa hEa
  intro i hi
  rcases not_straddle D p u hu hcov i with h | h
  · exact absurd ((hmemS i).mpr h) hi
  · exact h

/-- **Row orientation (combinatorial)** for the paper's tile: only `no_two_gammaB` is used. -/
theorem row_orient_combB (w : ℕ) (T : ℕ → Bool)
    (hmid : ∀ i, i + 1 < w → ∃ m : Cnt, FanB (Cnt.add (Cnt.add (lowA (T i)).cnt (upA (T (i + 1))).cnt) m))
    (hP : 0 < w → ∃ m : Cnt, FanB (Cnt.add (Cnt.add Ang.ga.cnt (upA (T 0)).cnt) m)) :
    ∀ i, i < w → T i = true := by
  have h0 : 0 < w → T 0 = true := by
    intro hw
    obtain ⟨m, hm⟩ := hP hw
    by_contra hF
    have : T 0 = false := by simpa using hF
    rw [this] at hm
    exact no_two_gammaB _ _ m hm ⟨rfl, rfl⟩
  have hstep : ∀ i, i + 1 < w → T i = true → T (i + 1) = true := by
    intro i hi hT
    obtain ⟨m, hm⟩ := hmid i hi
    by_contra hF
    have : T (i + 1) = false := by simpa using hF
    rw [hT, this] at hm
    exact no_two_gammaB _ _ m hm ⟨rfl, rfl⟩
  intro i hi
  induction i with
  | zero => exact h0 hi
  | succ k ih => exact hstep k hi (ih (by omega))

end Erdos634.Draft.BRPFW4

#print axioms Erdos634.Draft.BRPFW4.farside_fan_vertexB
#print axioms Erdos634.Draft.BRPFW4.row_orient_combB
