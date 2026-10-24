-- Draft/LaczFormalDCG19Ear85.lean -- H2 (diagonal, part 2): `overlap_aux`.  If WP = Wa + Wb off N0 ⊆ edgeQa ∪ edgeQb with WP ≤ 1 there, Wa, Wb ∈ {0,1}, then an edge point z of Qa that is not on Qb is NOT in
--   closure{Wb ≠ 0 off the edges of Qb}.   (Near z, Wb ≡ 1; just inside Qa near an edge point Wa = 1 ⇒ WP = 2.)
-- NOTE, UNAUDITED.  Credit: Laczkovich (DCG 19 (1998), Thm 4; DCG 48 (2012), Sect. 6), Beeson-Zhang.
import Erdos634.Draft.LaczFormalDCG19Ear84

open scoped Classical
open Erdos634.Geometry
open Erdos634.Draft.LaczFormal4
open Fin.NatCast
open Erdos634.Draft.LaczFormal.WN (windP edgeSetP)

namespace Erdos634.Draft.LaczFormal4E

theorem overlap_aux {na nb : ℕ} [NeZero na] [NeZero nb] (Qa : SimpleLoop na) (hinja : Function.Injective Qa.v)
    (ha01 : ∀ z, z ∉ edgeSetP Qa.v → windP Qa.v z = 0 ∨ windP Qa.v z = 1)
    (Qb : SimpleLoop nb) (hb01 : ∀ z, z ∉ edgeSetP Qb.v → windP Qb.v z = 0 ∨ windP Qb.v z = 1)
    (F : Plane → ℝ) (N0 : Set Plane) (hN0 : N0 ⊆ edgeSetP Qa.v ∪ edgeSetP Qb.v)
    (hsum : ∀ y, y ∉ N0 → F y = windP Qa.v y + windP Qb.v y) (hF : ∀ y, y ∉ N0 → F y ≤ 1)
    (z : Plane) (hza : z ∈ edgeSetP Qa.v) (hzb : z ∉ edgeSetP Qb.v) :
    z ∉ closure {y | y ∉ edgeSetP Qb.v ∧ windP Qb.v y ≠ 0} := by
  intro hcl
  obtain ⟨ε, hε, hlc⟩ := windP_locConst Qb.v z hzb
  obtain ⟨y0, ⟨hy0E, hy0W⟩, hy0d⟩ := Metric.mem_closure_iff.mp hcl ε hε
  have hWz : windP Qb.v z = 1 := by
    have := (hlc y0 (by rwa [dist_comm])).2
    rcases hb01 y0 hy0E with h | h
    · exact absurd h hy0W
    · rw [← this]; exact h
  obtain ⟨i, X, hXs, h1, h2, hne, hother, hXd⟩ := edge_interior_near Qa hinja z hza (ε / 2) (by positivity)
  obtain ⟨y, hyd, hyE, hyW⟩ := exists_inside_near Qa ha01 i hne X hXs h1 h2 hother (ε / 2) (by positivity)
  have hyz : dist y z < ε := by
    calc dist y z ≤ dist y X + dist X z := dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := by linarith
      _ = ε := by ring
  obtain ⟨hyEb, hyWb⟩ := hlc y hyz
  have hyN : y ∉ N0 := fun h => by
    rcases hN0 h with h' | h'
    · exact hyE h'
    · exact hyEb h'
  have := hsum y hyN
  have := hF y hyN
  rw [hyW, hyWb, hWz] at *
  linarith

end Erdos634.Draft.LaczFormal4E

#print axioms Erdos634.Draft.LaczFormal4E.overlap_aux
