import Erdos634.Draft.Wk36D
import Erdos634.Draft.Wk36A

/-!
# Wk36E1: gluing three parallelogram tilings with one common tile (DCG 48 (2012), Theorem 2.1 (vi) existence)

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  No label is raised by this file.
Credit: Miklos Laczkovich (Discrete Comput. Geom. 48 (2012) 330-372, Theorem 2.1 (vi), existence proof pp. 335-336: "each of them can be tiled with
congruent triangles ... we obtain a tiling of `A` into congruent triangles ... Clearly, the tiling obtained is regular").

`assemble3`: three parallelograms `Q1, Q2, Q3` (each `ConvPoly 4` with `v0 + v2 = v1 + v3`, angle `γ` at vertex 0, sides at vertex 0 integer multiples `m ε, n ε`
of a common unit `ε`) whose carriers cover `P.carrier` with pairwise disjoint interiors: for every pair of positive integers `r1, r2` there is a `PolyTiling` of `P`
that is `RegularPQ`, whose model has `γ` at vertex 2 and sides `ε / r2`, `ε / r1` at it.  Proof: `para_tiling` with grid `(m r1) × (n r2)` on each `Q_k`
(the same tile on all three, by `tile_sas`), `remodel`, `regular_union`.
-/

open Erdos634.Geometry Erdos634.TilePlacement Erdos634.Draft.LaczFormal.Thm21 Erdos634.RegionDissection Erdos634.Draft.LaczFormal.RG

namespace Erdos634.Draft.Wk36

/-- one parallelogram: a regular tiling by the common tile. -/
theorem pg_tile (Q : ConvPoly 4) (g : Q.v 0 + Q.v 2 = Q.v 1 + Q.v 3) (γ ε : ℝ) (hε : 0 < ε) (r1 r2 : ℕ) (hr1 : 0 < r1) (hr2 : 0 < r2)
    (ha : Q.angle 0 = γ) (hs : ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ dist (Q.v 0) (Q.v 1) = m * ε ∧ dist (Q.v 0) (Q.v 3) = n * ε) :
    ∃ (N : ℕ) (T : PolyTiling N 4), T.P = Q ∧ RegularPQ T.C ∧ angleAt T.C.model 2 = γ ∧
      dist (T.C.model.pts 1) (T.C.model.pts 2) = ε / r2 ∧ dist (T.C.model.pts 2) (T.C.model.pts 0) = ε / r1 := by
  obtain ⟨m, n, hm, hn, d1, d3⟩ := hs
  obtain ⟨T, hTP, hreg, h0, h1, hang⟩ := Erdos634.Laczkovich9z5.para_tiling Q g (m * r1) (n * r2) (Nat.mul_pos hm hr1) (Nat.mul_pos hn hr2)
  refine ⟨_, T, hTP, hreg, by rw [hang, ha], ?_, ?_⟩
  · have e : dist (T.C.model.pts 1) (T.C.model.pts 2) = slen T.C 0 := rfl
    rw [e, h0, d3]
    have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    have : (r2 : ℝ) ≠ 0 := by exact_mod_cast hr2.ne'
    push_cast
    field_simp
  · have e : dist (T.C.model.pts 2) (T.C.model.pts 0) = slen T.C 1 := rfl
    rw [e, h1, d1]
    have : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
    have : (r1 : ℝ) ≠ 0 := by exact_mod_cast hr1.ne'
    push_cast
    field_simp

theorem assemble3 (P : ConvPoly 6) (Q1 Q2 Q3 : ConvPoly 4)
    (g1 : Q1.v 0 + Q1.v 2 = Q1.v 1 + Q1.v 3) (g2 : Q2.v 0 + Q2.v 2 = Q2.v 1 + Q2.v 3) (g3 : Q3.v 0 + Q3.v 2 = Q3.v 1 + Q3.v 3)
    (γ ε : ℝ) (hε : 0 < ε) (r1 r2 : ℕ) (hr1 : 0 < r1) (hr2 : 0 < r2)
    (a1 : Q1.angle 0 = γ) (a2 : Q2.angle 0 = γ) (a3 : Q3.angle 0 = γ)
    (s1 : ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ dist (Q1.v 0) (Q1.v 1) = m * ε ∧ dist (Q1.v 0) (Q1.v 3) = n * ε)
    (s2 : ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ dist (Q2.v 0) (Q2.v 1) = m * ε ∧ dist (Q2.v 0) (Q2.v 3) = n * ε)
    (s3 : ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ dist (Q3.v 0) (Q3.v 1) = m * ε ∧ dist (Q3.v 0) (Q3.v 3) = n * ε)
    (hcover : P.carrier = Q1.carrier ∪ Q2.carrier ∪ Q3.carrier)
    (d12 : Disjoint (interior Q1.carrier) (interior Q2.carrier))
    (d13 : Disjoint (interior Q1.carrier) (interior Q3.carrier))
    (d23 : Disjoint (interior Q2.carrier) (interior Q3.carrier)) :
    ∃ (N : ℕ) (T : PolyTiling N 6), T.P = P ∧ RegularPQ T.C ∧ angleAt T.C.model 2 = γ ∧
      dist (T.C.model.pts 1) (T.C.model.pts 2) = ε / r2 ∧ dist (T.C.model.pts 2) (T.C.model.pts 0) = ε / r1 := by
  obtain ⟨N1, T1, hP1, hR1, hA1, hx1, hy1⟩ := pg_tile Q1 g1 γ ε hε r1 r2 hr1 hr2 a1 s1
  obtain ⟨N2, T2, hP2, hR2, hA2, hx2, hy2⟩ := pg_tile Q2 g2 γ ε hε r1 r2 hr1 hr2 a2 s2
  obtain ⟨N3, T3, hP3, hR3, hA3, hx3, hy3⟩ := pg_tile Q3 g3 γ ε hε r1 r2 hr1 hr2 a3 s3
  have hc2 := tile_sas (T := T1.C.model) (U := T2.C.model) (by rw [hx1, hx2]) (by rw [hy1, hy2]) (by rw [hA1, hA2])
  have hc3 := tile_sas (T := T1.C.model) (U := T3.C.model) (by rw [hx1, hx3]) (by rw [hy1, hy3]) (by rw [hA1, hA3])
  have reg1 : T1.C.region = Q1.carrier := by rw [T1.region_eq, hP1]
  have reg2 : T2.C.region = Q2.carrier := by rw [T2.region_eq, hP2]
  have reg3 : T3.C.region = Q3.carrier := by rw [T3.region_eq, hP3]
  let C2 := remodel T2.C T1.C.model hc2.1
  let C3 := remodel T3.C T1.C.model hc3.1
  have hr2' : RegularPQ C2 := regular_remodel T2.C T1.C.model hc2.1 hc2.2 hR2
  have hr3' : RegularPQ C3 := regular_remodel T3.C T1.C.model hc3.1 hc3.2 hR3
  have hd12 : Disjoint (interior T1.C.region) (interior C2.region) := by
    show Disjoint (interior T1.C.region) (interior T2.C.region)
    rw [reg1, reg2]; exact d12
  let U12 := unionCongruentRegion T1.C C2 rfl hd12
  have hd123 : Disjoint (interior U12.region) (interior C3.region) := by
    show Disjoint (interior (T1.C.region ∪ T2.C.region)) (interior T3.C.region)
    rw [reg1, reg2, reg3]
    exact interior_union_disj (carrier_closed Q1) (carrier_closed Q2) d13 d23
  let U123 := unionCongruentRegion U12 C3 rfl hd123
  have hreg : RegularPQ U123 :=
    regular_union U12 C3 rfl hd123 (regular_union T1.C C2 rfl hd12 hR1 hr2') hr3'
  have hregion : U123.region = P.carrier := by
    show (T1.C.region ∪ T2.C.region) ∪ T3.C.region = P.carrier
    rw [reg1, reg2, reg3, hcover]
  refine ⟨N1 + N2 + N3, ⟨U123, P, hregion⟩, rfl, hreg, ?_, ?_, ?_⟩
  · exact hA1
  · exact hx1
  · exact hy1

end Erdos634.Draft.Wk36

#print axioms Erdos634.Draft.Wk36.pg_tile
#print axioms Erdos634.Draft.Wk36.assemble3
