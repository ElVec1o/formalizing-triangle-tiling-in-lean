import Erdos634.Draft.Wk79E
import Erdos634.Draft.Wk45B

/-!
# Wk79F: witnesses and negative controls for `Wk79A..E` (DCG 19 Proposition 1, Theorem 2)

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich.

Witnesses: `split_rect` (rectangle `5 × 2`, `p = 1`), `split_slant` (a non-rectangular trapezoid, leg slope `3/4`);
`slant_s_infinite` (`prop1_single` on a non-rectangular trapezoid); `square_prop1`, `triangle_prop1`
(`prop1_printed` on simple loops: the square, one piece, and the equilateral triangle, three pieces);
`cor5_square` (the antecedent `s(A) = ∞` of `Wk66.cor5_printed` is satisfiable: atom A3 of WK66);
`square_dissections_nonempty` (the dissections counted for the square have at least one tile).
Controls: `no_split_square` (without `DC ≥ 2 AD` the three-triangle split point does not exist);
`sA_point` / `not_simTrapDec_point` (a set without any dissection has `s = 0`, so `SimTrapDec` fails for it).
-/

namespace Erdos634.Draft.Wk79

open scoped Classical Cardinal
open Erdos634.Geometry Erdos634.Draft.Wk38 Erdos634.Draft.Wk56 Erdos634.CertCoord
open Erdos634.Draft.LaczFormal.Thm21 Erdos634.Draft.LaczFormal.RG Erdos634.Draft.LaczFormal4 Erdos634.Draft.LaczFormal4E
open Erdos634.Draft.Wk66 (sA)
open Erdos634.Draft.Wk53 (AllTriples)

/-- witness: the `5 × 2` rectangle, split point `p = 1` (the triangles have sides `1, 2, √5` up to scale) -/
theorem split_rect : Split 0 5 2 1 :=
  ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- witness: a non-rectangular trapezoid (`cot` of the base angle `3/4`, leg `5`, bases `29/2` and `17/2`) -/
theorem split_slant : Split (3 / 4) (29 / 2) 4 2 :=
  ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- negative control: in the unit square the base is shorter than twice the leg and there is no split point -/
theorem no_split_square : ¬ ∃ p, Split 0 1 1 p := by
  rintro ⟨p, H⟩
  have := H.hq
  nlinarith [sq_nonneg (p - 1 / 2)]

/-- a non-rectangular symmetric trapezoid (bases `3`, `3/2`, height `1`) has `s(T) = ∞` -/
theorem slant_s_infinite :
    (sA (frImg 0 stdFrame.u stdFrame.v (trapCoords (3 / 4) 3 1))).Infinite := by
  refine prop1_single (c := 3 / 4) (b := 3) (h := 1) one_pos (by norm_num) (by norm_num) ?_
  refine ⟨0, stdFrame.u, stdFrame.v, 1, one_pos, stdFrame.hu, stdFrame.hv, stdFrame.huv, ?_⟩
  simp

/-- the regular `n`-gon of apothem `1` as a simple loop -/
noncomputable def regLoop (m : ℕ) : SimpleLoop (m + 3) :=
  Erdos634.Draft.Wk45A.convLoop (regConv (m + 3) (by omega) 1 one_pos)

theorem regLoop_region (m : ℕ) : loopRegion (regLoop m) = regPoly (m + 3) 1 := by
  unfold regLoop
  rw [Erdos634.Draft.Wk45B.loopRegion_convLoop, regConv_carrier]

theorem regLoop_injective (m : ℕ) : Function.Injective (regLoop m).v := by
  intro i j h
  have h' : (regConv (m + 3) (by omega) 1 one_pos).v i = (regConv (m + 3) (by omega) 1 one_pos).v j := h
  set P := regConv (m + 3) (by omega) 1 one_pos with hP
  have key : ∀ i j : Fin (m + 3), P.v i = P.v j → i = j := by
    intro i j e
    by_contra hne
    have h10 : (1 : Fin (m + 3)) ≠ 0 := by
      intro e1
      have := congrArg Fin.val e1
      rw [Fin.val_one, Fin.val_zero] at this
      exact one_ne_zero this
    by_cases hj : j = i + 1
    · -- side `j` seen from vertex `i`
      have h2 : (1 : Fin (m + 3)) + 1 ≠ 0 := by
        intro e2
        have := congrArg Fin.val e2
        rw [Fin.val_add, Fin.val_one, Fin.val_zero, Nat.mod_eq_of_lt (by omega : 1 + 1 < m + 3)] at this
        omega
      have a1 : i ≠ j := hne
      have a2 : i ≠ j + 1 := by
        rw [hj]
        intro e3
        apply h2
        have e4 : i + (1 + 1) = i + 0 := by
          rw [add_zero, ← add_assoc]; exact e3.symm
        exact add_left_cancel e4
      have := P.left j i a1 a2
      rw [e] at this
      simp [cross2] at this
    · have := P.left i j (Ne.symm hne) hj
      rw [← e] at this
      simp [cross2] at this
  exact key i j h'

/-- witness for `prop1_printed`: the square (a single trapezoid) -/
theorem square_prop1 : #(sA (loopRegion (regLoop 1))) = ℵ₀ := by
  refine prop1_printed (regLoop 1) (regLoop_injective 1) ?_
  rw [regLoop_region]
  exact thm2_n4 1 one_pos

/-- witness for `prop1_printed` with three pieces: the equilateral triangle -/
theorem triangle_prop1 : #(sA (loopRegion (regLoop 0))) = ℵ₀ := by
  refine prop1_printed (regLoop 0) (regLoop_injective 0) ?_
  rw [regLoop_region]
  exact thm2_n3 1 one_pos

/-- the antecedent of Corollary 5 (`Wk66.cor5_printed`) is satisfiable: the square -/
theorem cor5_square : ∃ (θ : ℝ) (n : ℕ), Erdos634.Draft.Wk66.PolyListing (loopRegion (regLoop 1)) θ ∧
    TrapDec θ (Real.pi - θ) (loopRegion (regLoop 1)) n := by
  refine Erdos634.Draft.Wk66.cor5_printed (regLoop 1) (regLoop_injective 1) ?_
  rw [regLoop_region]
  exact prop1_infinite (thm2_n4 1 one_pos)

/-- the dissections counted in `s(R_4)` are genuine: each has at least one tile -/
theorem square_dissections_nonempty {N : ℕ} (D : SimRD N) (h : D.region = regPoly 4 1) : 0 < N := by
  rcases Nat.eq_zero_or_pos N with e | e
  · exfalso
    subst e
    have h0 : (0 : Plane) ∈ regPoly 4 1 := fun k => by simp
    rw [← h, ← D.covers] at h0
    obtain ⟨i, -⟩ := Set.mem_iUnion.mp h0
    exact i.elim0
  · exact e

/-- negative control: the one-point set has no dissection at all, so `s = 0` -/
theorem sA_point : sA ({0} : Set Plane) = ∅ := by
  have h : AllTriples ({0} : Set Plane) = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro v ⟨N, D, idx, hreg, -, -⟩
    rcases Nat.eq_zero_or_pos N with e | e
    · subst e
      have h0 : (0 : Plane) ∈ D.region := by rw [hreg]; rfl
      rw [← D.covers] at h0
      obtain ⟨i, -⟩ := Set.mem_iUnion.mp h0
      exact i.elim0
    · have sub : (D.tile ⟨0, e⟩).carrier ⊆ {0} := by
        rw [← hreg, ← D.covers]
        exact Set.subset_iUnion (fun i => (D.tile i).carrier) ⟨0, e⟩
      have h1 := (D.tile ⟨0, e⟩).interior_nonempty
      have h2 : interior ({0} : Set Plane) = ∅ := interior_singleton 0
      have := h1.mono (interior_mono sub)
      rw [h2] at this
      exact Set.not_nonempty_empty this
  unfold Erdos634.Draft.Wk66.sA
  rw [h, Set.image_empty]

theorem not_simTrapDec_point : ¬ SimTrapDec ({0} : Set Plane) := by
  intro h
  have := prop1_infinite h
  rw [sA_point] at this
  exact this Set.finite_empty

/-- **the first claim of the print's proof**: if the base `DC` is at least twice the leg `AD`, the trapezoid is the union of
three similar triangles (`DAP`, `PBA`, `CPB`).  `D = (0,0)`, `A = (dc, d)`, `C = (b, 0)`; the sign of `c` is free, so
`DC` may be either the longer or the shorter base. -/
theorem three_similar (c b d : ℝ) (hd : 0 < d) (hb : 0 < b) (ha : 0 < b - 2 * d * c)
    (h : 2 * dist (fr 0 stdFrame.u stdFrame.v 1 (0, 0)) (fr 0 stdFrame.u stdFrame.v 1 (d * c, d)) ≤ b) :
    ∃ D : SimRD 3, D.region = img stdFrame 0 1 (trapCoords c b d) := by
  have hL : dist (fr 0 stdFrame.u stdFrame.v 1 (0, 0)) (fr 0 stdFrame.u stdFrame.v 1 (d * c, d))
      = Real.sqrt (d ^ 2 * (1 + c ^ 2)) := by
    rw [dist_fr stdFrame 0 zero_le_one, one_mul]; congr 1; unfold d2; ring
  rw [hL] at h
  have h4 : 4 * (d ^ 2 * (1 + c ^ 2)) ≤ b ^ 2 := by
    have hs := Real.sq_sqrt (show 0 ≤ d ^ 2 * (1 + c ^ 2) by positivity)
    have := mul_self_le_mul_self (by positivity) h
    nlinarith
  obtain ⟨p, H⟩ := split_exists c b d hd hb ha h4
  exact ⟨{ region := img stdFrame 0 1 (trapCoords c b d)
           tile := fun k => tri stdFrame 0 (s := 1) one_ne_zero H k
           covers := tri_cover _ _ _ H
           interiors_disjoint := tri_disjoint stdFrame 0 one_pos H
           model := model H
           angles_match := fun k => ⟨Equiv.refl _, fun v => tri_angles stdFrame 0 one_pos H k v⟩ }, rfl⟩

end Erdos634.Draft.Wk79
