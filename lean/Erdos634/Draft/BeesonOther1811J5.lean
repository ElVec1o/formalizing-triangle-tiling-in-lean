import Erdos634.Draft.BeesonOther1811J2
import Erdos634.Draft.BeesonOther1811J3a
import Erdos634.Draft.BeesonOther1811J3b
import Erdos634.Draft.BeesonOther1811J3c
import Erdos634.Draft.BeesonOther1811J3d
import Erdos634.Draft.BeesonOther1811J3f

/-!
# Beeson 1811.09723 v5, Lemma 14, `N >= 40` (arithmetic half), with the rational-tile hypothesis explicit

NOTE, UNAUDITED.  Credit: Michael Beeson (1811.09723, Lemma 14, Fig. 24, Table 5; Lemmas 11, 12, 13), Laczkovich, Zhang, Herdt, Rosu, Paliy.  Formalization debt, not progress
on the /goal outcomes.

`lem14_ge40`: let `(a,b,c)` be natural numbers with `0 < a < b` and `c^2 = a^2 + an a b + b^2`, `an = -1` (gamma = pi/3) or `an = 1` (gamma = 2 pi/3), let
`(p,q,r)` satisfy the printed cell bounds (`r >= 2`, `p + q + r < N/6 + 2`, `p, q >= 1` for gamma = pi/3), and `(p a + q b + r c)^2 = N a b` (area equation (11) with `X = pa + qb + rc`).
Then `40 <= N`.   HYPOTHESES made explicit, none derived here:
* `a, b, c` natural numbers: this is "the tile is rational" (Beeson: cited, not derived; the printed code's `C in QQ` silently drops the `p = q = 0`, gamma = 2pi/3 solutions
  with `s` rational and `c` irrational at N = 14, 21, 39 (also 56, 84)); with `c` irrational these ARE solutions of the equations, so the hypothesis is essential (Rust `irrC`);
* the cell: that a tiling of an equilateral triangle yields `(p,q,r)` with `r >= 2` and `p + q + r < N/6 + 2` is Lemmas 8, 11, 12, 13 (geometric half), NOT in Lean.
-/

namespace Erdos634.Draft.BeesonOther1811J

theorem lem14_box_nil {N : ℕ} (hN : N < 40) : BoxOK [] N 1 ∧ BoxOK [] N (-1) := by
  by_cases h1 : N < 24
  · exact boxNil_J2 N (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases h2 : N < 32
  · exact boxNil_J3a N (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases h3 : N < 36
  · exact boxNil_J3b N (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases h4 : N < 38
  · exact boxNil_J3c N (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  · exact boxNil_J3d N (List.mem_range'_1.2 ⟨by omega, by omega⟩)

theorem lem14_ge40 {N : ℕ} {an : ℤ} (han : an = 1 ∨ an = -1) {a b c p q r : ℕ} (ha : 0 < a) (hab : a < b)
    (hc : (c:ℤ)^2 = (a:ℤ)^2 + an*a*b + (b:ℤ)^2) (hp : an = -1 → 1 ≤ p ∧ 1 ≤ q) (hr : 2 ≤ r)
    (hs : p + q + r < N/6+2) (harea : (p*a+q*b+r*c)^2 = N*a*b) : 40 ≤ N := by
  by_contra hlt
  push Not at hlt
  have hbox : BoxOK [] N an := by
    rcases han with rfl | rfl
    · exact (lem14_box_nil hlt).1
    · exact (lem14_box_nil hlt).2
  obtain ⟨g, x, y, z, -, -, -, -, hmem⟩ := lem14_alg hbox han ha hab hc hp hr hs harea
  simp at hmem

/-- non-vacuity: the hypotheses of `lem14_alg` are met at N = 40, gamma = pi/3 by the tile (5,8,7) with cell (2,2,2) (printed Table 5 row 40); the conclusion is the list `[(5,8,7)]`. -/
theorem lem14_witness40 : ∃ g x y z : ℕ, 0 < g ∧ 5 = x*g ∧ 8 = y*g ∧ 7 = z*g ∧ (x,y,z) ∈ [(5,8,7)] :=
  lem14_alg (L := [(5,8,7)]) (N := 40) (an := -1) box40_tile (Or.inr rfl) (a := 5) (b := 8) (c := 7) (p := 2) (q := 2) (r := 2)
    (by norm_num) (by norm_num) (by norm_num) (fun _ => ⟨by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num)

#print axioms lem14_ge40
#print axioms lem14_witness40

end Erdos634.Draft.BeesonOther1811J
