import Erdos634.Draft.Wk51A
import Erdos634.Draft.Wk50G2
import Erdos634.Draft.Wk50E4

/-!
# Wk51B: the strip identity in the frame (DCG 19 Lemma 7, atoms R4b and R4c, frame part)

NOTE / UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  Credit: M. Laczkovich, DCG 19 (1998) 411-425, Lemma 7.
Points of the strip in the frame `(u, vv u)`: `zP j = P_j = V + j l (cos gamma u + sin gamma vv u)`, `zW j = P_j + (b - 2 l cos gamma) u`, `zX j = P_j + b u`;
`P_j, W_j, X_j` lie on one line (`tri_PWX`).  With the steps `SP z a b` of `Wk51A` and the zig-zag sum `ZZ q = sum_{k < 2q+1} SP (zig k) (zig (k+1))` (`q + 1` trapezoids):
`strip_E`: `sum_{j <= q} EE j + ZZ q = SP (P_{q+1}) (W_{q+1}) + SP (X_0) (P_0)` where `EE j = SP (P_{j+1}) (W_{j+1}) + SP (W_{j+1}) (X_j) + SP (X_j) (P_j)` is the trapezoid sum without its base step;
`strip_frame`: with the base steps `SP (P_j) (P_{j+1})` (telescoping along `[V, V1]`), the sum of the `q + 1` trapezoid step sums plus `ZZ q` is
`SP (P_0) (P_{q+1}) + SP (P_{q+1}) (W_{q+1}) + SP (X_0) (P_0)`.
-/

namespace Erdos634.Draft.Wk51

open scoped Classical RealInnerProductSpace
open Erdos634.Geometry Erdos634.Draft.LaczFormal4 Erdos634.Draft.LaczFormal4E Erdos634.Draft.Wk48 Erdos634.Draft.Wk50

/-- the division points `P_j = V + j l (cos gamma u + sin gamma vv u)` of the side -/
noncomputable def zP (V u : Plane) (ℓ γ : ℝ) (j : ℕ) : Plane :=
  V + ((j : ℝ) * ℓ * Real.cos γ) • u + ((j : ℝ) * ℓ * Real.sin γ) • vv u

theorem zW_eq (V u : Plane) (ℓ γ : ℝ) (j : ℕ) : zW V u ℓ γ j = zP V u ℓ γ j + (bq ℓ γ - 2 * ℓ * Real.cos γ) • u := by
  unfold zW zP; module

theorem zX_eq (V u : Plane) (ℓ γ : ℝ) (j : ℕ) : zX V u ℓ γ j = zP V u ℓ γ j + bq ℓ γ • u := by
  unfold zX zP; module

theorem zP_line (V u : Plane) (ℓ γ : ℝ) (j : ℕ) :
    zP V u ℓ γ j = V + (j : ℝ) • ((ℓ * Real.cos γ) • u + (ℓ * Real.sin γ) • vv u) := by
  unfold zP; module

theorem SP_antisymm' {z a b : Plane} (h : z ∉ segment ℝ b a) : SP z a b + SP z b a = 0 :=
  SP_antisymm (by rwa [segment_symm])

theorem SP_tri_line' {z p q r a d : Plane} {r0 s0 t0 : ℝ} (hp : p = a + r0 • d) (hq : q = a + s0 • d) (hr : r = a + t0 • d)
    (h1 : z ∉ segment ℝ p q) (h2 : z ∉ segment ℝ q r) (h3 : z ∉ segment ℝ r p) :
    SP z p q + SP z q r + SP z r p = 0 := by
  subst hp hq hr
  exact SP_tri_line a d r0 s0 t0 h1 h2 h3

/-- `P_j, W_j, X_j` are collinear: the three steps around the triangle add up to zero -/
theorem tri_PWX (V u : Plane) (ℓ γ : ℝ) (j : ℕ) {z : Plane}
    (h1 : z ∉ segment ℝ (zP V u ℓ γ j) (zW V u ℓ γ j)) (h2 : z ∉ segment ℝ (zW V u ℓ γ j) (zX V u ℓ γ j))
    (h3 : z ∉ segment ℝ (zX V u ℓ γ j) (zP V u ℓ γ j)) :
    SP z (zP V u ℓ γ j) (zW V u ℓ γ j) + SP z (zW V u ℓ γ j) (zX V u ℓ γ j) + SP z (zX V u ℓ γ j) (zP V u ℓ γ j) = 0 :=
  SP_tri_line' (a := zP V u ℓ γ j) (d := u) (r0 := 0) (s0 := bq ℓ γ - 2 * ℓ * Real.cos γ) (t0 := bq ℓ γ)
    (by simp) (zW_eq V u ℓ γ j) (zX_eq V u ℓ γ j) h1 h2 h3

/-- trapezoid step sum without its base step -/
noncomputable def EE (z V u : Plane) (ℓ γ : ℝ) (j : ℕ) : ℝ :=
  SP z (zP V u ℓ γ (j + 1)) (zW V u ℓ γ (j + 1)) + SP z (zW V u ℓ γ (j + 1)) (zX V u ℓ γ j) + SP z (zX V u ℓ γ j) (zP V u ℓ γ j)

/-- the steps of the zig-zag `U_1 = zig 0, ..., zig (2q)` -/
noncomputable def ZZ (z V u : Plane) (ℓ γ : ℝ) (q : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (2 * q + 1), SP z (zig V u ℓ γ k) (zig V u ℓ γ (k + 1))

theorem zig_zero (V u : Plane) (ℓ γ : ℝ) : zig V u ℓ γ 0 = zX V u ℓ γ 0 := by
  have := zig_even V u ℓ γ 0
  simpa using this

theorem zig_one (V u : Plane) (ℓ γ : ℝ) : zig V u ℓ γ 1 = zW V u ℓ γ 1 := by
  have := zig_odd V u ℓ γ 0
  simpa using this

/-- **Strip identity, trapezoids without base steps** (induction on the number of trapezoids). -/
theorem strip_E (V u : Plane) (ℓ γ : ℝ) (z : Plane) (q : ℕ)
    (hT1 : ∀ j, j ≤ q → z ∉ segment ℝ (zP V u ℓ γ (j + 1)) (zW V u ℓ γ (j + 1)))
    (hT2 : ∀ j, j ≤ q → z ∉ segment ℝ (zW V u ℓ γ (j + 1)) (zX V u ℓ γ j))
    (hT3 : ∀ j, j ≤ q → z ∉ segment ℝ (zX V u ℓ γ j) (zP V u ℓ γ j))
    (hZ : ∀ j, 1 ≤ j → j ≤ q → z ∉ segment ℝ (zW V u ℓ γ j) (zX V u ℓ γ j)) :
    ∑ j ∈ Finset.range (q + 1), EE z V u ℓ γ j + ZZ z V u ℓ γ q =
      SP z (zP V u ℓ γ (q + 1)) (zW V u ℓ γ (q + 1)) + SP z (zX V u ℓ γ 0) (zP V u ℓ γ 0) := by
  induction q with
  | zero =>
    have a := SP_antisymm' (hT2 0 le_rfl)
    unfold ZZ EE
    simp only [Finset.sum_range_one, mul_zero, zero_add, Finset.range_one, Finset.sum_singleton]
    rw [zig_zero, zig_one]
    linarith
  | succ q ih =>
    have ih' := ih (fun j hj => hT1 j (by omega)) (fun j hj => hT2 j (by omega)) (fun j hj => hT3 j (by omega))
      (fun j h1 hj => hZ j h1 (by omega))
    have tri := tri_PWX V u ℓ γ (q + 1) (hT1 q (by omega)) (hZ (q + 1) (by omega) le_rfl) (hT3 (q + 1) le_rfl)
    have a := SP_antisymm' (hT2 (q + 1) le_rfl)
    have h1 : zig V u ℓ γ (2 * q + 1) = zW V u ℓ γ (q + 1) := zig_odd V u ℓ γ q
    have h2 : zig V u ℓ γ (2 * q + 1 + 1) = zX V u ℓ γ (q + 1) := by
      have := zig_even V u ℓ γ (q + 1)
      rwa [show 2 * (q + 1) = 2 * q + 1 + 1 by ring] at this
    have h3 : zig V u ℓ γ (2 * q + 1 + 1 + 1) = zW V u ℓ γ (q + 1 + 1) := by
      have := zig_odd V u ℓ γ (q + 1)
      rwa [show 2 * (q + 1) + 1 = 2 * q + 1 + 1 + 1 by ring] at this
    have hZZ : ZZ z V u ℓ γ (q + 1) = ZZ z V u ℓ γ q + SP z (zW V u ℓ γ (q + 1)) (zX V u ℓ γ (q + 1)) +
        SP z (zX V u ℓ γ (q + 1)) (zW V u ℓ γ (q + 1 + 1)) := by
      unfold ZZ
      rw [show 2 * (q + 1) + 1 = 2 * q + 1 + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, h1, h2, h3]
    rw [Finset.sum_range_succ, hZZ]
    unfold EE at ih' tri ⊢
    linarith

/-- the base steps along `P_0, ..., P_{q+1}` telescope -/
theorem base_chain (V u : Plane) (ℓ γ : ℝ) (hℓ : 0 < ℓ) (hγ0 : 0 < γ) (hγ1 : γ < Real.pi) {z : Plane} (n : ℕ)
    (hz : z ∉ segment ℝ (zP V u ℓ γ 0) (zP V u ℓ γ n)) :
    ∑ j ∈ Finset.range n, SP z (zP V u ℓ γ j) (zP V u ℓ γ (j + 1)) = SP z (zP V u ℓ γ 0) (zP V u ℓ γ n) := by
  simp only [zP_line] at hz ⊢
  have := SP_chain (z := z) V ((ℓ * Real.cos γ) • u + (ℓ * Real.sin γ) • vv u) (fun j : ℕ => (j : ℝ))
    (fun a b h => by show (a : ℝ) ≤ (b : ℝ); exact_mod_cast h) n (by simpa using hz)
  simpa using this

/-- **Frame form of R4b + R4c**: `q + 1` trapezoids and the zig-zag. -/
theorem strip_frame (V u : Plane) (ℓ γ : ℝ) (hℓ : 0 < ℓ) (hγ0 : 0 < γ) (hγ1 : γ < Real.pi) (z : Plane) (q : ℕ)
    (hP : z ∉ segment ℝ (zP V u ℓ γ 0) (zP V u ℓ γ (q + 1)))
    (hT1 : ∀ j, j ≤ q → z ∉ segment ℝ (zP V u ℓ γ (j + 1)) (zW V u ℓ γ (j + 1)))
    (hT2 : ∀ j, j ≤ q → z ∉ segment ℝ (zW V u ℓ γ (j + 1)) (zX V u ℓ γ j))
    (hT3 : ∀ j, j ≤ q → z ∉ segment ℝ (zX V u ℓ γ j) (zP V u ℓ γ j))
    (hZ : ∀ j, 1 ≤ j → j ≤ q → z ∉ segment ℝ (zW V u ℓ γ j) (zX V u ℓ γ j)) :
    ∑ j ∈ Finset.range (q + 1), (SP z (zP V u ℓ γ j) (zP V u ℓ γ (j + 1)) + EE z V u ℓ γ j) + ZZ z V u ℓ γ q =
      SP z (zP V u ℓ γ 0) (zP V u ℓ γ (q + 1)) + SP z (zP V u ℓ γ (q + 1)) (zW V u ℓ γ (q + 1)) + SP z (zX V u ℓ γ 0) (zP V u ℓ γ 0) := by
  have e := strip_E V u ℓ γ z q hT1 hT2 hT3 hZ
  have c := base_chain V u ℓ γ hℓ hγ0 hγ1 (q + 1) hP
  rw [Finset.sum_add_distrib, c]
  linarith

end Erdos634.Draft.Wk51
