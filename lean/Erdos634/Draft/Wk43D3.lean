import Erdos634.Draft.Wk43D2
import Erdos634.Draft.Wk42B

/-!
# Wk43D3: the polygon as a system of integer half-planes in skew coordinates (DCG 48 (2012), Theorem 2.1 (viii) existence)

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  No label is raised by this file.
Credit: Miklos Laczkovich (Discrete Comput. Geom. 48 (2012) 330-372, p. 336); skew-coordinate pattern of Wk36C1/Wk36C2.

* `LatD P u w eps`: the data of `Wk43D2.lattice_struct` (a frame, integer vertex coordinates `p_j, q_j`, edge multiplicities `n_j`, directions `(a_j, b_j) in D6`).
* `carrier_pq`: `pq V0 u w p q` lies in `P.carrier` iff `c_j <= a_j q - b_j p` for every edge `j`, where `c_j = a_j q_j - b_j p_j` is an integer.
* `strict_point`: there is a point with all these inequalities strict (the average of the vertices).
* `bounded_box`: `|p|, |q| <= B` on the carrier for some natural `B` (compactness, `Wk42B.carrier_compact`).
-/

open Erdos634.Geometry Erdos634.CertCoord Erdos634.Draft.LaczFormal.Thm21 Erdos634.Draft.Wk36 Erdos634.Laczkovich9z3

namespace Erdos634.Draft.Wk43

structure LatD {M : ℕ} [NeZero M] (P : ConvPoly M) (u w : Plane) (ε : ℝ) where
  F : Fr u w ε
  n : Fin M → ℕ
  a : Fin M → ℤ
  b : Fin M → ℤ
  p : Fin M → ℤ
  q : Fin M → ℤ
  hn : ∀ j, 0 < n j
  hD : ∀ j, (a j, b j) ∈ D6
  hv : ∀ j, P.v j = pq (P.v 0) u w (p j) (q j)
  he : ∀ j, P.v (j + 1) - P.v j = (n j : ℝ) • ((a j : ℝ) • u + (b j : ℝ) • w)

/-- the integer constant of the `j`-th edge half-plane. -/
def LatD.c {M : ℕ} [NeZero M] {P : ConvPoly M} {u w : Plane} {ε : ℝ} (L : LatD P u w ε) (j : Fin M) : ℤ :=
  L.a j * L.q j - L.b j * L.p j

theorem lattice_data {M : ℕ} [NeZero M] (P : ConvPoly M) (hr : RationalPoly P)
    (hang : ∀ i, P.angle i = Real.pi / 3 ∨ P.angle i = 2 * Real.pi / 3) :
    ∃ (u w : Plane) (ε : ℝ), Nonempty (LatD P u w ε) := by
  obtain ⟨u, w, ε, F, n, a, b, p, q, hn, hD, hv, he⟩ := lattice_struct P hr hang
  exact ⟨u, w, ε, ⟨⟨F, n, a, b, p, q, hn, hD, hv, he⟩⟩⟩

theorem cross_smul_pq {u w : Plane} (n a b c d : ℝ) :
    cross2 (n • (a • u + b • w)) (c • u + d • w) = n * (a * d - b * c) * cross2 u w := by
  have : n • (a • u + b • w) = (n * a) • u + (n * b) • w := by module
  rw [this, cross_pq]; ring

theorem edge_cross {M : ℕ} [NeZero M] {P : ConvPoly M} {u w : Plane} {ε : ℝ} (L : LatD P u w ε) (j : Fin M) (p q : ℝ) :
    cross2 (P.v (j + 1) - P.v j) (pq (P.v 0) u w p q - P.v j) =
      (L.n j : ℝ) * ((L.a j : ℝ) * q - (L.b j : ℝ) * p - (L.c j : ℝ)) * cross2 u w := by
  rw [L.he j]
  have e : pq (P.v 0) u w p q - P.v j = (p - L.p j) • u + (q - L.q j) • w := by
    conv_lhs => rw [L.hv j]
    rw [pq_sub]
  rw [e, cross_smul_pq]
  unfold LatD.c
  push_cast
  ring

theorem carrier_pq {M : ℕ} [NeZero M] {P : ConvPoly M} {u w : Plane} {ε : ℝ} (L : LatD P u w ε) (p q : ℝ) :
    pq (P.v 0) u w p q ∈ P.carrier ↔ ∀ j, (L.c j : ℝ) ≤ (L.a j : ℝ) * q - (L.b j : ℝ) * p := by
  have hK := L.F.K
  unfold ConvPoly.carrier
  simp only [Set.mem_setOf_eq]
  refine forall_congr' fun j => ?_
  rw [edge_cross L j p q]
  have hn : (0 : ℝ) < L.n j := by exact_mod_cast L.hn j
  rw [mul_nonneg_iff_of_pos_right hK, mul_nonneg_iff_of_pos_left hn]
  constructor <;> intro h <;> linarith

theorem vertex_ge {M : ℕ} [NeZero M] {P : ConvPoly M} {u w : Plane} {ε : ℝ} (L : LatD P u w ε) (i j : Fin M) :
    (L.c j : ℝ) ≤ (L.a j : ℝ) * (L.q i) - (L.b j : ℝ) * (L.p i) := by
  have hK := L.F.K
  have hn : (0 : ℝ) < L.n j := by exact_mod_cast L.hn j
  have h := edge_cross L j (L.p i) (L.q i)
  rw [← L.hv i] at h
  have hnn : 0 ≤ cross2 (P.v (j + 1) - P.v j) (P.v i - P.v j) := by
    by_cases h1 : i = j
    · subst h1; simp [cross2]
    · by_cases h2 : i = j + 1
      · subst h2; simp only [cross2, PiLp.sub_apply]; ring_nf; exact le_refl _
      · exact (P.left j i h1 h2).le
  rw [h] at hnn
  have := (mul_nonneg_iff_of_pos_right hK).mp hnn
  have := (mul_nonneg_iff_of_pos_left hn).mp this
  linarith

theorem vertex_gt {M : ℕ} [NeZero M] {P : ConvPoly M} {u w : Plane} {ε : ℝ} (L : LatD P u w ε) (j : Fin M) :
    (L.c j : ℝ) < (L.a j : ℝ) * (L.q (j + 1 + 1)) - (L.b j : ℝ) * (L.p (j + 1 + 1)) := by
  have hK := L.F.K
  have hn : (0 : ℝ) < L.n j := by exact_mod_cast L.hn j
  have h := edge_cross L j (L.p (j + 1 + 1)) (L.q (j + 1 + 1))
  rw [← L.hv (j + 1 + 1)] at h
  obtain ⟨h1, h2⟩ := fin3 P.three_le j
  have hpos := P.left j (j + 1 + 1) h1 h2
  rw [h] at hpos
  have := (mul_pos_iff_of_pos_right hK).mp hpos
  have := (mul_pos_iff_of_pos_left hn).mp this
  linarith

theorem strict_point {M : ℕ} [NeZero M] {P : ConvPoly M} {u w : Plane} {ε : ℝ} (L : LatD P u w ε) :
    ∃ p0 q0 : ℝ, ∀ j, (L.c j : ℝ) < (L.a j : ℝ) * q0 - (L.b j : ℝ) * p0 := by
  have hM0 : (0 : ℝ) < M := by exact_mod_cast (by have := P.three_le; omega : 0 < M)
  refine ⟨(∑ i, (L.p i : ℝ)) / M, (∑ i, (L.q i : ℝ)) / M, fun j => ?_⟩
  have hsum : 0 < ∑ i : Fin M, ((L.a j : ℝ) * (L.q i) - (L.b j : ℝ) * (L.p i) - (L.c j : ℝ)) := by
    refine Finset.sum_pos' (fun i _ => ?_) ⟨j + 1 + 1, Finset.mem_univ _, ?_⟩
    · linarith [vertex_ge L i j]
    · linarith [vertex_gt L j]
  have e : ∑ i : Fin M, ((L.a j : ℝ) * (L.q i) - (L.b j : ℝ) * (L.p i) - (L.c j : ℝ)) =
      (L.a j : ℝ) * (∑ i, (L.q i : ℝ)) - (L.b j : ℝ) * (∑ i, (L.p i : ℝ)) - M * (L.c j : ℝ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    simp
  rw [e] at hsum
  have : (L.a j : ℝ) * ((∑ i, (L.q i : ℝ)) / M) - (L.b j : ℝ) * ((∑ i, (L.p i : ℝ)) / M) - L.c j =
      ((L.a j : ℝ) * (∑ i, (L.q i : ℝ)) - (L.b j : ℝ) * (∑ i, (L.p i : ℝ)) - M * (L.c j : ℝ)) / M := by
    field_simp
  have h2 : 0 < (L.a j : ℝ) * ((∑ i, (L.q i : ℝ)) / M) - (L.b j : ℝ) * ((∑ i, (L.p i : ℝ)) / M) - L.c j := by
    rw [this]; positivity
  linarith

theorem coord_p {u w : Plane} (hK : 0 < cross2 u w) (V0 : Plane) (p q : ℝ) :
    cross2 (pq V0 u w p q - V0) w / cross2 u w = p := by
  have e : pq V0 u w p q - V0 = p • u + q • w := by unfold pq; module
  rw [e, div_eq_iff hK.ne']
  simp only [cross2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

theorem coord_q {u w : Plane} (hK : 0 < cross2 u w) (V0 : Plane) (p q : ℝ) :
    cross2 u (pq V0 u w p q - V0) / cross2 u w = q := by
  have e : pq V0 u w p q - V0 = p • u + q • w := by unfold pq; module
  rw [e, div_eq_iff hK.ne']
  simp only [cross2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

theorem bounded_box {M : ℕ} [NeZero M] {P : ConvPoly M} {u w : Plane} {ε : ℝ} (L : LatD P u w ε) :
    ∃ B : ℕ, ∀ p q : ℝ, pq (P.v 0) u w p q ∈ P.carrier → |p| ≤ B ∧ |q| ≤ B := by
  have hK := L.F.K
  have hc := Erdos634.Draft.Wk42B.carrier_compact P
  have c1 : Continuous (fun x : Plane => cross2 (x - P.v 0) w / cross2 u w) := by
    unfold cross2; fun_prop
  have c2 : Continuous (fun x : Plane => cross2 u (x - P.v 0) / cross2 u w) := by
    unfold cross2; fun_prop
  obtain ⟨C1, hC1⟩ := hc.exists_bound_of_continuousOn c1.continuousOn
  obtain ⟨C2, hC2⟩ := hc.exists_bound_of_continuousOn c2.continuousOn
  refine ⟨⌈max C1 C2⌉₊, fun p q hx => ?_⟩
  have e1 := hC1 _ hx
  have e2 := hC2 _ hx
  rw [coord_p hK, Real.norm_eq_abs] at e1
  rw [coord_q hK, Real.norm_eq_abs] at e2
  have hB := Nat.le_ceil (max C1 C2)
  exact ⟨le_trans e1 (le_trans (le_max_left _ _) hB), le_trans e2 (le_trans (le_max_right _ _) hB)⟩

end Erdos634.Draft.Wk43

#print axioms Erdos634.Draft.Wk43.carrier_pq
#print axioms Erdos634.Draft.Wk43.strict_point
#print axioms Erdos634.Draft.Wk43.bounded_box
