import Erdos634.Draft.Wk58T2

/-!
# Wk58S: `thm21_exist_v`: DCG 48 (2012), Theorem 2.1 (v), the existence part, forward reading

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  No label is raised by this file (a proposed label is in the work item addendum only).
Credit: Miklos Laczkovich (Discrete Comput. Geom. 48 (2012) 330-372, Thm 2.1 (v) and pp. 334-335, Fig. 1); framework Beeson, Beeson-Zhang (`Thm21Def`).

Printed (p. 333): "(v) `A` is a centrally symmetric rational `N`-gon, `N = 2k >= 8`, each angle of `A` equals `alpha + beta`, and the side lengths of `A` are `a_1, ..., a_k, a_1, ..., a_k` in this order,
where `a_1, ..., a_{k-1}` constitute a geometric progression of quotient `q = sin alpha / sin beta`, and `a_k >= q^{k-1} a_1`."  (p. 334) "whenever the polygon `A` and the angles `alpha, beta, gamma` satisfy
the conditions, `A` has a regular tiling with congruent triangles of angles `alpha, beta, gamma`."

`thm21_exist_v`: for `P : ConvPoly M`, `M = 2k`, `k >= 4`, rational, all angles `alpha + beta`, opposite sides equal, `a_n = P.side n` (vertices counterclockwise, start `s = 0`, forward reading),
`a_{n+1} = q a_n` for `n + 2 < k`, `q^{k-1} a_0 <= a_{k-1}`: a `PolyTiling` of `P` that is `RegularPQ`, whose model has the angles `(alpha, beta, gamma)` at the vertices `0, 1, 2`, and satisfies `Concl5`.
-/

open Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal.Thm21 Erdos634.CertCoord Erdos634.Draft.Wk36 Erdos634.Draft.Wk35 Erdos634.Laczkovich9z3
  Erdos634.Draft.LaczFormal.RG Erdos634.TilePlacement

namespace Erdos634.Draft.Wk58

theorem k_angle {M k : ℕ} [NeZero M] (hM : M = 2 * k) (P : ConvPoly M) (ha : ∀ i, P.angle i = P.angle 0) :
    (k : ℝ) * (Real.pi - P.angle 0) = Real.pi := by
  have hpi := Real.pi_pos
  have hM3 : 3 ≤ M := P.three_le
  have hsum := poly_angle_sum P
  have hconst : ∑ i : Fin M, P.angle i = M * P.angle 0 := by
    rw [Finset.sum_congr rfl (fun i _ => ha i)]; simp
  have hcast : (((M - 2 : ℕ) : ℝ)) = (M : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega)]; norm_num
  rw [hconst, hcast] at hsum
  have hMR : (M : ℝ) = 2 * k := by rw [hM]; push_cast; ring
  rw [hMR] at hsum
  nlinarith [hsum]

theorem ofNat_eq {M : ℕ} [NeZero M] {n : ℕ} (hn : n < M) : (Fin.ofNat M n : Fin M) = ⟨n, hn⟩ :=
  Fin.ext (by simp [Fin.val_ofNat, Nat.mod_eq_of_lt hn])

theorem thm21_exist_v {M k : ℕ} [NeZero M] (hM : M = 2 * k) (hk : 4 ≤ k) (P : ConvPoly M) (hrat : RationalPoly P)
    (α β γ : ℝ) (hα : 0 < α) (hβ : 0 < β) (hsum : α + β + γ = Real.pi)
    (hang : ∀ i, P.angle i = α + β) (hsym : ∀ i, P.side i = P.side (i + Fin.ofNat M k))
    (q : ℝ) (hq : q = Real.sin α / Real.sin β)
    (a : ℕ → ℝ) (ha : ∀ n, a n = P.side (0 + Fin.ofNat M n))
    (hgeo : ∀ n, n + 2 < k → a (n + 1) = q * a n) (hbd : q ^ (k - 1) * a 0 ≤ a (k - 1)) :
    ∃ (N : ℕ) (T : PolyTiling N M), T.P = P ∧ RegularPQ T.C ∧ angleAt T.C.model 0 = α ∧ angleAt T.C.model 1 = β ∧
      angleAt T.C.model 2 = γ ∧ Concl5 T.C T.P := by
  have hM3 : 3 ≤ M := P.three_le
  have hk2 : 2 ≤ k := by omega
  have haeq : ∀ i, P.angle i = P.angle 0 := fun i => by rw [hang i, hang 0]
  have hkang := k_angle hM P haeq
  have hγk : γ = Real.pi / k := by
    have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
    rw [hang 0] at hkang
    have hkγ : (k : ℝ) * γ = Real.pi := by
      have e : γ = Real.pi - (α + β) := by linarith
      rw [e]; exact hkang
    rw [eq_div_iff hk0, mul_comm]
    exact hkγ
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hγ : 0 < γ := by rw [hγk]; exact div_pos Real.pi_pos hkpos
  have hαpi : α < Real.pi := by linarith
  have hβpi : β < Real.pi := by linarith
  have hsa : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα hαpi
  have hsb : 0 < Real.sin β := Real.sin_pos_of_pos_of_lt_pi hβ hβpi
  have hqpos : 0 < q := by rw [hq]; exact div_pos hsa hsb
  -- sides
  have aval : ∀ n (hn : n < M), a n = P.side ⟨n, hn⟩ := by
    intro n hn; rw [ha n, ofNat_eq hn, zero_add]
  have hgeo' : ∀ (j : ℕ) (h : j + 2 < k), P.side ⟨j + 1, by omega⟩ = q * P.side ⟨j, by omega⟩ := by
    intro j h
    have := hgeo j h
    rw [aval (j + 1) (by omega), aval j (by omega)] at this
    exact this
  have hbd' : q ^ (k - 1) * P.side ⟨0, by omega⟩ ≤ P.side ⟨k - 1, by omega⟩ := by
    have := hbd
    rw [aval 0 (by omega), aval (k - 1) (by omega)] at this
    exact this
  have hs0 := Erdos634.Laczkovich9z3.side_pos P ⟨0, by omega⟩
  have hsl := Erdos634.Laczkovich9z3.side_pos P ⟨k - 1, by omega⟩
  -- rationality
  obtain ⟨t, r, ht, hr, h1⟩ := hrat ⟨1, by omega⟩ ⟨0, by omega⟩
  obtain ⟨b, a', hb, ha', h2⟩ := hrat ⟨k - 1, by omega⟩ ⟨0, by omega⟩
  have hs1 := hgeo' 0 (by omega)
  have htR : (0 : ℝ) < t := by exact_mod_cast ht
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have haR : (0 : ℝ) < a' := by exact_mod_cast ha'
  have hqrt : q = (r : ℝ) / t := by
    rw [hs1] at h1
    field_simp
    have : (t : ℝ) * q * P.side ⟨0, by omega⟩ = r * P.side ⟨0, by omega⟩ := by linarith [h1]
    exact mul_right_cancel₀ hs0.ne' (by linarith)
  have hρ : (a' : ℝ) / b = P.side ⟨k - 1, by omega⟩ / P.side ⟨0, by omega⟩ := by
    field_simp; linarith [h2]
  have hρle : ((r : ℝ) / t) ^ (k - 1) ≤ (a' : ℝ) / b := by
    rw [← hqrt, hρ, le_div_iff₀ hs0]; exact hbd'
  obtain ⟨n0, p, m, nn, hn0, hp, hnn, hpq, hmm⟩ := scales k (by omega) r t a' b hr ht ha' hb hρle
  rw [← hqrt] at hnn hpq hmm
  -- the spiral data
  obtain ⟨E, x, y, u0, u1, hxy, hu, ha0, ha1, hV, hE⟩ := poly_spiral_data hM hk2 P haeq hqpos hgeo'
  let D : SpData hM hk2 P q := ⟨E, x, y, u0, u1, hxy, hu, ha0, ha1, hV, hE⟩
  have hnn' : ∀ i < k, (nn i : ℝ) = q ^ i * n0 := fun i hi => hnn i hi.le
  -- the regular dissection of P.carrier
  obtain ⟨N, C, hmod, hreg, hR⟩ : ∃ (N : ℕ) (C : CongruentRegionDissection N), C.model = (D.fan hqpos n0 hn0 nn hnn').M0 ∧
      C.region = P.carrier ∧ RegularPQ C := by
    by_cases hm0 : m = 0
    · subst hm0
      have hdeg : P.side ⟨k - 1, by omega⟩ = q ^ (k - 1) * P.side ⟨0, by omega⟩ := by
        have h0 : ((0 : ℕ) : ℝ) = ((a' : ℝ) / b - q ^ (k - 1)) * n0 := hmm
        have hn0R : (0 : ℝ) < n0 := by exact_mod_cast hn0
        have : (a' : ℝ) / b = q ^ (k - 1) := by
          have := mul_eq_zero.mp (by simpa using h0.symm : ((a' : ℝ) / b - q ^ (k - 1)) * n0 = 0)
          rcases this with h | h
          · linarith
          · exact absurd h hn0R.ne'
        rw [hρ] at this
        field_simp at this
        linarith
      exact D.poly_regular_deg hk (haeq) hsym hqpos n0 hn0 nn hnn' hdeg
    · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
      have hmreal : (m : ℝ) * P.side ⟨0, by omega⟩ = (P.side ⟨k - 1, by omega⟩ - q ^ (k - 1) * P.side ⟨0, by omega⟩) * n0 := by
        rw [hmm, hρ]
        field_simp
      exact D.poly_regular hk haeq hsym hqpos n0 hn0 nn hnn' p m hp hm1 hpq hmreal hbd'
  -- the model angles
  have hdγ : (D.fan hqpos n0 hn0 nn hnn').d = γ := by rw [hγk]; rfl
  have hqF : (D.fan hqpos n0 hn0 nn hnn').q = Real.sin α / Real.sin β := by rw [← hq]; rfl
  obtain ⟨g0, g1, g2⟩ := (D.fan hqpos n0 hn0 nn hnn').angles_M0 hα hβ hdγ hsum hqF
  rw [← hmod] at g0 g1 g2
  refine ⟨N, ⟨C, P, hreg⟩, rfl, hR, g0, g1, g2, ?_⟩
  refine ⟨k, hM, hk, hrat, fun i => ?_, hsym, q, Or.inl ?_, 0, false, a, fun n => ?_, hgeo, hbd⟩
  · show P.angle i = angleAt C.model 0 + angleAt C.model 1
    rw [g0, g1, hang i]
  · show q = Real.sin (angleAt C.model 0) / Real.sin (angleAt C.model 1)
    rw [g0, g1]; exact hq
  · simp [ha n]

end Erdos634.Draft.Wk58

#print axioms Erdos634.Draft.Wk58.thm21_exist_v
