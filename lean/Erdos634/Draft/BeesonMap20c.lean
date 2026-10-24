import Erdos634.Draft.BeesonMap19c
import Erdos634.Draft.BeesonMap20a

/-!
# Beeson map, batch 20c: I-T12.12 (algorithm: finite set `Delta(N)` of `(a,b,c,X)` for the `2 pi/3` tile)

NOTE, UNAUDITED.  Credit: Michael Beeson (arXiv 1206.1974 v7, Thm 12.10, Thm 12.12, Lemma 12.9), Roșu, Zhang, Herdt,
Laczkovich, Paliy.  Formalization debt, not progress on the /goal outcomes.

Printed Thm 12.12: given `N`, one can compute a finite set `Delta` of `(a,b,c,X)` such that an `N`-tiling of an isosceles
`ABC` (base angles `alpha`) by a `gamma = 2 pi/3` tile forces `(a,b,c)` = the (primitive integer) tile and `X` = the side of
`ABC`, for some member of `Delta`.  Printed algorithm (proof of Thm 12.10): `a, b <= N`, `c^2 = a^2 + b^2 + ab`, `2b + a | N`,
`N b/(2b+a) = m^2` is a square, `X = m c`, `Y = m(2b+a)` (Lemma 12.9).  (The printed "triangle" check is automatic from
`c^2 = a^2 + b^2 + ab`, and the printed "`N/(2b+1)`" in the 12.12 proof is a typo for `2b+a`.)

Here `delta12 N` is that algorithm as a computable `Finset`; `delta12_complete_geo` is the completeness statement for a real
`CongruentDissection` (tile sides `t * (a,b,c)`, target side lengths `t * (X, Y)`, i.e. the hypotheses of Lemma 12.9 that `X, Y` are
integers in tile units), using `beeson_l12_8_geo` and `l12_9_arith`.  Non-vacuity: the certified 2673-tiling (`t = 1890`,
`(a,b,c,X) = (5,3,7,189)`) is a real instance, so `(5,3,7,189) in delta12 2673`.  Computations: `delta12 N = {}` for `N <= 32`
(Thm 12.10's lower bound 33), `delta12 33 = {(5,3,7,21)}`, `delta12 37 = {(5,16,19,76)}` (Table 5).
-/

namespace Erdos634.BeesonMap20c

open Erdos634.Geometry

/-- The algorithm of Beeson's proof of Theorem 12.10 / 12.12, as a finite set. -/
def delta12 (N : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  (((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N)).filter (fun p =>
      Nat.sqrt (p.1 ^ 2 + p.2 ^ 2 + p.1 * p.2) ^ 2 = p.1 ^ 2 + p.2 ^ 2 + p.1 * p.2 ∧
      Nat.gcd (Nat.gcd p.1 p.2) (Nat.sqrt (p.1 ^ 2 + p.2 ^ 2 + p.1 * p.2)) = 1 ∧
      (2 * p.2 + p.1) ∣ N ∧
      Nat.sqrt (N / (2 * p.2 + p.1) * p.2) ^ 2 = N / (2 * p.2 + p.1) * p.2)).image
    (fun p => (p.1, p.2, Nat.sqrt (p.1 ^ 2 + p.2 ^ 2 + p.1 * p.2),
      Nat.sqrt (N / (2 * p.2 + p.1) * p.2) * Nat.sqrt (p.1 ^ 2 + p.2 ^ 2 + p.1 * p.2)))

theorem mem_delta12 {N a b c X : ℕ} :
    (a, b, c, X) ∈ delta12 N ↔
      (1 ≤ a ∧ a ≤ N ∧ 1 ≤ b ∧ b ≤ N) ∧ c ^ 2 = a ^ 2 + b ^ 2 + a * b ∧
      Nat.gcd (Nat.gcd a b) c = 1 ∧ (2 * b + a) ∣ N ∧
      ∃ m : ℕ, N / (2 * b + a) * b = m ^ 2 ∧ X = m * c := by
  unfold delta12
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Prod.exists, Prod.mk.injEq]
  constructor
  · rintro ⟨a', b', ⟨⟨⟨h1, h2⟩, h3, h4⟩, hc, hg, hd, hm⟩, rfl, rfl, rfl, rfl⟩
    refine ⟨⟨h1, h2, h3, h4⟩, hc, hg, hd, Nat.sqrt (N / (2 * b' + a') * b'), hm.symm, rfl⟩
  · rintro ⟨⟨h1, h2, h3, h4⟩, hc, hg, hd, m, hm, rfl⟩
    have hcs : Nat.sqrt (a ^ 2 + b ^ 2 + a * b) = c := by rw [← hc]; exact Nat.sqrt_eq' c
    have hms : Nat.sqrt (N / (2 * b + a) * b) = m := by rw [hm]; exact Nat.sqrt_eq' m
    refine ⟨a, b, ⟨⟨⟨h1, h2⟩, h3, h4⟩, ?_, ?_, hd, ?_⟩, rfl, rfl, ?_, ?_⟩
    · rw [hcs]; exact hc
    · rw [hcs]; exact hg
    · rw [hms]; exact hm.symm
    · exact hcs
    · rw [hms, hcs]

/-- Arithmetic completeness: the hypotheses of Lemma 12.9 put `(a,b,c,X)` in `delta12 N`. -/
theorem delta12_complete_arith (a b c N X Y : ℕ) (hb : 0 < b) (hc : 0 < c) (hN : 0 < N)
    (hrel : c ^ 2 = a ^ 2 + b ^ 2 + a * b) (hg : Nat.gcd (Nat.gcd a b) c = 1)
    (harea : X ^ 2 * (2 * b + a) = N * b * c ^ 2) (hXY : X * Y = N * b * c) (ha : 0 < a) :
    (a, b, c, X) ∈ delta12 N := by
  obtain ⟨hd, q, m, hq, hqb, hX, -⟩ := Erdos634.Draft.BeesonMap19c.l12_9_arith a b c N X Y hb hc hN hrel hg harea hXY
  have hle : 2 * b + a ≤ N := Nat.le_of_dvd hN hd
  refine mem_delta12.mpr ⟨⟨ha, by omega, hb, by omega⟩, hrel, hg, hd, m, ?_, hX⟩
  have : N / (2 * b + a) = q := by rw [hq]; exact Nat.mul_div_cancel_left q (by omega)
  rw [this]; exact hqb

/-- **Beeson Theorem 12.12 (completeness half, geometric).**  A real `N`-tiling of an isosceles `ABC` (base angles `alpha`, corners
`0,1`) by the `2 pi/3` tile, with tile sides `t (a,b,c)` (`gcd = 1`) and `ABC` side/base `t X`, `t Y`, forces `(a,b,c,X) in delta12 N`. -/
theorem delta12_complete_geo {N : ℕ} (D : CongruentDissection N) {α : ℝ} (a b c X Y : ℕ) (t : ℝ) (ht : 0 < t)
    (h : D.model.TwoPiThreeData α (t * a) (t * b) (t * c))
    (hA : D.target.angleAt 0 = α) (hB : D.target.angleAt 1 = α)
    (hX : D.target.oppLen 0 = t * X) (hY : D.target.oppLen 2 = t * Y)
    (hg : Nat.gcd (Nat.gcd a b) c = 1) (hN : 0 < N) :
    (a, b, c, X) ∈ delta12 N := by
  obtain ⟨hrel, -, h8, h9⟩ := Erdos634.Draft.BeesonIso2c.beeson_l12_8_geo D h hA hB
  rw [hX] at h8 h9
  rw [hY] at h9
  have hbpos : 0 < b := by
    obtain ⟨σ, -, o0, -, o1, -, o2⟩ := h
    have : 0 < D.model.oppLen (σ 1) := D.model.oppLen_pos _
    rw [o1] at this
    have : (0 : ℝ) < b := by nlinarith
    exact_mod_cast this
  have hcpos : 0 < c := by
    obtain ⟨σ, -, o0, -, o1, -, o2⟩ := h
    have : 0 < D.model.oppLen (σ 2) := D.model.oppLen_pos _
    rw [o2] at this
    have : (0 : ℝ) < c := by nlinarith
    exact_mod_cast this
  have hapos : 0 < a := by
    obtain ⟨σ, -, o0, -, o1, -, o2⟩ := h
    have : 0 < D.model.oppLen (σ 0) := D.model.oppLen_pos _
    rw [o0] at this
    have : (0 : ℝ) < a := by nlinarith
    exact_mod_cast this
  have ht2 : 0 < t ^ 2 := by positivity
  have ht3 : 0 < t ^ 3 := by positivity
  have r1 : ((c : ℝ)) ^ 2 = a ^ 2 + b ^ 2 + a * b :=
    mul_left_cancel₀ ht2.ne' (by linear_combination hrel)
  have r2 : (X : ℝ) ^ 2 * (2 * b + a) = N * b * c ^ 2 :=
    mul_left_cancel₀ ht3.ne' (by linear_combination h8)
  have r3 : (X : ℝ) * Y = N * b * c :=
    mul_left_cancel₀ ht2.ne' (by linear_combination h9)
  exact delta12_complete_arith a b c N X Y hbpos hcpos hN (by exact_mod_cast r1) hg (by exact_mod_cast r2)
    (by exact_mod_cast r3) hapos

theorem delta12_of_eq {N M : ℕ} (h : N = M) (x : ℕ × ℕ × ℕ × ℕ) (hx : x ∈ delta12 N) : x ∈ delta12 M := by
  subst h; exact hx

set_option maxRecDepth 100000 in
/-- Non-vacuity: the certified 2673-tiling is an instance of the hypotheses, so `(5,3,7,189) in delta12 2673`. -/
theorem delta12_wit : (5, 3, 7, 189) ∈ delta12 2673 := by
  have W := Erdos634.Draft.BeesonIsoT1211.witness_hyps
  refine delta12_of_eq Erdos634.Draft.G3CIso2673.cert_len _ ?_
  refine delta12_complete_geo (Erdos634.Draft.G3CIsoControl.D) (α := Erdos634.Draft.G3CIsoControl.β) 5 3 7 189 297
    1890 (by norm_num) ?_ W.2.2.1 W.2.2.2 ?_ ?_ (by norm_num) (by rw [Erdos634.Draft.G3CIso2673.cert_len]; norm_num)
  · simpa using W.2.1
  · rw [Erdos634.Draft.G3CIsoControl.t_opp0]; norm_num
  · rw [Erdos634.Draft.G3CIsoControl.t_opp2]; norm_num

/-- Thm 12.10 lower bound (printed: "no entries for N < 33"): `delta12 N` is empty for `N <= 32`. -/
theorem delta12_empty_lt33 : ∀ N : ℕ, N ≤ 32 → delta12 N = ∅ := by decide +kernel

theorem delta12_33 : delta12 33 = {(5, 3, 7, 21)} := by decide +kernel
theorem delta12_37 : delta12 37 = {(5, 16, 19, 76)} := by decide +kernel

end Erdos634.BeesonMap20c

#print axioms Erdos634.BeesonMap20c.mem_delta12
#print axioms Erdos634.BeesonMap20c.delta12_complete_geo
#print axioms Erdos634.BeesonMap20c.delta12_wit
#print axioms Erdos634.BeesonMap20c.delta12_empty_lt33
#print axioms Erdos634.BeesonMap20c.delta12_33
#print axioms Erdos634.BeesonMap20c.delta12_37
