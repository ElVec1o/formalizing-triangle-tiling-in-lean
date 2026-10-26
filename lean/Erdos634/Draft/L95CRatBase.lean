import Erdos634.Draft.L95CRatStrips
import Erdos634.Draft.LaczFormalTrapChart2
import Erdos634.Draft.LaczFormalL35Print
import Erdos634.Draft.L95CBridge

/-!
# L95C RatBase: the base case of Lemma 2.2(ii) for a rational tile and rational data is a `RatSimDiss` (Lemma 2.2 bridge, 2026-10-26)

NOTE / UNAUDITED.  Credit: Laczkovich (Discrete Math. 140 (1995) 79-94, Lemma 2.2), Beeson, Beeson-Zhang, Zhang, Roșu, Paliy, Herdt, Mihaletzky.
`RatPar R P`: the real-angle data `P` (`sa, sb, ca, cb, p, q`) belongs to the rational tile `R`: `cos` are the rational cosines of `R`, `sa^2, sb^2, sa sb, p, q` are rational (a rational tile has `sin^2` rational and
`sin alpha / a = sin beta / b`), and `(sa^2, sb^2, sg^2)` is proportional to `(a^2, b^2, c^2)`.  Then `L22_K P` is a union of `RatSimTile`s: the two tile copies (one rational side each) and the parallelogram by the rational Lemma 2.2(i).
-/

namespace Erdos634.L95C.Strips

open Erdos634.Geometry Erdos634.LaczL22 Erdos634.LaczL21 Erdos634.CertCoord Erdos634.L95C.L22 Erdos634.L95C.Gen Erdos634.L95C Erdos634.LaczL35
  Erdos634.LaczL37 Erdos634.LaczTrapChart EuclideanGeometry

def IsQ (x : ℝ) : Prop := ∃ r : ℚ, x = r

theorem IsQ.mul {x y : ℝ} (hx : IsQ x) (hy : IsQ y) : IsQ (x * y) := by
  obtain ⟨a, rfl⟩ := hx; obtain ⟨b, rfl⟩ := hy; exact ⟨a * b, by push_cast; ring⟩
theorem IsQ.add {x y : ℝ} (hx : IsQ x) (hy : IsQ y) : IsQ (x + y) := by
  obtain ⟨a, rfl⟩ := hx; obtain ⟨b, rfl⟩ := hy; exact ⟨a + b, by push_cast; ring⟩
theorem IsQ.sub {x y : ℝ} (hx : IsQ x) (hy : IsQ y) : IsQ (x - y) := by
  obtain ⟨a, rfl⟩ := hx; obtain ⟨b, rfl⟩ := hy; exact ⟨a - b, by push_cast; ring⟩
theorem IsQ.neg {x : ℝ} (hx : IsQ x) : IsQ (-x) := by
  obtain ⟨a, rfl⟩ := hx; exact ⟨-a, by push_cast; ring⟩
theorem IsQ.ofNat (n : ℕ) : IsQ (n : ℝ) := ⟨n, by push_cast; ring⟩
theorem IsQ.two : IsQ (2 : ℝ) := ⟨2, by norm_num⟩
theorem IsQ.pow {x : ℝ} (hx : IsQ x) (n : ℕ) : IsQ (x ^ n) := by
  obtain ⟨a, rfl⟩ := hx; exact ⟨a ^ n, by push_cast; ring⟩

structure RatPar (R : RTri) (P : Par) : Prop where
  hca : P.ca = ((R.b : ℝ) ^ 2 + (R.c : ℝ) ^ 2 - (R.a : ℝ) ^ 2) / (2 * R.b * R.c)
  hcb : P.cb = ((R.a : ℝ) ^ 2 + (R.c : ℝ) ^ 2 - (R.b : ℝ) ^ 2) / (2 * R.a * R.c)
  hsa2 : IsQ (P.sa ^ 2)
  hsb2 : IsQ (P.sb ^ 2)
  hsasb : IsQ (P.sa * P.sb)
  hp : IsQ P.p
  hq : IsQ P.q
  hprop1 : P.sa ^ 2 * (R.b : ℝ) ^ 2 = P.sb ^ 2 * (R.a : ℝ) ^ 2
  hprop2 : P.sa ^ 2 * (R.c : ℝ) ^ 2 = P.sg ^ 2 * (R.a : ℝ) ^ 2

theorem RatPar.ca_q {R : RTri} {P : Par} (h : RatPar R P) : IsQ P.ca := by
  rw [h.hca]; exact ⟨((R.b : ℚ) ^ 2 + R.c ^ 2 - R.a ^ 2) / (2 * R.b * R.c), by push_cast; ring⟩
theorem RatPar.cb_q {R : RTri} {P : Par} (h : RatPar R P) : IsQ P.cb := by
  rw [h.hcb]; exact ⟨((R.a : ℚ) ^ 2 + R.c ^ 2 - R.b ^ 2) / (2 * R.a * R.c), by push_cast; ring⟩

/-- `ca q sa sb + cb q sa^2 = q sa sg` is rational. -/
theorem RatPar.dd_q {R : RTri} {P : Par} (h : RatPar R P) : IsQ (P.ca * P.q * P.sa * P.sb + P.cb * P.q * P.sa ^ 2) := by
  have e : P.ca * P.q * P.sa * P.sb + P.cb * P.q * P.sa ^ 2 = P.ca * P.q * (P.sa * P.sb) + P.cb * P.q * P.sa ^ 2 := by ring
  rw [e]
  exact ((h.ca_q.mul h.hq).mul h.hsasb).add ((h.cb_q.mul h.hq).mul h.hsa2)

theorem RatPar.fx_q {R : RTri} {P : Par} (h : RatPar R P) : IsQ P.fx := by
  have e : P.fx = P.p * (P.sa * P.sb) - 2 * P.ca * P.cb * P.q * (P.sa * P.sb) + 2 * P.q * (P.sa * P.sb) ^ 2 - P.q * P.sa ^ 2 - P.q * P.sb ^ 2 := by
    unfold Par.fx; ring
  rw [e]
  have hq := h.hq
  have hs := h.hsasb
  refine (((h.hp.mul hs).sub ((((IsQ.two.mul h.ca_q).mul h.cb_q).mul hq).mul hs)).add ((IsQ.two.mul hq).mul (hs.pow 2))).sub (hq.mul h.hsa2) |>.sub (hq.mul h.hsb2)

theorem dist_q_of_dsq (x y : P2) (r : ℚ) (hr : 0 ≤ (r : ℝ)) (h : dsq x y = (r : ℝ) ^ 2) : dist (pt x) (pt y) = r := by
  have h1 := dist_pt_sq x y
  rw [h] at h1
  exact (sq_eq_sq₀ dist_nonneg hr).mp h1

/-- The triangle with vertices `p q r`, any orientation. -/
noncomputable def triN (p q r : P2) (h : D3 p q r ≠ 0) : Tri := mkTri p.1 p.2 q.1 q.2 r.1 r.2 h

theorem carrier_triN (p q r : P2) (h : D3 p q r ≠ 0) :
    (triN p q r h).carrier = convexHull ℝ {pt p, pt q, pt r} := by
  show convexHull ℝ (Set.range (triN p q r h).pts) = _
  congr 1
  ext x
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨k, rfl⟩
    fin_cases k
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩

theorem ratsimtile_of_simto (R : RTri) (x y z : P2) (h : D3 x y z ≠ 0) (sa2 sb2 g2 : ℝ)
    (h1 : sa2 * (R.b : ℝ) ^ 2 = sb2 * (R.a : ℝ) ^ 2) (h2 : sa2 * (R.c : ℝ) ^ 2 = g2 * (R.a : ℝ) ^ 2)
    (hS : SimTo sa2 sb2 g2 x y z) (r : ℚ) (hr : dist (pt y) (pt z) = r) : RatSimTile R.Δ (triN x y z h) := by
  obtain ⟨ha, hyz, e1, e2⟩ := hS
  have hRa : (0 : ℝ) < R.a := by exact_mod_cast R.pa
  have hdsq : dsq y z = (r : ℝ) ^ 2 := by rw [← hr, ← dist_pt_sq]
  have hrpos : (0 : ℝ) < r := by
    rw [← hr]
    have := dist_pt_sq y z
    have hp : 0 < dist (pt y) (pt z) ^ 2 := by rw [this]; exact hyz
    exact lt_of_le_of_ne dist_nonneg (fun h0 => by rw [← h0] at hp; simp at hp)
  have hrQ : (0 : ℚ) < r := by exact_mod_cast hrpos
  have hk : (0 : ℚ) < r / R.a := div_pos hrQ R.pa
  refine ratSimTile_of_sq R _ 1 (r / R.a) hk ?_ ?_ ?_
  · show dist (pt x) (pt y) ^ 2 = _
    simp only [Equiv.Perm.coe_one, id_eq]
    rw [dist_pt_sq, R.hc]
    have key : dsq x y * sa2 = (r : ℝ) ^ 2 * g2 := by rw [← hdsq]; linarith
    have key2 : dsq x y * ((R.a : ℝ) ^ 2) = (r : ℝ) ^ 2 * (R.c : ℝ) ^ 2 := by
      apply mul_left_cancel₀ ha.ne'
      have : sa2 * (R.c : ℝ) ^ 2 = g2 * (R.a : ℝ) ^ 2 := h2
      nlinarith [key, this]
    push_cast
    field_simp
    linarith
  · show dist (pt y) (pt z) ^ 2 = _
    simp only [Equiv.Perm.coe_one, id_eq]
    rw [dist_pt_sq, R.ha, hdsq]
    push_cast; field_simp
  · show dist (pt z) (pt x) ^ 2 = _
    simp only [Equiv.Perm.coe_one, id_eq]
    rw [dist_pt_sq, R.hb]
    have key : dsq z x * sa2 = (r : ℝ) ^ 2 * sb2 := by
      have : dsq y z * sb2 = dsq z x * sa2 := e1
      rw [← this, hdsq]
    have key2 : dsq z x * ((R.a : ℝ) ^ 2) = (r : ℝ) ^ 2 * (R.b : ℝ) ^ 2 := by
      apply mul_left_cancel₀ ha.ne'
      nlinarith [key, h1]
    push_cast
    field_simp
    linarith

theorem rdsq_BC (P : Par) : dsq (L22_B P) (L22_C P) = (P.q*P.sa*P.sb) ^ 2 := by
  simp only [dsq, L22_B, L22_C]
  linear_combination (P.cb^2*P.q^2*P.sa^2*P.sb^2 + P.q^2*P.sa^2*P.sb^4) * P.hA + (P.q^2*P.sa^2*P.sb^2) * P.hB
theorem rdsq_FE (P : Par) : dsq (L22_F P) (L22_E P) = (P.ca*P.q*P.sa*P.sb + P.cb*P.q*P.sa^2) ^ 2 := by
  simp only [dsq, L22_F, L22_E]
  linear_combination (P.cb^2*P.q^2*P.sa^2*P.sb^2 + P.q^2*P.sa^2*P.sb^4 - P.q^2*P.sa^2*P.sb^2) * P.hA + (2*P.ca*P.cb*P.q^2*P.sa^3*P.sb + P.cb^2*P.q^2*P.sa^4 - P.q^2*P.sa^4*P.sb^2 + P.q^2*P.sa^2*P.sb^2) * P.hB
theorem rdsq_AD (P : Par) : dsq (L22_A P) (L22_D P) = (P.ca*P.q*P.sa*P.sb + P.cb*P.q*P.sa^2) ^ 2 := by
  simp only [dsq, L22_A, L22_D]
  linear_combination (P.cb^2*P.q^2*P.sa^2*P.sb^2 + P.q^2*P.sa^2*P.sb^4 - P.q^2*P.sa^2*P.sb^2) * P.hA + (2*P.ca*P.cb*P.q^2*P.sa^3*P.sb + P.cb^2*P.q^2*P.sa^4 - P.q^2*P.sa^4*P.sb^2 + P.q^2*P.sa^2*P.sb^2) * P.hB
theorem rdsq_CE (P : Par) : dsq (L22_C P) (L22_E P) = (P.q*P.sb^2) ^ 2 := by
  simp only [dsq, L22_C, L22_E]
  linear_combination (0) * P.hA + (0) * P.hB

end Erdos634.L95C.Strips
