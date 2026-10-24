import Mathlib
import Erdos634.Draft.BeesonFan4Code
import Erdos634.Draft.BeesonFan3L19

/-!
# VertexFan 4, part 2: Beeson (1206.2229 v4) Lemma 21 (per-tile edge codes) and Theorem 3 on a real `CongruentDissection`, with no data hypothesis

NOTE, UNAUDITED.  Credit: Michael Beeson (arXiv 1206.2229 v4, Lemmas 19-23, Theorem 3), Beeson-Rosu, Zhang, Laczkovich, Paliy.
Formalization debt, not progress on the /goal outcomes.

Printed Lemma 21: for a tile with edges `a, b, c` traversed counterclockwise the direction codes are `(n, n+1, n+3)` (or `(n, n-1, n-3)` if
reflected), all with the same `eps`; hence `Phi1(t) = (-1)^eps (a+b+c)`, `Phi2(t) = (-1)^(n+eps) (a-b-c)`.

* `tile_vals`: for a tile `T` whose three vertex angles are `alpha, beta, pi-alpha-beta` in some order `sigma` (edge opposite the vertex with
  angle `alpha` has length `L 0`, etc.) and any direction code `c` with the coset property `hc` of `mkCode`: the tile values of Lemma 21.  Proof: the
  turn lemmas (`Tri.leftUnit_turn_of_pos/neg`) shift the code by `2, -3, 1` at the vertices `alpha, beta, gamma` (so `eps` is constant and the
  parity of `n` flips exactly at the two non-`alpha` vertices); both orientations (`det > 0` and `det < 0`) and all six vertex orders are one
  argument (`chi (sigma 1) = chi (sigma 0) chi (sigma 2)`), not twelve cases.  This is the statement of Lemma 21 *as used*: the printed
  statement fixes `n` along the edge `a`; here only the sign pattern `sg(n_k+eps) = nu * (+1 on a, -1 on b, c)` is needed and proved.
* `theorem3_free`: **printed Theorem 3** for a real `CongruentDissection N` whose model angles `0, 1` are `alpha, beta` with
  `3 alpha + 2 beta = pi`, `delta = alpha + beta`, and `Inj delta` (the printed `delta/pi` irrationality): there is a `DirCode` (the direction coding
  of Lemma 19 / Definition 6 with the base direction a side of the target) and integers `M1, M2` with `|Mi| <= N`, `Mi = N (mod 2)`,
  `Phi1(dABC) = M1 (a+b+c)`, `Phi2(dABC) = M2 (a-b-c)`.  It supersedes `BeesonMap29a.theorem3_of_data` (whose `Lemma21Data` hypothesis
  is only for counter-clockwise tiles and is not needed).
-/

open Erdos634.Geometry Erdos634.Draft.BeesonMap29a Erdos634.BeesonCol6 Erdos634.Draft.BeesonMap18h Erdos634.BeesonMap22a

namespace Erdos634.BeesonFan4

def chi : Fin 3 → ℤ := ![1, -1, -1]
def tshift : Fin 3 → ℤ := ![2, -3, 1]

theorem chi_sq : ∀ l : Fin 3, chi l * chi l = 1 := by decide
theorem chi_cases (l : Fin 3) : chi l = 1 ∨ chi l = -1 := by fin_cases l <;> simp [chi]
theorem chi_perm : ∀ σ : Equiv.Perm (Fin 3), chi (σ 1) = chi (σ 0) * chi (σ 2) := by decide

theorem sg_add_mul (x m : ℤ) : sg (x + m) = sg x * sg m := by
  unfold sg
  by_cases hx : Even x <;> by_cases hm : Even m <;> simp [Int.even_add, hx, hm]

theorem sg_mod2 (ε : ℤ) : sg (ε % 2) = sg ε := by
  unfold sg
  have : (ε % 2) % 2 = ε % 2 := by omega
  simp [Int.even_iff, this]

theorem sg_add_mod2 (n ε : ℤ) : sg (n + ε % 2) = sg (n + ε) := by
  rw [sg_add_mul, sg_mod2, ← sg_add_mul]

theorem sg_tshift (l : Fin 3) : sg (tshift l) = chi l := by
  fin_cases l <;> simp [tshift, chi, sg] <;> first | done | exact ⟨1, by norm_num⟩

/-- the exterior angles `pi - alpha = 2 delta`, `pi - beta = -3 delta (mod 2 pi)`, `pi - gamma = delta`. -/
theorem turn_eq {α β δ : ℝ} (hrel : 3 * α + 2 * β = Real.pi) (hδ : δ = α + β) (l : Fin 3) (θ : ℝ)
    (hθ : θ = ![α, β, Real.pi - α - β] l) :
    ((Real.pi - θ : ℝ) : Real.Angle) = tshift l • ((δ : ℝ) : Real.Angle) := by
  rw [← Real.Angle.coe_zsmul, Real.Angle.angle_eq_iff_two_pi_dvd_sub]
  fin_cases l
  · refine ⟨0, ?_⟩
    simp [tshift] at hθ ⊢
    subst hθ; subst hδ; linarith
  · refine ⟨1, ?_⟩
    simp [tshift] at hθ ⊢
    subst hθ; subst hδ; linarith
  · refine ⟨0, ?_⟩
    simp [tshift] at hθ ⊢
    subst hθ; subst hδ; linarith

theorem tile_vals {α β δ : ℝ} (hrel : 3 * α + 2 * β = Real.pi) (hδ : δ = α + β) (c : DirCode) (b0 : Real.Angle)
    (hc : ∀ (u : Dir) (n ε : ℤ),
      u.angle - b0 = n • ((δ : ℝ) : Real.Angle) + ε • ((Real.pi : ℝ) : Real.Angle) → c.n u = n ∧ c.e u = ε % 2)
    (T : Erdos634.Geometry.Tri) (L : Fin 3 → ℝ) (σ : Equiv.Perm (Fin 3))
    (hσ : ∀ k, T.angleAt k = ![α, β, Real.pi - α - β] (σ k) ∧ T.oppLen k = L (σ k))
    (hrep : ∃ n ε : ℤ, (T.leftUnit 0).angle - b0
      = n • ((δ : ℝ) : Real.Angle) + ε • ((Real.pi : ℝ) : Real.Angle)) :
    ∃ n ε : ℤ, T.flux c.Phi1 = (sg ε : ℝ) * (L 0 + L 1 + L 2) ∧
      T.flux c.Phi2 = (sg (n + ε) : ℝ) * (L 0 - L 1 - L 2) := by
  obtain ⟨n0, ε0, h0⟩ := hrep
  have step : ∀ (k : Fin 3) (n : ℤ),
      (T.leftUnit k).angle - b0 = n • ((δ : ℝ) : Real.Angle) + ε0 • ((Real.pi : ℝ) : Real.Angle) →
      ∃ n' : ℤ, (T.leftUnit (k + 1)).angle - b0
          = n' • ((δ : ℝ) : Real.Angle) + ε0 • ((Real.pi : ℝ) : Real.Angle) ∧
        sg n' = sg n * chi (σ (k + 1)) := by
    intro k n hk
    have hturn := turn_eq hrel hδ (σ (k + 1)) (T.angleAt (k + 1)) (by rw [(hσ (k + 1)).1])
    rcases T.det_pos_or_neg with hp | hn
    · refine ⟨n + tshift (σ (k + 1)), ?_, ?_⟩
      · rw [T.leftUnit_turn_of_pos hp k, hturn, add_sub_right_comm, hk, add_smul]; abel
      · rw [sg_add_mul, sg_tshift]
    · have e := eq_sub_of_add_eq (T.leftUnit_turn_of_neg hn k).symm
      refine ⟨n - tshift (σ (k + 1)), ?_, ?_⟩
      · rw [e, hturn, sub_right_comm, hk, sub_smul]; abel
      · rw [sub_eq_add_neg, sg_add_mul, sg_neg, sg_tshift]
  obtain ⟨n1, h1, s1⟩ := step 0 n0 h0
  have h1' : (T.leftUnit 1).angle - b0
      = n1 • ((δ : ℝ) : Real.Angle) + ε0 • ((Real.pi : ℝ) : Real.Angle) := h1
  have s1' : sg n1 = sg n0 * chi (σ 1) := s1
  obtain ⟨n2, h2, s2⟩ := step 1 n1 h1'
  have h2' : (T.leftUnit 2).angle - b0
      = n2 • ((δ : ℝ) : Real.Angle) + ε0 • ((Real.pi : ℝ) : Real.Angle) := h2
  have s2' : sg n2 = sg n1 * chi (σ 2) := s2
  have hΦ : ∀ (u : Dir) (n : ℤ),
      u.angle - b0 = n • ((δ : ℝ) : Real.Angle) + ε0 • ((Real.pi : ℝ) : Real.Angle) →
      c.Phi1 u = (sg ε0 : ℝ) ∧ c.Phi2 u = ((sg n * sg ε0 : ℤ) : ℝ) := by
    intro u n h
    obtain ⟨hn, he⟩ := hc u n ε0 h
    constructor
    · simp [DirCode.Phi1, phi1, he, sg_mod2]
    · simp [DirCode.Phi2, phi2, hn, he, sg_add_mod2, sg_add_mul, sg_mod2]
  obtain ⟨a0, b0'⟩ := hΦ _ n0 h0
  obtain ⟨a1, b1⟩ := hΦ _ n1 h1'
  obtain ⟨a2, b2⟩ := hΦ _ n2 h2'
  have hflux : ∀ f : Dir → ℝ, T.flux f
      = L (σ 2) * f (T.leftUnit 0) + L (σ 0) * f (T.leftUnit 1) + L (σ 1) * f (T.leftUnit 2) := by
    intro f
    have e0 := (hσ 0).2
    have e1 := (hσ 1).2
    have e2 := (hσ 2).2
    unfold Tri.oppLen at e0 e1 e2
    unfold Tri.flux
    rw [Fin.sum_univ_three]
    simp only [show (0 : Fin 3) + 1 = 1 from rfl, show (1 : Fin 3) + 1 = 2 from rfl,
      show (2 : Fin 3) + 1 = 0 from rfl, show (0 : Fin 3) + 2 = 2 from rfl,
      show (1 : Fin 3) + 2 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl, smul_eq_mul] at e0 e1 e2 ⊢
    rw [e0, e1, e2]
  have hperm : ∀ F : Fin 3 → ℝ, F (σ 0) + F (σ 1) + F (σ 2) = F 0 + F 1 + F 2 := by
    intro F
    have := Equiv.sum_comp σ F
    simpa [Fin.sum_univ_three] using this
  -- the sign
  set x0 : ℤ := sg n0 * sg ε0 with hx0
  have hx1 : (sg n1 * sg ε0 : ℤ) = x0 * chi (σ 1) := by rw [s1', hx0]; ring
  have hx2 : (sg n2 * sg ε0 : ℤ) = x0 * chi (σ 1) * chi (σ 2) := by rw [s2', s1', hx0]; ring
  have hν : ∃ n : ℤ, sg (n + ε0) = x0 * chi (σ 2) := by
    have h1 : x0 * chi (σ 2) = 1 ∨ x0 * chi (σ 2) = -1 := by
      rcases sg_cases n0 with p | p <;> rcases sg_cases ε0 with q | q <;> rcases chi_cases (σ 2) with r | r <;>
        simp [hx0, p, q, r]
    have h2 := sg_cases ε0
    by_cases hh : x0 * chi (σ 2) = sg ε0
    · exact ⟨0, by simp [hh]⟩
    · refine ⟨1, ?_⟩
      rw [add_comm, sg_add_one]
      omega
  obtain ⟨n, hn⟩ := hν
  refine ⟨n, ε0, ?_, ?_⟩
  · rw [hflux, a0, a1, a2]
    have := hperm (fun _ => (1 : ℝ))
    have h3 := hperm L
    simp only at this
    linear_combination (sg ε0 : ℝ) * h3
  · rw [hflux, b0', b1, b2, hx1, hx2, hn]
    have hF := hperm (fun m => L m * (chi m : ℝ))
    have e0 : (chi 0 : ℝ) = 1 := by simp [chi]
    have e1 : (chi 1 : ℝ) = -1 := by simp [chi]
    have e2 : (chi 2 : ℝ) = -1 := by simp [chi]
    simp only [e0, e1, e2] at hF
    have hc1 : (chi (σ 1) : ℝ) = (chi (σ 0) : ℝ) * (chi (σ 2) : ℝ) := by exact_mod_cast chi_perm σ
    have hsq : (chi (σ 2) : ℝ) ^ 2 = 1 := by
      have := chi_sq (σ 2)
      have h' : ((chi (σ 2) * chi (σ 2) : ℤ) : ℝ) = 1 := by exact_mod_cast this
      push_cast at h'; nlinarith
    push_cast
    linear_combination (x0 : ℝ) * (chi (σ 2) : ℝ) * hF + (-(L (σ 2) * (x0 : ℝ))) * hsq
      + (L (σ 0) * (x0 : ℝ)) * hc1

/-- **Printed Theorem 3 on a real congruent dissection, no Lemma-21 data hypothesis.** -/
theorem theorem3_free {N : ℕ} (D : CongruentDissection N) {α β δ : ℝ} (hrel : 3 * α + 2 * β = Real.pi)
    (hδ : δ = α + β) (hm0 : mA D 0 = α) (hm1 : mA D 1 = β) (hinj : Inj δ) :
    ∃ c : DirCode, ∃ M1 M2 : ℤ, |M1| ≤ N ∧ |M2| ≤ N ∧ (2 : ℤ) ∣ M1 - N ∧ (2 : ℤ) ∣ M2 - N ∧
      D.target.flux c.Phi1 = M1 * (D.model.oppLen 0 + D.model.oppLen 1 + D.model.oppLen 2) ∧
      D.target.flux c.Phi2 = M2 * (D.model.oppLen 0 - D.model.oppLen 1 - D.model.oppLen 2) := by
  have hsum := mA_sum D
  have hm2 : mA D 2 = Real.pi - α - β := by linarith
  have hang : ∀ m, D.model.angleAt m = ![α, β, Real.pi - α - β] m := by
    intro m
    fin_cases m
    · exact hm0
    · exact hm1
    · exact hm2
  have hang' : ∀ m, D.model.angleAt m = α ∨ D.model.angleAt m = β ∨ D.model.angleAt m = Real.pi - α - β := by
    intro m
    rw [hang m]
    fin_cases m <;> simp
  let b0 : Real.Angle := (D.target.leftUnit 0).angle
  refine ⟨mkCode b0 δ hinj, ?_⟩
  apply theorem3 D (mkCode b0 δ hinj)
  intro i
  obtain ⟨σ, hσ⟩ := (D.tiles_congruent i).exists_perm
  refine tile_vals hrel hδ (mkCode b0 δ hinj) b0 (fun u n ε h => mkCode_spec hinj h) (D.tile i) D.model.oppLen σ
    (fun k => ⟨(hσ k).1.trans (hang _), (hσ k).2⟩) ?_
  obtain ⟨n, ε, h⟩ := Erdos634.BeesonFan3.lemma19_target D hrel hδ hang' 0 i 0
  exact ⟨-n, -ε, by rw [← neg_sub, h]; simp only [neg_add_rev, neg_smul]; abel⟩

end Erdos634.BeesonFan4

#print axioms Erdos634.BeesonFan4.tile_vals
#print axioms Erdos634.BeesonFan4.theorem3_free
