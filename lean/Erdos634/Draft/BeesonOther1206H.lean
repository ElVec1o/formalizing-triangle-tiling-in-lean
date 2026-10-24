import Mathlib
import Erdos634.Draft.BeesonFan9Bridge
import Erdos634.Draft.RSBArea
import Erdos634.Draft.LaczFormalThm21Area
import Erdos634.Draft.BeesonFan9Wit31

/-!
# Beeson, Triangle tiling II (arXiv 1206.2230), Lemma 3: the isosceles tile `(pi/5, pi/5, 3pi/5)` cannot tile the isosceles
triangle with angles `(2pi/5, 2pi/5, pi/5)`, on a real `CongruentDissection`

NOTE, UNAUDITED.  Credit: Michael Beeson (arXiv 1206.2230, Lemma 3 and its printed proof); the side-chain layer is
Beeson-Rosu / `BeesonFan9`; Laczkovich, Zhang, Herdt, Rosu, Paliy.  Formalization debt, not progress on the /goal outcomes.

Statement tested first: Lemma 3 does not use the refuted TT-II statements (Lemma 11, Thm 1(iii), Main (ii), Cor 2); it is an
independent non-existence claim, and no tiling of that shape is known (nothing to contradict it among 44, 77, 99, 143, 189, 264).

Proof (as printed, repaired): with `phi = (1+sqrt 5)/2 = 2 cos(pi/5)` the tile sides are `s, s, phi s`, and the leg of the target
is `L` with `L^2 = N phi s^2` (area) and `L = p s + q phi s` (side = sum of tile edges).  Hence
`(p + q phi)^2 = N phi`, i.e. `p^2 + q^2 + (2pq + q^2 - N) phi = 0`, and `phi` is irrational, so `p = q = 0`, `N = 0`.

Printed slips (recorded in PRINTED_ISSUES.md): the printed proof writes `sin 3a / sin a = 3 - 4a` for `a = sin alpha`; it is
`3 - 4 a^2` (= phi).  The printed squared identity then drops terms; the conclusion `f = 0` and the contradiction survive in
the corrected computation, which in fact needs no field basis `{1,a,a^2,a^3}`, only irrationality of `sqrt 5`.
Labelling: tile/target angles are taken in any order (`TileAngles`, `TgtAngles`), reflections and any N allowed.
-/

open scoped Classical

namespace Erdos634.Draft.BeesonOther1206H

open Erdos634.Geometry Erdos634.BeesonMap22a Erdos634.Geometry.Dissection Erdos634.SideWall Erdos634.TilePlacement Erdos634.Placement
  Erdos634.OrientBridge Erdos634.ChainInstance Erdos634.BeesonFan3 Erdos634.BeesonFan6 Erdos634.Draft.BeesonFan
  Erdos634.Draft.BeesonFan9 Erdos634.Draft.TheoremPConditional Erdos634.Draft.LaczFormal

variable {N : ℕ}

/-! ### Part A: a side of the target is the sum of the lengths of the tile edges on it -/

theorem side_sum_gen (hN : 0 < N) (D : CongruentDissection N) (k : Fin 3) :
    ∃ (n : ℕ) (E : Fin n → Fin N × Fin 3),
      dist (D.target.pts k) (D.target.pts (k + 1)) = ∑ t : Fin n, elen D (E t) := by
  classical
  obtain ⟨n, E, P, hn0, hp0, hpn, hWE, hends, hτ, hsurj, hint, ⟨d, hd, hker⟩, hthird⟩ := side_chain_data hN D k
  have hpw : ∀ q : Fin (n + 1), wallFun D.target k (P q) = 0 := by
    intro q
    by_cases hq : q.val < n
    · have := hends ⟨q.val, hq⟩
      rcases this with ⟨h1, -⟩ | ⟨-, h1⟩
      · have e : (⟨q.val, hq⟩ : Fin n).castSucc = q := Fin.ext rfl
        rw [e] at h1; rw [← h1]; exact (hWE _).1
      · have e : (⟨q.val, hq⟩ : Fin n).castSucc = q := Fin.ext rfl
        rw [e] at h1; rw [← h1]; exact (hWE _).2
    · have hqn : q = Fin.last n := Fin.ext (by have := q.isLt; simp; omega)
      rw [hqn, hpn]
      have hk : k + 2 ≠ k + 1 := by
        have : ∀ k : Fin 3, k + 2 ≠ k + 1 := by decide
        exact this k
      rw [wallFun_pts, if_neg hk]
  have hlen : ∀ t : Fin n, elen D (E t) = dist (P t.castSucc) (P t.succ) := by
    intro t
    unfold elen
    rcases hends t with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
    · rw [h1, h2, dist_comm]
  let f : ℕ → ℝ := fun t => if h : t < n then dist (P ⟨t, by omega⟩) (P ⟨t + 1, by omega⟩) else 0
  let PP : ℕ → Plane := fun m => P ⟨min m n, by omega⟩
  have htel : ∀ m, m ≤ n → dist (PP 0) (PP m) = ∑ t ∈ Finset.range m, f t := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have hm' : m < n := hm
      rw [Finset.sum_range_succ, ← ih hm'.le]
      have hPm : PP m = P ⟨m, by omega⟩ := by simp only [PP]; congr 1; exact Fin.ext (by simp; omega)
      have hPm1 : PP (m + 1) = P ⟨m + 1, by omega⟩ := by simp only [PP]; congr 1; exact Fin.ext (by simp; omega)
      have hfm : f m = dist (PP m) (PP (m + 1)) := by simp only [f]; rw [dif_pos hm', hPm, hPm1]
      rw [hfm]
      rcases Nat.eq_zero_or_pos m with h0 | h0
      · subst h0; simp
      · have hP0 : PP 0 = P 0 := by simp only [PP]; congr 1
        have hs : Sbtw ℝ (PP 0) (PP m) (PP (m + 1)) := by
          rw [hP0, hPm, hPm1]
          exact sbtw_of_line (wallFun D.target k) d hker (hpw _) (hpw _) (hpw _)
            (hd (by show (0 : Fin (n+1)) < ⟨m, _⟩; exact Fin.mk_lt_mk.mpr h0 |> fun h => by simpa using h))
            (hd (by show (⟨m, _⟩ : Fin (n+1)) < ⟨m + 1, _⟩; exact Fin.mk_lt_mk.mpr (Nat.lt_succ_self m)))
        exact (hs.wbtw.dist_add_dist).symm
  refine ⟨n, E, ?_⟩
  have h1 := htel n le_rfl
  have hP0 : PP 0 = D.target.pts k := by rw [← hp0]; simp only [PP]; congr 1
  have hPn : PP n = D.target.pts (k + 1) := by
    rw [← hpn]; simp only [PP]; congr 1; exact Fin.ext (by simp)
  rw [hP0, hPn] at h1
  rw [h1, ← Fin.sum_univ_eq_sum_range (fun t => f t) n]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  rw [hlen t]; simp only [f]; rw [dif_pos t.isLt]; rfl

/-- If every tile edge has length `s` or `c`, a side of the target is `p s + q c` with `p, q` natural numbers. -/
theorem side_two_lengths (hN : 0 < N) (D : CongruentDissection N) (k : Fin 3) {s c : ℝ}
    (hcl : ∀ e : Fin N × Fin 3, elen D e = s ∨ elen D e = c) :
    ∃ p q : ℕ, dist (D.target.pts k) (D.target.pts (k + 1)) = p * s + q * c := by
  obtain ⟨n, E, hsum⟩ := side_sum_gen hN D k
  refine ⟨(Finset.univ.filter fun t : Fin n => elen D (E t) = s).card,
    (Finset.univ.filter fun t : Fin n => ¬ elen D (E t) = s).card, ?_⟩
  rw [hsum]
  have : ∀ t : Fin n, elen D (E t) = if elen D (E t) = s then s else c := by
    intro t
    by_cases h : elen D (E t) = s
    · simp [h]
    · rcases hcl (E t) with h' | h'
      · exact absurd h' h
      · simp [h, h']
  rw [Finset.sum_congr rfl (fun t _ => this t), Finset.sum_ite]
  simp [Finset.sum_const, nsmul_eq_mul]

/-! ### Part B: the arithmetic core -/

theorem phi_core (s L φ : ℝ) (p q N : ℕ) (hN : 0 < N) (hs : 0 < s) (hφ : φ = (1 + Real.sqrt 5) / 2)
    (hL : L = s * (p + q * φ)) (hA : L ^ 2 = N * s ^ 2 * φ) : False := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hφ2 : φ ^ 2 = φ + 1 := by rw [hφ]; nlinarith
  have hs2 : s ^ 2 ≠ 0 := by positivity
  have key : (p : ℝ) ^ 2 + q ^ 2 + (2 * p * q + q ^ 2 - N) * φ = 0 := by
    have : s ^ 2 * (((p : ℝ) + q * φ) ^ 2 - N * φ) = 0 := by rw [hL] at hA; nlinarith
    have h2 : ((p : ℝ) + q * φ) ^ 2 - N * φ = 0 := by
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h hs2
      · exact h
    nlinarith
  -- split in the basis 1, sqrt 5
  have hirr : Irrational (Real.sqrt 5) := by
    have : Irrational (Real.sqrt ((5 : ℕ) : ℝ)) := by
      rw [irrational_sqrt_natCast_iff]
      intro ⟨m, hm⟩
      have : m ≤ 2 := by nlinarith
      interval_cases m <;> omega
    simpa using this
  obtain ⟨Ai, hAi⟩ : ∃ Ai : ℤ, (Ai : ℝ) = 2 * ((p : ℝ) ^ 2 + q ^ 2) + (2 * p * q + q ^ 2 - N) :=
    ⟨2 * ((p : ℤ) ^ 2 + q ^ 2) + (2 * p * q + q ^ 2 - N), by push_cast; ring⟩
  obtain ⟨Bi, hBi⟩ : ∃ Bi : ℤ, (Bi : ℝ) = 2 * p * q + q ^ 2 - N :=
    ⟨2 * p * q + q ^ 2 - N, by push_cast; ring⟩
  have hAB : (Ai : ℝ) + Bi * Real.sqrt 5 = 0 := by
    rw [hAi, hBi]; rw [hφ] at key; nlinarith
  have hB0 : (Bi : ℝ) = 0 := by
    by_contra hB
    apply hirr
    have hBq : (Bi : ℚ) ≠ 0 := by intro h; apply hB; exact_mod_cast h
    refine ⟨-(Ai : ℚ) / Bi, ?_⟩
    push_cast
    have hBr : (Bi : ℝ) ≠ 0 := hB
    field_simp
    linarith
  have hA0 : (Ai : ℝ) = 0 := by rw [hB0] at hAB; linarith
  have hpq : (p : ℝ) ^ 2 + q ^ 2 = 0 := by
    rw [hAi] at hA0; rw [hBi] at hB0; nlinarith
  have hp0 : (p : ℝ) = 0 := by nlinarith [sq_nonneg (p : ℝ), sq_nonneg (q : ℝ)]
  have hq0 : (q : ℝ) = 0 := by nlinarith [sq_nonneg (p : ℝ), sq_nonneg (q : ℝ)]
  have : (N : ℝ) = 0 := by
    rw [hBi] at hB0; rw [hp0, hq0] at hB0; linarith
  have : (0 : ℝ) < N := by exact_mod_cast hN
  linarith

/-! ### Part C: the geometry -/

/-- `|det T| = (side opposite g+1)(side opposite g+2) sin(angle at g)` for every vertex `g`. -/
theorem abs_detTri_vertex_g' (T : Tri) (g : Fin 3) :
    |Erdos634.AreaDet.detTri T| = sideOpp T (g + 1) * sideOpp T (g + 2) * Real.sin (angleAt T g) := by
  have hab := Erdos634.Draft.LaczFormal.Thm21.abs_detTri_ab T
  have l1 := Erdos634.TriLawSin.sin_angleAt_mul_sideOpp T 1
  have l2 := Erdos634.TriLawSin.sin_angleAt_mul_sideOpp T 2
  have e1 : (1 : Fin 3) + 1 = 2 := rfl
  have e2 : (2 : Fin 3) + 1 = 0 := rfl
  rw [e1] at l1
  rw [e2] at l2
  fin_cases g
  · show |Erdos634.AreaDet.detTri T| = sideOpp T 1 * sideOpp T 2 * Real.sin (angleAt T 0)
    rw [hab]
    calc sideOpp T 0 * sideOpp T 1 * Real.sin (angleAt T 2)
        = sideOpp T 1 * (Real.sin (angleAt T 2) * sideOpp T 0) := by ring
      _ = sideOpp T 1 * (Real.sin (angleAt T 0) * sideOpp T 2) := by rw [l2]
      _ = _ := by ring
  · show |Erdos634.AreaDet.detTri T| = sideOpp T 2 * sideOpp T 0 * Real.sin (angleAt T 1)
    rw [hab]
    calc sideOpp T 0 * sideOpp T 1 * Real.sin (angleAt T 2)
        = sideOpp T 0 * (Real.sin (angleAt T 2) * sideOpp T 1) := by ring
      _ = sideOpp T 0 * (Real.sin (angleAt T 1) * sideOpp T 2) := by rw [l1]
      _ = _ := by ring
  · show |Erdos634.AreaDet.detTri T| = sideOpp T 0 * sideOpp T 1 * Real.sin (angleAt T 2)
    exact hab

theorem perm3_cases' : ∀ σ : Equiv.Perm (Fin 3),
    (σ 2 + 1 = σ 0 ∧ σ 2 + 2 = σ 1) ∨ (σ 2 + 1 = σ 1 ∧ σ 2 + 2 = σ 0) := by decide

theorem sin_pi_fifth_pos : 0 < Real.sin (Real.pi / 5) :=
  Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])

theorem sin_three_fifths : Real.sin (3 * Real.pi / 5) = 2 * Real.sin (Real.pi / 5) * Real.cos (Real.pi / 5) := by
  rw [show 3 * Real.pi / 5 = Real.pi - 2 * (Real.pi / 5) by ring, Real.sin_pi_sub, Real.sin_two_mul]

theorem sin_two_fifths : Real.sin (2 * Real.pi / 5) = 2 * Real.sin (Real.pi / 5) * Real.cos (Real.pi / 5) := by
  rw [show 2 * Real.pi / 5 = 2 * (Real.pi / 5) by ring, Real.sin_two_mul]

/-- **Beeson TT-II (1206.2230) Lemma 3.**  No `N`-tiling (`N > 0`) of a triangle with angles `2pi/5, 2pi/5, pi/5` by a
triangle with angles `pi/5, pi/5, 3pi/5` (angles in any order). -/
theorem tt2_lemma3 (hN : 0 < N) (D : CongruentDissection N)
    (hm : TileAngles D (Real.pi / 5) (Real.pi / 5) (3 * Real.pi / 5))
    (ht : TgtAngles D (2 * Real.pi / 5) (2 * Real.pi / 5) (Real.pi / 5)) : False := by
  obtain ⟨σ, hm0, hm1, hm2⟩ := hm
  obtain ⟨τ, ht0, ht1, ht2⟩ := ht
  have hs5 := sin_pi_fifth_pos
  have hc5 : Real.cos (Real.pi / 5) = (1 + Real.sqrt 5) / 4 := Real.cos_pi_div_five
  set φ : ℝ := (1 + Real.sqrt 5) / 2 with hφ
  have h2c : 2 * Real.cos (Real.pi / 5) = φ := by rw [hc5, hφ]; ring
  -- model: sides s, s, phi s
  have lsM := Erdos634.Draft.RSBArea.law_sines D.model
  have hMs : D.model.oppLen (σ 0) = D.model.oppLen (σ 1) := by
    have h := lsM (σ 0) (σ 1)
    unfold Tri.angleAt at *
    have h' : D.model.oppLen (σ 0) * Real.sin (Real.pi / 5) = D.model.oppLen (σ 1) * Real.sin (Real.pi / 5) := by
      rw [← hm0, ← hm1] at *; simpa [Tri.angleAt] using h
    exact mul_right_cancel₀ hs5.ne' h'
  obtain ⟨s, hs⟩ : ∃ s, s = D.model.oppLen (σ 0) := ⟨_, rfl⟩
  have hspos : 0 < s := by rw [hs]; exact Tri.oppLen_pos _ _
  have hMc : D.model.oppLen (σ 2) = φ * s := by
    have h := lsM (σ 2) (σ 0)
    have h' : D.model.oppLen (σ 2) * Real.sin (Real.pi / 5) = s * Real.sin (3 * Real.pi / 5) := by
      have e1 : D.model.angleAt (σ 0) = Real.pi / 5 := hm0
      have e2 : D.model.angleAt (σ 2) = 3 * Real.pi / 5 := hm2
      rw [e1, e2] at h; rw [hs]; exact h
    rw [sin_three_fifths] at h'
    apply mul_right_cancel₀ hs5.ne'
    rw [h', ← h2c]; ring
  have hcl : ∀ e : Fin N × Fin 3, elen D e = s ∨ elen D e = φ * s := by
    intro e
    have hj : ∀ j : Fin 3, D.model.oppLen j = s ∨ D.model.oppLen j = φ * s := by
      intro j
      obtain ⟨m, rfl⟩ := σ.surjective j
      fin_cases m
      · exact Or.inl hs.symm
      · exact Or.inl (hMs.symm.trans hs.symm)
      · exact Or.inr hMc
    have e0 : D.model.oppLen 0 = dist (D.model.pts 1) (D.model.pts 2) := by
      unfold Tri.oppLen; rfl
    have e1 : D.model.oppLen 1 = dist (D.model.pts 0) (D.model.pts 2) := by
      unfold Tri.oppLen; rw [dist_comm]; rfl
    have e2 : D.model.oppLen 2 = dist (D.model.pts 0) (D.model.pts 1) := by
      unfold Tri.oppLen; rfl
    rcases elen_cases D e with h | h | h
    · rw [h, ← e0]; exact hj 0
    · rw [h, ← e1]; exact hj 1
    · rw [h, ← e2]; exact hj 2
  -- target: legs L
  have lsT := Erdos634.Draft.RSBArea.law_sines D.target
  have hTL : D.target.oppLen (τ 0) = D.target.oppLen (τ 1) := by
    have h := lsT (τ 0) (τ 1)
    have e1 : D.target.angleAt (τ 0) = 2 * Real.pi / 5 := ht0
    have e2 : D.target.angleAt (τ 1) = 2 * Real.pi / 5 := ht1
    rw [e1, e2] at h
    have hpos : 0 < Real.sin (2 * Real.pi / 5) := by
      rw [sin_two_fifths]; have : 0 < Real.cos (Real.pi / 5) := by rw [hc5]; positivity
      positivity
    exact mul_right_cancel₀ hpos.ne' h
  obtain ⟨L, hL⟩ : ∃ L, L = D.target.oppLen (τ 0) := ⟨_, rfl⟩
  -- area
  have hdet := D.abs_detTri_target
  have hT := abs_detTri_vertex_g' D.target (τ 2)
  have hM := abs_detTri_vertex_g' D.model (σ 2)
  have hso : ∀ (T : Tri) (j : Fin 3), sideOpp T j = T.oppLen j := fun T j => rfl
  have hTa : D.target.oppLen (τ 2 + 1) * D.target.oppLen (τ 2 + 2) = L ^ 2 := by
    rcases perm3_cases' τ with ⟨a, b⟩ | ⟨a, b⟩
    · rw [a, b, hL, hTL]; ring
    · rw [a, b, hL, hTL]; ring
  have hMa : D.model.oppLen (σ 2 + 1) * D.model.oppLen (σ 2 + 2) = s ^ 2 := by
    rcases perm3_cases' σ with ⟨a, b⟩ | ⟨a, b⟩
    · rw [a, b, hs, hMs]; ring
    · rw [a, b, hs, hMs]; ring
  have hT2 : |Erdos634.AreaDet.detTri D.target| = L ^ 2 * Real.sin (Real.pi / 5) := by
    rw [hT, hso, hso, hTa]
    have : angleAt D.target (τ 2) = Real.pi / 5 := ht2
    rw [this]
  have hM2 : |Erdos634.AreaDet.detTri D.model| = s ^ 2 * Real.sin (3 * Real.pi / 5) := by
    rw [hM, hso, hso, hMa]
    have : angleAt D.model (σ 2) = 3 * Real.pi / 5 := hm2
    rw [this]
  rw [hT2, hM2, sin_three_fifths] at hdet
  have hA : L ^ 2 = N * s ^ 2 * φ := by
    apply mul_right_cancel₀ hs5.ne'
    rw [hdet, ← h2c]; ring
  -- side
  obtain ⟨p, q, hside⟩ := side_two_lengths hN D (τ 0 + 1) hcl
  have hLside : dist (D.target.pts (τ 0 + 1)) (D.target.pts (τ 0 + 1 + 1)) = L := by
    have : τ 0 + 1 + 1 = τ 0 + 2 := by rw [add_assoc]; rfl
    rw [this, hL]; unfold Tri.oppLen; rfl
  have hLe : L = s * (p + q * φ) := by rw [← hLside, hside]; ring
  exact phi_core s L φ p q N hN hspos hφ hLe hA

#print axioms tt2_lemma3


/-! ### Lemma 4 (arithmetic core) -/

/-- **TT-II Lemma 4, arithmetic core.**  `alpha < beta < gamma = 2pi/5`, `alpha + beta + gamma = pi`, vertex counts
`P alpha + Q beta + R gamma = pi` with `P + Q + R >= 5` (printed Lemma 21): impossible.  NOTE: the hypothesis
`P + Q + R >= 5` is the conclusion of printed Lemma 21, which has a gap (see `BeesonOther1206D.l21`: it needs the vertex
multiset hypotheses of `l21`); this lemma does not derive it from a dissection. -/
theorem tt2_l4 (α β γ : ℝ) (P Q R : ℕ) (hαβ : α < β) (hβγ : β < γ) (hγ : γ = 2 * Real.pi / 5)
    (hα : 0 < α) (hs : α + β + γ = Real.pi) (hv : P * α + Q * β + R * γ = Real.pi) (h5 : 5 ≤ P + Q + R) : False := by
  have hpi := Real.pi_pos
  have hα1 : Real.pi / 5 < α := by linarith
  have hβ1 : 3 * Real.pi / 10 < β := by linarith
  have hP0 : (0 : ℝ) ≤ P := Nat.cast_nonneg P
  have hQ0 : (0 : ℝ) ≤ Q := Nat.cast_nonneg Q
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  have hβ0 : 0 < β := by linarith
  have hγ0 : 0 < γ := by linarith
  have hP : P ≤ 4 := by
    by_contra h
    have h' : (5 : ℝ) ≤ P := by exact_mod_cast (by omega : 5 ≤ P)
    nlinarith [mul_nonneg (sub_nonneg.2 h') hα.le, mul_nonneg hQ0 hβ0.le, mul_nonneg hR0 hγ0.le]
  have hQ : Q ≤ 3 := by
    by_contra h
    have h' : (4 : ℝ) ≤ Q := by exact_mod_cast (by omega : 4 ≤ Q)
    nlinarith [mul_nonneg (sub_nonneg.2 h') hβ0.le, mul_nonneg hP0 hα.le, mul_nonneg hR0 hγ0.le]
  have hR : R ≤ 2 := by
    by_contra h
    have h' : (3 : ℝ) ≤ R := by exact_mod_cast (by omega : 3 ≤ R)
    nlinarith [mul_nonneg (sub_nonneg.2 h') hγ0.le, mul_nonneg hP0 hα.le, mul_nonneg hQ0 hβ0.le]
  interval_cases P <;> interval_cases Q <;> interval_cases R <;> first | omega | (push_cast at hv; linarith)

#print axioms tt2_l4


/-! ### The area equation with the `d`-matrix rows (common input of TT-II Lemmas 5, 6, 12, 18, 19) -/

theorem fin3_ids : ∀ k : Fin 3, k + 1 + 1 = k + 2 ∧ k + 1 + 2 = k + 2 + 1 ∧ k + 2 + 1 = k ∧ k + 2 + 2 = k + 1 := by decide

/-- **The area equation of a scalene tile on a real dissection** (printed form `N a b c = U V sin theta` after the law of sines):
with `a < b < c` the model sides, `gamma` its angle at vertex `2` (opposite `c`), `U = p a + q b + r c` and
`V = m a + n b + l c` the two sides of the target at vertex `k` (the rows of the `d` matrix),
`N * (a * b * sin gamma) = U * V * sin (angle of the target at k)`. -/
theorem tt2_area_dmatrix (hN : 0 < N) (D : CongruentDissection N) (k : Fin 3)
    (hab : dist (D.model.pts 1) (D.model.pts 2) < dist (D.model.pts 0) (D.model.pts 2))
    (hbc : dist (D.model.pts 0) (D.model.pts 2) < dist (D.model.pts 0) (D.model.pts 1)) :
    ∃ p q r m n l : ℕ,
      dist (D.target.pts k) (D.target.pts (k + 1)) =
        p * dist (D.model.pts 1) (D.model.pts 2) + q * dist (D.model.pts 0) (D.model.pts 2) + r * dist (D.model.pts 0) (D.model.pts 1) ∧
      dist (D.target.pts (k + 2)) (D.target.pts (k + 2 + 1)) =
        m * dist (D.model.pts 1) (D.model.pts 2) + n * dist (D.model.pts 0) (D.model.pts 2) + l * dist (D.model.pts 0) (D.model.pts 1) ∧
      (N : ℝ) * (dist (D.model.pts 1) (D.model.pts 2) * dist (D.model.pts 0) (D.model.pts 2) *
          Real.sin (D.model.angleAt 2)) =
        (dist (D.target.pts k) (D.target.pts (k + 1)) * dist (D.target.pts (k + 2)) (D.target.pts (k + 2 + 1))) *
          Real.sin (D.target.angleAt k) := by
  obtain ⟨-, -, p, q, r, -, -, -, hU, -⟩ := side_counts hN D k hab hbc
  obtain ⟨-, -, m, n, l, -, -, -, hV, -⟩ := side_counts hN D (k + 2) hab hbc
  refine ⟨p, q, r, m, n, l, hU, hV, ?_⟩
  have hdet := D.abs_detTri_target
  have hT := abs_detTri_vertex_g' D.target k
  have hM := abs_detTri_vertex_g' D.model 2
  obtain ⟨i1, i2, i3, i4⟩ := fin3_ids k
  have hT' : |Erdos634.AreaDet.detTri D.target| =
      dist (D.target.pts (k + 2)) (D.target.pts (k + 2 + 1)) * dist (D.target.pts k) (D.target.pts (k + 1)) *
        Real.sin (D.target.angleAt k) := by
    rw [hT]
    unfold sideOpp
    rw [i1, i2, i3, i4]
    rfl
  have hM' : |Erdos634.AreaDet.detTri D.model| =
      dist (D.model.pts 1) (D.model.pts 2) * dist (D.model.pts 0) (D.model.pts 2) * Real.sin (D.model.angleAt 2) := by
    rw [Erdos634.Draft.LaczFormal.Thm21.abs_detTri_ab]
    unfold sideOpp
    show dist (D.model.pts 1) (D.model.pts 2) * dist (D.model.pts 2) (D.model.pts 0) * _ = _
    rw [dist_comm (D.model.pts 2) (D.model.pts 0)]
    rfl
  rw [hT', hM'] at hdet
  linarith

#print axioms tt2_area_dmatrix


/-- Non-vacuity of `tt2_area_dmatrix`: its hypotheses (`a < b < c` model sides) hold on the real 143-tiling, at every vertex. -/
theorem tt2_area_dmatrix_on_143 :
    ∃ D : CongruentDissection 143, ∀ k : Fin 3, ∃ p q r m n l : ℕ,
      (143 : ℝ) * (dist (D.model.pts 1) (D.model.pts 2) * dist (D.model.pts 0) (D.model.pts 2) *
          Real.sin (D.model.angleAt 2)) =
        ((p * dist (D.model.pts 1) (D.model.pts 2) + q * dist (D.model.pts 0) (D.model.pts 2) + r * dist (D.model.pts 0) (D.model.pts 1)) *
          (m * dist (D.model.pts 1) (D.model.pts 2) + n * dist (D.model.pts 0) (D.model.pts 2) + l * dist (D.model.pts 0) (D.model.pts 1))) *
          Real.sin (D.target.angleAt k) := by
  obtain ⟨D, -, -, -, hab, hbc, -⟩ := Erdos634.Draft.BeesonFan9.lemma31_hyps_witness
  refine ⟨D, fun k => ?_⟩
  obtain ⟨p, q, r, m, n, l, hU, hV, h⟩ := tt2_area_dmatrix (by norm_num) D k hab hbc
  exact ⟨p, q, r, m, n, l, by rw [← hU, ← hV]; exact_mod_cast h⟩

#print axioms tt2_area_dmatrix_on_143

/-! ### Statements NOT proved here (Prop definitions only; sublemmas listed in PROGRESS_LARGE1.md)

These are the printed statements of TT-II Lemmas 5, 6, 19, 20 in the project's vocabulary.  No proof is claimed; they are
definitions, not theorems, and nothing downstream uses them. -/

/-- TT-II Lemma 5 (printed): tile `(pi/11, 3pi/11, 7pi/11)`; if the target angles are not `(2a,4a,5a)`, the target is similar to the tile. -/
def TT2_L5 : Prop :=
  ∀ (N : ℕ) (D : CongruentDissection N), 0 < N → TileAngles D (Real.pi / 11) (3 * Real.pi / 11) (7 * Real.pi / 11) →
    ¬ TgtAngles D (2 * Real.pi / 11) (4 * Real.pi / 11) (5 * Real.pi / 11) → SimilarTM D

/-- TT-II Lemma 6 (printed): tile `(pi/14, 4pi/14, 9pi/14)`; if some target angle is `gamma` or `gamma + alpha`, the target is similar. -/
def TT2_L6 : Prop :=
  ∀ (N : ℕ) (D : CongruentDissection N), 0 < N → TileAngles D (Real.pi / 14) (4 * Real.pi / 14) (9 * Real.pi / 14) →
    (∃ k, D.target.angleAt k = 9 * Real.pi / 14 ∨ D.target.angleAt k = 10 * Real.pi / 14) → SimilarTM D

/-- TT-II Lemma 19 (printed): `3a + 2b = pi`, target angles `(2a, b, a + b)`... printed as "angles 2a and b, not isosceles",
`sin(a/2)` irrational: no `N`-tiling for any `N`. (The target's third angle is `pi - 2a - b`.) -/
def TT2_L19 : Prop :=
  ∀ (α β : ℝ) (N : ℕ) (D : CongruentDissection N), 0 < N → 0 < α → 0 < β → 3 * α + 2 * β = Real.pi →
    TileAngles D α β (Real.pi - α - β) → TgtAngles D (2 * α) β (Real.pi - 2 * α - β) →
    (2 * α ≠ β ∧ 2 * α ≠ Real.pi - 2 * α - β ∧ β ≠ Real.pi - 2 * α - β) →
    Irrational (Real.sin (α / 2)) → False

/-- TT-II Lemma 20 (printed): `alpha` a rational multiple of pi, `3a + 2b = pi`, target `(b, 2a, a + b)`:
then `alpha = 2pi/7` or `2pi/9`. -/
def TT2_L20 : Prop :=
  ∀ (α β : ℝ) (N : ℕ) (D : CongruentDissection N), 0 < N → 0 < α → 0 < β → 3 * α + 2 * β = Real.pi →
    (∃ q : ℚ, α = q * Real.pi) → TileAngles D α β (Real.pi - α - β) → TgtAngles D β (2 * α) (α + β) →
    α = 2 * Real.pi / 7 ∨ α = 2 * Real.pi / 9

end Erdos634.Draft.BeesonOther1206H
