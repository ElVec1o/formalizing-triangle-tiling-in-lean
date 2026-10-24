import Mathlib
import Erdos634.Draft.LaczFormal1990U
import Erdos634.Draft.LaczFormal1990Z3
import Erdos634.Draft.LaczFormal2B6H

/-!
# DCG 48 (2012), Theorem 3.6, the case `(pi/6, pi/6, 2pi/3)`: no rectangle is tiled by congruent copies

NOTE, UNAUDITED.  Credit: Miklos Laczkovich (DCG 48 (2012), proof of Theorem 3.6, p.342-343), Beeson-Zhang.
`chain_false'`: a chain of tile edges along the bottom side of a rectangle, none of which has its apex at an obtuse model vertex
(vertex 2), cannot exist (the first tile is acute at the corner so obtuse at its far end, two obtuse angles meet at a junction
and overlap, `L1990M.junction_overlap`; the last tile cannot be obtuse at the far corner).  This generalises `L1990U.chain_c_false`
(which needs all edges of apex type 1).  `no_rect_pi6_pi6_2pi3`: with model angles `(pi/6, pi/6, 2pi/3)` at vertices `0,1,2`,
the side lengths are `k, k, sqrt 3 k`; the area equation `(Q + P sqrt 3)(S + R sqrt 3) = c sqrt 3` forces `P R = 0`, i.e. one of the
two sides of the rectangle has no edge of length `sqrt 3 k` on it, contradicting `chain_false'` (applied to the rectangle or to its
coordinate swap).  The printed area constant `t sqrt 3 / 2` is not used (any rational constant works).
-/

open Erdos634.Geometry Erdos634.TilePlacement Erdos634.Laczkovich.L1990N Erdos634.Laczkovich.L1990M
  Erdos634.RegionDissection Erdos634.Laczkovich.L1990S Erdos634.Laczkovich.L1990U Erdos634.Laczkovich.L1990Q
  Erdos634.TriLawSin MeasureTheory

namespace Erdos634.Laczkovich.L2B6I

theorem base_obtuse {N : ℕ} (C : CongruentRegionDissection N) {e : BE N} {R : RegionDissection N}
    (hok : e.Ok R) (hty : tyOf C e ≠ 2) :
    angleAt (C.tile e.i) e.a = angleAt C.model 2 ∨ angleAt (C.tile e.i) e.b = angleAt C.model 2 := by
  obtain ⟨hab, hak, hbk, _, _, _⟩ := hok
  have ha := (tauOf_spec C e.i e.a).1
  have hb := (tauOf_spec C e.i e.b).1
  set τ := tauOf C e.i
  have hk : τ e.k ≠ 2 := hty
  have key : τ e.a = 2 ∨ τ e.b = 2 := by
    have h1 : τ e.a ≠ τ e.b := fun h => hab (τ.injective h)
    have h2 : τ e.a ≠ τ e.k := fun h => hak (τ.injective h)
    have h3 : τ e.b ≠ τ e.k := fun h => hbk (τ.injective h)
    revert h1 h2 h3 hk; generalize τ e.a = x; generalize τ e.b = y; generalize τ e.k = z
    revert x y z; decide
  rcases key with h | h
  · left; rw [ha, h]
  · right; rw [hb, h]

theorem chain_false' {N : ℕ} (C : CongruentRegionDissection N) {W H : ℝ} (hW : 0 < W)
    (hreg : C.region = Rect W H) (hobt : Real.pi / 2 < angleAt C.model 2) :
    ∀ (u : ℝ) (l : List (BE N)), Chain C.toRegionDissection W u l → (∀ e ∈ l, tyOf C e ≠ 2) →
      (u = 0 ∨ ∃ ep : BE N, ep.Ok C.toRegionDissection ∧ ep.xb C.toRegionDissection = u ∧
        Real.pi / 2 < angleAt (C.tile ep.i) ep.b) → False := by
  intro u l h
  have hreg' : C.toRegionDissection.region = Rect W H := hreg
  induction h with
  | nil =>
    intro _ hpre
    rcases hpre with h0 | ⟨ep, hep, hxb, hobtp⟩
    · exact hW.ne h0.symm
    · have := obtuse_apex_b C hep hobtp
      have h2 := (vertex_mem_rect hreg' ep.i ep.k).1.2
      have h3 : ep.xb C.toRegionDissection = (C.tile ep.i).pts ep.b 0 := rfl
      change (C.tile ep.i).pts ep.k 0 ≤ W at h2
      linarith
  | cons e l' he hl' ih =>
    intro hty hpre
    have hty_e : tyOf C e ≠ 2 := hty e (by simp)
    have hty' : ∀ e' ∈ l', tyOf C e' ≠ 2 := fun e' h' => hty e' (by simp [h'])
    have hba := base_obtuse C he hty_e
    by_cases hobA : Real.pi / 2 < angleAt (C.tile e.i) e.a
    · exfalso
      have hka := obtuse_apex_a C he hobA
      rcases hpre with h0 | ⟨ep, hep, hxb, hobtp⟩
      · have h2 := (vertex_mem_rect hreg' e.i e.k).1.1
        have h3 : e.xa C.toRegionDissection = (C.tile e.i).pts e.a 0 := rfl
        change 0 ≤ (C.tile e.i).pts e.k 0 at h2
        linarith
      · have hkb := obtuse_apex_b C hep hobtp
        have hne : ep.i ≠ e.i := by
          intro h
          have := same_tile_eq hreg' hep he h
          rw [this] at hxb
          have := he.2.2.2.2.2
          simp only [BE.xa, BE.xb] at hxb this
          linarith
        have hap := apex_pos hreg' hep
        have hap' := apex_pos hreg' he
        obtain ⟨hab, hak, hbk, ha, hb, hlt⟩ := he
        obtain ⟨hab', hak', hbk', ha', hb', hlt'⟩ := hep
        exact junction_overlap (C.interiors_disjoint hne) hab'.symm hbk' hak' hab hak hbk hb' ha' ha hb
          hxb.symm hlt' hkb hlt hka (mul_pos hap hap')
    · have hb : Real.pi / 2 < angleAt (C.tile e.i) e.b := by
        rcases hba with h1 | h2
        · exact absurd (h1 ▸ hobt) hobA
        · rw [h2]; exact hobt
      exact ih hty' (Or.inr ⟨e, he, rfl, hb⟩)

theorem sum_map_count' {α : Type*} (l : List α) (f : α → Fin 3) (v : Fin 3 → ℝ) :
    ∃ n : Fin 3 → ℕ, (l.map (fun e => v (f e))).sum = ∑ j, (n j : ℝ) * v j ∧
      ∀ j, n j = 0 → ∀ e ∈ l, f e ≠ j := by
  induction l with
  | nil => exact ⟨fun _ => 0, by simp, by simp⟩
  | cons a l ih =>
    obtain ⟨n, hn, hz⟩ := ih
    refine ⟨fun j => n j + if f a = j then 1 else 0, ?_, ?_⟩
    · simp only [List.map_cons, List.sum_cons, hn]
      have : ∑ j, ((n j + if f a = j then 1 else 0 : ℕ) : ℝ) * v j = ∑ j, (n j : ℝ) * v j + v (f a) := by
        simp only [Nat.cast_add, add_mul, Finset.sum_add_distrib]
        congr 1
        have : ∀ j, ((if f a = j then 1 else 0 : ℕ) : ℝ) * v j = if f a = j then v j else 0 := by
          intro j; split_ifs <;> simp
        simp only [this, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      rw [this]; ring
    · intro j hj e he
      by_cases hfa : f a = j
      · simp [hfa] at hj
      have h1 : n j = 0 := by simpa [hfa] using hj
      have h2 : ¬ f a = j := hfa
      rcases List.mem_cons.mp he with rfl | he
      · exact h2
      · exact hz j h1 e he

/-- the bottom chain together with its counts. -/
theorem chain_counts {N : ℕ} (C : CongruentRegionDissection N) {W H : ℝ} (hW : 0 < W) (hH : 0 < H)
    (hreg : C.region = Rect W H) :
    ∃ (l : List (BE N)) (n : Fin 3 → ℕ), Chain C.toRegionDissection W 0 l ∧
      W = ∑ j, (n j : ℝ) * sideOpp C.model j ∧ ∀ j, n j = 0 → ∀ e ∈ l, tyOf C e ≠ j := by
  obtain ⟨l, hl⟩ := exists_chain (R := C.toRegionDissection) hreg hH.le hW.le
  have hs := hl.sum_width
  rw [sub_zero] at hs
  have h2 : (l.map (fun e => e.xb C.toRegionDissection - e.xa C.toRegionDissection))
      = l.map (fun e => sideOpp C.model (tyOf C e)) := by
    apply List.map_congr_left; intro e he
    exact width_ty C hreg (hl.ok e he)
  rw [h2] at hs
  obtain ⟨n, hn, hz⟩ := sum_map_count' l (fun e => tyOf C e) (fun j => sideOpp C.model j)
  exact ⟨l, n, hl, by rw [← hs]; exact hn, hz⟩

theorem no_rect_pi6_pi6_2pi3 {N : ℕ} (C : CongruentRegionDissection N) {W H : ℝ} (hW : 0 < W) (hH : 0 < H)
    (hreg : C.region = Rect W H) (h0 : angleAt C.model 0 = Real.pi / 6) (h1 : angleAt C.model 1 = Real.pi / 6)
    (h2 : angleAt C.model 2 = 2 * Real.pi / 3) : False := by
  have hobt : Real.pi / 2 < angleAt C.model 2 := by rw [h2]; linarith [Real.pi_pos]
  have r3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hirr : Irrational (Real.sqrt 3) := by
    have := (Nat.Prime.irrational_sqrt (p := 3) (by norm_num)); simpa using this
  -- sides
  have l0 := sin_angleAt_mul_sideOpp C.model 0
  have l1 := sin_angleAt_mul_sideOpp C.model 1
  have e01 : (0 : Fin 3) + 1 = 1 := rfl
  have e12 : (1 : Fin 3) + 1 = 2 := rfl
  rw [e01, h1, h0] at l0
  rw [e12, h2, h1] at l1
  have hs23 : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    have : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
    rw [this, Real.sin_pi_sub, Real.sin_pi_div_three]
  rw [hs23, Real.sin_pi_div_six] at l1
  rw [Real.sin_pi_div_six] at l0
  set k := sideOpp C.model 0 with hk
  have hkpos : 0 < k := Erdos634.Draft.LaczFormal.Thm21.sideOpp_pos_aux C.model 0
  have hs1 : sideOpp C.model 1 = k := by linarith
  rw [hs1] at l1
  have hs2 : sideOpp C.model 2 = Real.sqrt 3 * k := by linarith
  -- counts
  obtain ⟨l, n, hl, hn, hz⟩ := chain_counts C hW hH hreg
  obtain ⟨l', m, hl', hm, hz'⟩ := chain_counts (swapC C) hH hW (swapC_region C hreg)
  have hm' : H = ∑ j, (m j : ℝ) * sideOpp C.model j := hm
  rw [Fin.sum_univ_three, hs1, hs2] at hn hm'
  rw [← hk] at hn hm'
  -- area
  have harea := Erdos634.Laczkovich.L1990X.area_eq_of_congruent_angle1 C
  rw [hreg, Erdos634.Laczkovich.L1990V.volume_Rect W H hW hH, h1, Real.sin_pi_div_six] at harea
  have hnn : 0 ≤ (N : ℝ) * (sideOpp C.model 0 * sideOpp C.model 2 * (1 / 2) / 2) := by
    have := Erdos634.Draft.LaczFormal.Thm21.sideOpp_pos_aux C.model 2
    positivity
  have harea' := (ENNReal.ofReal_eq_ofReal_iff (by positivity) hnn).mp harea
  rw [hs2, ← hk] at harea'
  -- (Q + P sqrt3)(S + R sqrt3) = (N/4) sqrt3
  have heq : (((n 0 + n 1 : ℕ) : ℝ) + (n 2 : ℝ) * Real.sqrt 3) * (((m 0 + m 1 : ℕ) : ℝ) + (m 2 : ℝ) * Real.sqrt 3)
      = (N / 4) * Real.sqrt 3 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hkpos.ne')
    rw [hn, hm'] at harea'
    push_cast
    linear_combination harea'
  push_cast at heq
  have key := Erdos634.Laczkovich.Combi2.irr_lin hirr
    (((n 0 + n 1 : ℕ) * (m 0 + m 1 : ℕ) + 3 * (n 2 * m 2) : ℕ) : ℚ)
    (((n 0 + n 1 : ℕ) * (m 2) + (n 2) * (m 0 + m 1 : ℕ) : ℚ) - (N : ℚ) / 4) (by
      push_cast
      linear_combination heq - ((n 2 : ℝ) * m 2) * r3)
  have hprod : n 2 * m 2 = 0 := by
    have : (((n 0 + n 1 : ℕ) * (m 0 + m 1 : ℕ) + 3 * (n 2 * m 2) : ℕ) : ℚ) = 0 := key.1
    have h' : (n 0 + n 1) * (m 0 + m 1) + 3 * (n 2 * m 2) = 0 := by exact_mod_cast this
    omega
  rcases Nat.mul_eq_zero.mp hprod with hn2 | hm2
  · exact chain_false' C hW hreg hobt 0 l hl (fun e he => hz 2 hn2 e he) (Or.inl rfl)
  · exact chain_false' (swapC C) hH (swapC_region C hreg) hobt 0 l' hl' (fun e he => hz' 2 hm2 e he) (Or.inl rfl)

end Erdos634.Laczkovich.L2B6I

#print axioms Erdos634.Laczkovich.L2B6I.no_rect_pi6_pi6_2pi3
