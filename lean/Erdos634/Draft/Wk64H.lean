import Erdos634.Draft.Wk64G

/-!
# Wk64H: DCG 19 Theorem 3, Case II: the small spiral polygon `D` placed on a side of `A`; the new simple loop `A'` (atom T3-2c-c)

NOTE / UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  Credit: M. Laczkovich, DCG 19 (1998) 411-425, proof of Theorem 3, Case II (the polygon `A'`).
* `Sv_scale`, `Qv_scale`, `vD_scale`: `vD h (s c) (s l) gamma i = s (vD h c l gamma i)`; `DD_scale`; `BBD`: the sum of `|x| + |y|` over the vertices of `D`, `BBD_scale`;
* `Sv1_x`: `(Sv 1).1 = l cos gamma - rho l` (the base `[S_1, S_2]` of `D` is `[l cos gamma - rho l, c + l cos gamma]` on the side line, so the base is traversed from `S_1` to `S_2` in the direction of decreasing `x`);
* **`D_surgery_exists`**: for every counterclockwise `SimpleLoop P` and `DD h gamma l c` there are a side frame `(O, u, d)` of the last side `[v_{n-1}, v_0]`, a scale `s <= smax`, the simple loop `Q` of the scaled `D`
  (`vD h (s c) (s l) gamma`) and the simple loop `P' : SimpleLoop (n + (2h+1) + 2)` on `v_0, ..., v_{n-1}, w_0 = S_1, w_1 = Q_1, ..., w_{k+1} = S_2` (`extVL P (gW Q)`), together with the clearance data.
-/

namespace Erdos634.Draft.Wk64

open scoped Classical Fin.NatCast
open Erdos634.Geometry Erdos634.Draft.LaczFormal4 Erdos634.Draft.LaczFormal4E Erdos634.Draft.Wk50 Erdos634.Draft.Wk51 Erdos634.Draft.Wk53
open Erdos634.Draft.Wk61 Erdos634.Draft.Wk62 Erdos634.Draft.Wk63 Real FanDat
open Erdos634.Draft.Wk25Shoe (shoe)
open Erdos634.Draft.Wk52 (fin_cast_val)

section
variable {c l γ : ℝ} {s : ℝ}

theorem Qv_scale (hs : 0 < s) (m : ℕ) : Qv (s * c) (s * l) γ m = (s * (Qv c l γ m).1, s * (Qv c l γ m).2) := by
  unfold Qv
  rw [rho_scale c l γ hs, bb_scale]
  ext <;> simp <;> ring

theorem Sv_scale (hs : 0 < s) (m : ℕ) : Sv (s * c) (s * l) γ m = (s * (Sv c l γ m).1, s * (Sv c l γ m).2) := by
  unfold Sv
  rw [MX_scale c l γ hs, MY_scale c l γ hs]
  ext <;> simp <;> ring

theorem vD_scale {h : ℕ} (hs : 0 < s) (i : ℕ) :
    vD h (s * c) (s * l) γ i = (s * (vD h c l γ i).1, s * (vD h c l γ i).2) := by
  unfold vD
  split_ifs
  · exact Sv_scale hs _
  · exact Qv_scale hs _
  · exact Qv_scale hs _
  · exact Sv_scale hs _

theorem DD_scale {h : ℕ} (H : DD h γ l c) (hs : 0 < s) : DD h γ (s * l) (s * c) :=
  ⟨H.hh, H.hγ, mul_pos hs H.hl, mul_le_mul_of_nonneg_left H.hcl hs.le⟩

theorem MX_one (hrb : rho c l γ * bb c l γ = l) : MX c l γ 1 = l * Real.cos γ - rho c l γ * l := by
  unfold MX
  have e : (((1 : ℕ) : ℝ) + 1) * γ = 2 * γ := by push_cast; ring
  have e1 : (((1 : ℕ) : ℝ)) * γ = γ := by push_cast; ring
  rw [e, e1, Real.cos_two_mul, pow_one]
  unfold bb at hrb
  linear_combination (Real.cos γ) * hrb

theorem Sv1_x {h : ℕ} (H : DD h γ l c) : (Sv c l γ 1).1 = l * Real.cos γ - rho c l γ * l := by
  unfold Sv
  exact MX_one H.rho_b

/-- the sum of `|x| + |y|` over the vertices of `D` -/
noncomputable def BBD (h : ℕ) (c l γ : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (2 * h + 3), (|(vD h c l γ i).1| + |(vD h c l γ i).2|)

theorem BBD_nonneg (h : ℕ) (c l γ : ℝ) : 0 ≤ BBD h c l γ :=
  Finset.sum_nonneg (fun i _ => by positivity)

theorem vert_le_BBD {h : ℕ} {i : ℕ} (hi : i < 2 * h + 3) :
    |(vD h c l γ i).1| + |(vD h c l γ i).2| ≤ BBD h c l γ :=
  Finset.single_le_sum (f := fun i => |(vD h c l γ i).1| + |(vD h c l γ i).2|) (fun i _ => by positivity)
    (Finset.mem_range.2 hi)

end

section
variable {n : ℕ} [NeZero n] {h : ℕ} {γ l c : ℝ}

theorem D_surgery_exists (P : SimpleLoop n) (hs : 0 < Erdos634.Draft.Wk25Shoe.shoe P.v) (H : DD h γ l c) (smax : ℝ) (hsmax : 0 < smax) :
    ∃ (s : ℝ) (hs0 : 0 < s) (u : Plane) (hu : ‖u‖ = 1) (O : Plane) (d ρ0 : ℝ) (Q : SimpleLoop (2 * h + 3))
      (P' : SimpleLoop (n + (2 * h + 1) + 2)),
      s ≤ smax ∧ 0 < d ∧ 0 < ρ0 ∧ vNP P n = fpt O u (-d) 0 ∧ vNP P (n - 1) = fpt O u d 0 ∧
      (∀ j, j + 2 ≤ n → ∀ z ∈ segment ℝ (vNP P j) (vNP P (j + 1)), ρ0 ≤ ‖z - O‖) ∧
      s * BBD h c l γ < ρ0 ∧ s * BBD h c l γ < d ∧
      Q.v = (fun j : Fin (2 * h + 3) => fpt O u (vD h (s * c) (s * l) γ j.val).1 (vD h (s * c) (s * l) γ j.val).2) ∧
      P'.v = (fun j : Fin (n + (2 * h + 1) + 2) => Erdos634.Draft.Wk61.extVL P (gW Q) j.val) ∧
      ∃ xa xb : ℝ, -d < xb ∧ xb < xa ∧ xa < d ∧ vNP Q (2 * h + 1 + 1) = fpt O u xa 0 ∧ vNP Q 0 = fpt O u xb 0 ∧
        xa = (Sv (s * c) (s * l) γ 0).1 ∧ xb = (Sv (s * c) (s * l) γ 1).1 := by
  have hh := H.hh
  obtain ⟨u, O, d, hu, hd, hv0, hvn⟩ := side_frame P hs
  obtain ⟨hOs, h1, h2⟩ := O_in_side P hu hd hv0 hvn
  obtain ⟨ρ0, hρ0, hρ⟩ := exists_clearance_at P hOs h1 h2
  set m := min ρ0 d with hm
  have hmpos : 0 < m := lt_min hρ0 hd
  have hB0 := BBD_nonneg h c l γ
  set B0 := BBD h c l γ with hB0def
  set s0 := m / (2 * (B0 + 1)) with hs0def
  have hs0pos : 0 < s0 := by positivity
  set s := min s0 smax with hsdef
  have hs0 : 0 < s := lt_min hs0pos hsmax
  have hsle0 : s ≤ s0 := min_le_left _ _
  have hsB : s * B0 < m := by
    have : s0 * (B0 + 1) = m / 2 := by rw [hs0def]; field_simp
    nlinarith [mul_le_mul_of_nonneg_right hsle0 hB0]
  have hmρ : m ≤ ρ0 := min_le_left _ _
  have hmd : m ≤ d := min_le_right _ _
  have Hs := DD_scale H hs0
  obtain ⟨Q, hQ⟩ := D_loop Hs hu O
  have hv : ∀ i, i < 2 * h + 3 → vNP Q i = fpt O u (vD h (s * c) (s * l) γ i).1 (vD h (s * c) (s * l) γ i).2 := by
    intro i hi
    unfold vNP
    rw [congrFun hQ (i : Fin (2 * h + 3)), fin_cast_val hi]
  have hbd : ∀ i, i < 2 * h + 3 → |(vD h (s * c) (s * l) γ i).1| + |(vD h (s * c) (s * l) γ i).2| ≤ s * B0 := by
    intro i hi
    rw [vD_scale hs0, abs_mul, abs_mul, abs_of_pos hs0]
    have := vert_le_BBD (h := h) (c := c) (l := l) (γ := γ) hi
    nlinarith
  have hfx : ∀ i, i < 2 * h + 3 → fx O u (vNP Q i) = (vD h (s * c) (s * l) γ i).1 := by
    intro i hi; rw [hv i hi, fx_fpt hu]
  have hfy : ∀ i, i < 2 * h + 3 → fy O u (vNP Q i) = (vD h (s * c) (s * l) γ i).2 := by
    intro i hi; rw [hv i hi, fy_fpt hu]
  have hxb : ∀ i, i < 2 * h + 3 → |(vD h (s * c) (s * l) γ i).1| < d := by
    intro i hi
    have := hbd i hi
    have := abs_nonneg (vD h (s * c) (s * l) γ i).2
    linarith
  have hS1 : vD h (s * c) (s * l) γ 0 = Sv (s * c) (s * l) γ 1 := vD_S (by omega)
  have hS0 : vD h (s * c) (s * l) γ (2 * h + 2) = Sv (s * c) (s * l) γ 0 := vD_S0 (by omega)
  have hcpos : 0 < s * c := mul_pos hs0 (lt_of_lt_of_le H.hl H.hcl)
  have hMM : 2 * h + 1 + 1 = 2 * h + 2 := rfl
  have hMn : 1 ≤ 2 * h + 1 := by omega
  have hy1 : fy O u (vNP Q 0) = 0 := by rw [hfy 0 (by omega), hS1]; exact Sv1_y Hs
  have hy2 : fy O u (vNP Q (2 * h + 1 + 1)) = 0 := by rw [hMM, hfy (2 * h + 2) (by omega), hS0]; exact Sv0_y Hs
  have hlt : fx O u (vNP Q 0) < fx O u (vNP Q (2 * h + 1 + 1)) := by
    rw [hMM, hfx 0 (by omega), hfx (2 * h + 2) (by omega), hS1, hS0, Sv1_x Hs, Sv0_x Hs]
    have := Hs.rho_pos
    have := Hs.hl
    nlinarith
  have hxa : fx O u (vNP Q (2 * h + 1 + 1)) < d := by
    rw [hMM, hfx (2 * h + 2) (by omega)]
    exact lt_of_le_of_lt (le_abs_self _) (hxb _ (by omega))
  have hxb' : -d < fx O u (vNP Q 0) := by
    rw [hfx 0 (by omega)]
    have := hxb 0 (by omega)
    have := neg_abs_le (vD h (s * c) (s * l) γ 0).1
    linarith
  have hP' := chain_surgery_loop P (P.three_le) Q (M := 2 * h + 1) hu O hd hv0 hvn (ρ0 := ρ0) (B := s * B0)
    hy1 hy2 (fun i h1 h2 => by rw [hfy i (by omega)]; exact yD_pos Hs h1 h2) hlt hxa hxb' hρ (by linarith)
    (fun i hi => by
      rw [hv i (by omega)]
      exact le_trans (norm_fpt_le hu O _ _) (hbd i (by omega)))
  obtain ⟨P', hP'v⟩ := hP'
  refine ⟨s, hs0, u, hu, O, d, ρ0, Q, P', min_le_right _ _, hd, hρ0, hv0, hvn, hρ, by linarith, by linarith, hQ, hP'v,
    fx O u (vNP Q (2 * h + 1 + 1)), fx O u (vNP Q 0), hxb', hlt, hxa, ?_, ?_, ?_, ?_⟩
  · have := (fpt_fco hu O (vNP Q (2 * h + 1 + 1))).symm
    rw [hy2] at this; exact this
  · have := (fpt_fco hu O (vNP Q 0)).symm
    rw [hy1] at this; exact this
  · rw [hMM, hfx (2 * h + 2) (by omega), hS0]
  · rw [hfx 0 (by omega), hS1]

end

end Erdos634.Draft.Wk64
