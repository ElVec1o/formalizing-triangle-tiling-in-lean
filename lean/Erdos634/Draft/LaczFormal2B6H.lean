import Mathlib
import Erdos634.Draft.LaczFormal1990V
import Erdos634.Draft.LaczFormal1990X
import Erdos634.Draft.LaczFormal2B6G

/-!
# Laczkovich, DCG 48 (2012), Lemma 3.8, irregular right-triangle case, part H: the tiling wiring

NOTE, UNAUDITED.  Credit: Miklos Laczkovich (DCG 48 (2012), Lemma 3.8, p.341-342, Lemma 3.9 walk), Beeson-Zhang.
For a `CongruentRegionDissection` of `Rect W H` (`W, H > 0`):
* `sides_comb`: each of `W, H` is a non-negative integer combination of the three model sides (bottom chain / left chain of tile edges,
  `L1990N.exists_chain`, `L1990S.width_ty`, coordinate swap `L1990Q.swapC`);
* `area_rect`: if the model has a right angle at vertex `1`, `W H = N s_0 s_2 / 2`;
* `lem38_rect`: if moreover the angle at vertex `0` is one of `pi/3, 3pi/8, 3pi/10, 2pi/5, 2pi/7` (the fractions `s/m = 2/3, 3/4, 3/5, 4/5, 4/7`
  of the printed proof), then `W = a s_0, H = b s_2` or `W = a s_2, H = b s_0` with `a, b > 0` integers.
No hypothesis beyond the statement.  The reduction of "irregular tiling" to the angle equation `m alpha = s pi/2` is NOT done (see internal notes).
-/

open Erdos634.Geometry Erdos634.TilePlacement Erdos634.Laczkovich.L1990N Erdos634.Laczkovich.L1990S MeasureTheory
  Erdos634.RegionDissection Erdos634.Laczkovich.L1990Q Erdos634.Laczkovich.L1990V Erdos634.TriLawSin

namespace Erdos634.Laczkovich.L2B6H

open Erdos634.Laczkovich.L2B6F Erdos634.Laczkovich.L2B6G

theorem sum_map_count {α : Type*} (l : List α) (f : α → Fin 3) (v : Fin 3 → ℝ) :
    ∃ n : Fin 3 → ℕ, (l.map (fun e => v (f e))).sum = ∑ j, (n j : ℝ) * v j := by
  induction l with
  | nil => exact ⟨fun _ => 0, by simp⟩
  | cons a l ih =>
    obtain ⟨n, hn⟩ := ih
    refine ⟨fun j => n j + if f a = j then 1 else 0, ?_⟩
    simp only [List.map_cons, List.sum_cons, hn]
    have : ∑ j, ((n j + if f a = j then 1 else 0 : ℕ) : ℝ) * v j = ∑ j, (n j : ℝ) * v j + v (f a) := by
      simp only [Nat.cast_add, add_mul, Finset.sum_add_distrib]
      congr 1
      have : ∀ j, ((if f a = j then 1 else 0 : ℕ) : ℝ) * v j = if f a = j then v j else 0 := by
        intro j; split_ifs <;> simp
      simp only [this, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [this]; ring

theorem sides_comb_W {N : ℕ} (C : CongruentRegionDissection N) {W H : ℝ} (hW : 0 < W) (hH : 0 < H)
    (hreg : C.region = Rect W H) : ∃ n : Fin 3 → ℕ, W = ∑ j, (n j : ℝ) * sideOpp C.model j := by
  obtain ⟨l, hl⟩ := exists_chain (R := C.toRegionDissection) hreg hH.le hW.le
  have hs := hl.sum_width
  rw [sub_zero] at hs
  have h2 : (l.map (fun e => e.xb C.toRegionDissection - e.xa C.toRegionDissection))
      = l.map (fun e => sideOpp C.model (tyOf C e)) := by
    apply List.map_congr_left; intro e he
    exact width_ty C hreg (hl.ok e he)
  rw [h2] at hs
  obtain ⟨n, hn⟩ := sum_map_count l (fun e => tyOf C e) (fun j => sideOpp C.model j)
  exact ⟨n, by rw [← hs]; exact hn⟩

theorem sides_comb {N : ℕ} (C : CongruentRegionDissection N) {W H : ℝ} (hW : 0 < W) (hH : 0 < H)
    (hreg : C.region = Rect W H) :
    (∃ n : Fin 3 → ℕ, W = ∑ j, (n j : ℝ) * sideOpp C.model j) ∧
    (∃ m : Fin 3 → ℕ, H = ∑ j, (m j : ℝ) * sideOpp C.model j) :=
  ⟨sides_comb_W C hW hH hreg, sides_comb_W (swapC C) hH hW (swapC_region C hreg)⟩

theorem area_rect {N : ℕ} (C : CongruentRegionDissection N) {W H : ℝ} (hW : 0 < W) (hH : 0 < H)
    (hreg : C.region = Rect W H) (h1 : angleAt C.model 1 = Real.pi / 2) :
    W * H = N * (sideOpp C.model 0 * sideOpp C.model 2 / 2) := by
  have harea := Erdos634.Laczkovich.L1990X.area_eq_of_congruent_angle1 C
  rw [hreg, volume_Rect W H hW hH, h1, Real.sin_pi_div_two] at harea
  have h0 := Erdos634.Draft.LaczFormal.Thm21.sideOpp_pos_aux C.model 0
  have h2 := Erdos634.Draft.LaczFormal.Thm21.sideOpp_pos_aux C.model 2
  have hnn : 0 ≤ (N : ℝ) * (sideOpp C.model 0 * sideOpp C.model 2 * 1 / 2) := by positivity
  have := (ENNReal.ofReal_eq_ofReal_iff (by positivity) hnn).mp harea
  linarith

theorem angleAt_sum' (T : Tri) : angleAt T 0 + angleAt T 1 + angleAt T 2 = Real.pi := by
  have h := Erdos634.Geometry.cornerAngle_sum T
  unfold angleAt
  exact h

/-- right angle at vertex 1: `s_0 = s_1 sin(angle 0)`, `s_2 = s_1 cos(angle 0)`. -/
theorem legs_of_right (M : Tri) (h1 : angleAt M 1 = Real.pi / 2) :
    sideOpp M 0 = sideOpp M 1 * Real.sin (angleAt M 0) ∧ sideOpp M 2 = sideOpp M 1 * Real.cos (angleAt M 0) := by
  have l0 := sin_angleAt_mul_sideOpp M 0
  have l1 := sin_angleAt_mul_sideOpp M 1
  have e01 : (0 : Fin 3) + 1 = 1 := rfl
  have e12 : (1 : Fin 3) + 1 = 2 := rfl
  rw [e01, h1, Real.sin_pi_div_two] at l0
  rw [e12, h1, Real.sin_pi_div_two] at l1
  have hsum := angleAt_sum' M
  have h2 : angleAt M 2 = Real.pi / 2 - angleAt M 0 := by linarith
  refine ⟨by linarith, ?_⟩
  rw [h2, Real.sin_pi_div_two_sub] at l1
  linarith

theorem lem38_rect {N : ℕ} (C : CongruentRegionDissection N) {W H : ℝ} (hW : 0 < W) (hH : 0 < H)
    (hreg : C.region = Rect W H) (h1 : angleAt C.model 1 = Real.pi / 2)
    (hα : angleAt C.model 0 = Real.pi / 3 ∨ angleAt C.model 0 = 3 * Real.pi / 8 ∨ angleAt C.model 0 = 3 * Real.pi / 10 ∨
      angleAt C.model 0 = 2 * Real.pi / 5 ∨ angleAt C.model 0 = 2 * Real.pi / 7) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧
      ((W = a * sideOpp C.model 0 ∧ H = b * sideOpp C.model 2) ∨
       (W = a * sideOpp C.model 2 ∧ H = b * sideOpp C.model 0)) := by
  obtain ⟨⟨n, hn⟩, ⟨m, hm⟩⟩ := sides_comb C hW hH hreg
  have harea := area_rect C hW hH hreg h1
  obtain ⟨l0, l2⟩ := legs_of_right C.model h1
  set h := sideOpp C.model 1 with hh
  have hhpos : 0 < h := Erdos634.Draft.LaczFormal.Thm21.sideOpp_pos_aux C.model 1
  set α := angleAt C.model 0 with hαdef
  have hN : 0 < N := by
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · subst h0; simp at harea; rcases harea with h | h <;> linarith
    · exact h0
  rw [Fin.sum_univ_three] at hn hm
  have hn' : W = n 0 * (h * Real.sin α) + n 1 * h + n 2 * (h * Real.cos α) := by rw [hn, l0, l2]
  have hm' : H = m 0 * (h * Real.sin α) + m 1 * h + m 2 * (h * Real.cos α) := by rw [hm, l0, l2]
  have harea' : W * H = N * ((h * Real.sin α) * (h * Real.cos α)) / 2 := by rw [harea, l0, l2]; ring
  have conv : ∀ a b : ℕ, ((W = a * (h * Real.sin α) ∧ H = b * (h * Real.cos α)) ∨
        (W = a * (h * Real.cos α) ∧ H = b * (h * Real.sin α))) →
      ((W = a * sideOpp C.model 0 ∧ H = b * sideOpp C.model 2) ∨
       (W = a * sideOpp C.model 2 ∧ H = b * sideOpp C.model 0)) := by
    intro a b hab
    rw [l0, l2]
    exact hab
  have key : ∀ (hc : 0 < Real.cos α) (hs : 0 < Real.sin α), Core38 α → ∃ a b : ℕ, 0 < a ∧ 0 < b ∧
      ((W = a * sideOpp C.model 0 ∧ H = b * sideOpp C.model 2) ∨
       (W = a * sideOpp C.model 2 ∧ H = b * sideOpp C.model 0)) := by
    intro hc hs hcore
    obtain ⟨a, b, ha, hb, hab⟩ := assemble hcore hc hs hhpos hW hH (n 0) (n 1) (n 2) (m 0) (m 1) (m 2) N hN hn' hm' harea'
    exact ⟨a, b, ha, hb, conv a b hab⟩
  have pos : ∀ θ : ℝ, 0 < θ → θ < Real.pi / 2 → 0 < Real.cos θ ∧ 0 < Real.sin θ := fun θ h0 h1 =>
    ⟨Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], h1⟩, Real.sin_pos_of_pos_of_lt_pi h0 (by linarith [Real.pi_pos])⟩
  rcases hα with hα | hα | hα | hα | hα
  · rw [hα] at hn' hm' harea'
    obtain ⟨a, b, ha, hb, hab⟩ := assemble_pi3 hhpos hW hH (n 0) (n 1) (n 2) (m 0) (m 1) (m 2) N hN hn' hm' harea'
    rw [← hα] at hab
    exact ⟨a, b, ha, hb, conv a b hab⟩
  · obtain ⟨hc, hs⟩ := pos α (by rw [hα]; linarith [Real.pi_pos]) (by rw [hα]; linarith [Real.pi_pos])
    exact key hc hs (by rw [hα]; exact core38_3pi8)
  · obtain ⟨hc, hs⟩ := pos α (by rw [hα]; linarith [Real.pi_pos]) (by rw [hα]; linarith [Real.pi_pos])
    exact key hc hs (by rw [hα]; exact core38_3pi10)
  · obtain ⟨hc, hs⟩ := pos α (by rw [hα]; linarith [Real.pi_pos]) (by rw [hα]; linarith [Real.pi_pos])
    exact key hc hs (by rw [hα]; exact core38_2pi5)
  · obtain ⟨hc, hs⟩ := pos α (by rw [hα]; linarith [Real.pi_pos]) (by rw [hα]; linarith [Real.pi_pos])
    exact key hc hs (by rw [hα]; exact core38_2pi7)

end Erdos634.Laczkovich.L2B6H

#print axioms Erdos634.Laczkovich.L2B6H.sides_comb
#print axioms Erdos634.Laczkovich.L2B6H.lem38_rect
