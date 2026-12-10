import Mathlib
import Erdos634.CertCoord
import Erdos634.Draft.LaczFormalThm21Def

/-!
# LaczWrap2: the extreme points of a strictly convex polygon `ConvPoly.carrier` are exactly its vertices (2026-11-21)

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.
Credit: Laczkovich (DCG 48 (2012), Remark 2.3, Section 2), Beeson-Zhang.

`extremePoints_carrier : P.carrier.extremePoints ℝ = Set.range P.v` for a `ConvPoly M` (Draft/LaczFormalThm21Def.lean:15), whose carrier is
defined by the closed left half-planes of the directed edges.  This is the lemma that `LaczWrapRem23` named as the blocker for the
SET-level similarity clause of A-Rem2.3.  Proof (no hull lemma): with the edge slack `fk k x = cross2 (v (k+1) - v k) (x - v k)`:
* vertices are extreme: two slacks (`k = i - 1, i`) vanish at `v i`, are `>= 0` on the carrier, and the two edge directions are independent;
* an extreme point is a vertex: `wiggle` (a point `x` and a direction `u` along which every slack that changes is strictly positive at `x`
  is not extreme), applied to `u = e_k` when `fk k x = 0` and `x` lies strictly inside the edge, and to any `u` when all slacks are positive.
Witness: `witness_poly` (the triangle (0,0), (1,0), (0,1)) and `witness_extreme`.
-/

open Erdos634.Geometry Erdos634.CertCoord Erdos634.Draft.LaczFormal.Thm21

namespace Erdos634.Draft.LaczWrap2ExtPts

theorem one_ne_zero3 {M : ℕ} [NeZero M] (h3 : 3 ≤ M) : (1 : Fin M) ≠ 0 := by
  intro h
  have := Fin.one_eq_zero_iff.mp h
  omega

theorem two_ne_zero3 {M : ℕ} [NeZero M] (h3 : 3 ≤ M) : (1 : Fin M) + 1 ≠ 0 := by
  intro h
  have e1 : ((1 : Fin M) : ℕ) = 1 := by rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
  have e2 : (((1 : Fin M) + 1 : Fin M) : ℕ) = 2 := by
    rw [Fin.val_add, e1]; exact Nat.mod_eq_of_lt (by omega)
  have := congrArg Fin.val h
  rw [e2] at this
  simp at this

section poly
variable {M : ℕ} [NeZero M] (P : ConvPoly M)

/-- edge vector. -/
def ee (k : Fin M) : Plane := P.v (k + 1) - P.v k
/-- slack of the half-plane of the edge `k`. -/
def fk (k : Fin M) (x : Plane) : ℝ := cross2 (ee P k) (x - P.v k)

theorem mem_carrier (x : Plane) : x ∈ P.carrier ↔ ∀ k, 0 ≤ fk P k x := Iff.rfl

theorem cross2_zero_right (a : Plane) : cross2 a 0 = 0 := by unfold cross2; simp
theorem cross2_zero_left (a : Plane) : cross2 0 a = 0 := by unfold cross2; simp

theorem fk_self (k : Fin M) : fk P k (P.v k) = 0 := by
  unfold fk; rw [sub_self]; exact cross2_zero_right _

theorem fk_next (k : Fin M) : fk P k (P.v (k + 1)) = 0 := by
  unfold fk; exact cross2_self _

theorem fk_pos (k j : Fin M) (h1 : j ≠ k) (h2 : j ≠ k + 1) : 0 < fk P k (P.v j) := P.left k j h1 h2

theorem fk_vertex_nonneg (k i : Fin M) : 0 ≤ fk P k (P.v i) := by
  by_cases h1 : i = k
  · subst h1; rw [fk_self]
  by_cases h2 : i = k + 1
  · subst h2; rw [fk_next]
  exact (fk_pos P k i h1 h2).le

theorem vertex_mem (i : Fin M) : P.v i ∈ P.carrier := fun k => fk_vertex_nonneg P k i

theorem fk_add_smul (j : Fin M) (x u : Plane) (t : ℝ) :
    fk P j (x + t • u) = fk P j x + t * cross2 (ee P j) u := by
  unfold fk
  rw [show x + t • u - P.v j = (x - P.v j) + t • u by abel, cross2_add_right, cross2_smul_right]

theorem c_pos (h3 : 3 ≤ M) (k : Fin M) : 0 < cross2 (ee P k) (ee P (k + 1)) := by
  have h2 := two_ne_zero3 h3
  have h1 := one_ne_zero3 h3
  have hk1 : k + 1 + 1 ≠ k := fun h => h2 (add_left_cancel (a := k) (by rw [← add_assoc, add_zero]; exact h))
  have hk2 : k + 1 + 1 ≠ k + 1 := fun h => h1 (add_left_cancel (a := k + 1) (by rw [add_zero]; exact h))
  have : 0 < cross2 (ee P k) (P.v (k + 1 + 1) - P.v k) := P.left k (k + 1 + 1) hk1 hk2
  have e : P.v (k + 1 + 1) - P.v k = ee P k + ee P (k + 1) := by unfold ee; abel
  rw [e, cross2_add_right, cross2_self, zero_add] at this
  exact this

theorem ee_sq_pos (h3 : 3 ≤ M) (k : Fin M) : 0 < (ee P k) 0 ^ 2 + (ee P k) 1 ^ 2 := by
  by_contra hc
  have h0 : (ee P k) 0 = 0 := by nlinarith [sq_nonneg ((ee P k) 0), sq_nonneg ((ee P k) 1)]
  have h1 : (ee P k) 1 = 0 := by nlinarith [sq_nonneg ((ee P k) 0), sq_nonneg ((ee P k) 1)]
  have := c_pos P h3 k
  unfold cross2 at this
  rw [h0, h1] at this
  simp at this

theorem ee_ne_zero (h3 : 3 ≤ M) (k : Fin M) : ee P k ≠ 0 := by
  intro h
  have := ee_sq_pos P h3 k
  rw [h] at this
  simp at this

/-- Moving from `x` along `±u`: stays in the carrier if every slack that changes is strictly positive at `x`; then `x` is not extreme. -/
theorem wiggle (x u : Plane) (hx : x ∈ P.carrier) (hu : u ≠ 0)
    (h : ∀ j, cross2 (ee P j) u ≠ 0 → 0 < fk P j x) : x ∉ P.carrier.extremePoints ℝ := by
  intro hext
  have hev : ∀ j, ∀ᶠ δ : ℝ in nhds 0, 0 ≤ fk P j (x + δ • u) ∧ 0 ≤ fk P j (x + (-δ) • u) := by
    intro j
    by_cases hc : cross2 (ee P j) u = 0
    · refine Filter.Eventually.of_forall fun δ => ?_
      rw [fk_add_smul, fk_add_smul, hc]
      have : 0 ≤ fk P j x := hx j
      constructor <;> linarith
    · have hpos := h j hc
      have o1 : IsOpen {δ : ℝ | 0 < fk P j x + δ * cross2 (ee P j) u} :=
        isOpen_lt continuous_const (by fun_prop)
      have o2 : IsOpen {δ : ℝ | 0 < fk P j x + (-δ) * cross2 (ee P j) u} :=
        isOpen_lt continuous_const (by fun_prop)
      have m1 := o1.mem_nhds (show (0 : ℝ) ∈ {δ : ℝ | 0 < fk P j x + δ * cross2 (ee P j) u} by simpa using hpos)
      have m2 := o2.mem_nhds (show (0 : ℝ) ∈ {δ : ℝ | 0 < fk P j x + (-δ) * cross2 (ee P j) u} by simpa using hpos)
      filter_upwards [m1, m2] with δ h1 h2
      rw [fk_add_smul, fk_add_smul]
      exact ⟨h1.le, h2.le⟩
  have hall := Filter.eventually_all.mpr hev
  have hpos : ∀ᶠ δ : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < δ := self_mem_nhdsWithin
  obtain ⟨δ, hδ, hδ0⟩ := (Filter.Eventually.and (hall.filter_mono nhdsWithin_le_nhds) hpos).exists
  have m1 : x + δ • u ∈ P.carrier := fun j => (hδ j).1
  have m2 : x + (-δ) • u ∈ P.carrier := fun j => (hδ j).2
  have hseg : x ∈ openSegment ℝ (x + δ • u) (x + (-δ) • u) :=
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by module⟩
  rw [mem_extremePoints] at hext
  have := (hext.2 _ m1 _ m2 hseg).1
  have h0 : δ • u = 0 := by
    have : x + δ • u = x + 0 := by rw [add_zero]; exact this
    exact add_left_cancel this
  rcases smul_eq_zero.mp h0 with h | h
  · exact absurd h hδ0.ne'
  · exact hu h

/-- A point of the carrier on the line of edge `k` lies on the closed edge. -/
theorem on_edge (h3 : 3 ≤ M) (k : Fin M) (x : Plane) (hx : x ∈ P.carrier) (hk : fk P k x = 0) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ x = P.v k + t • ee P k := by
  have hS := ee_sq_pos P h3 k
  set e := ee P k with he
  set d := x - P.v k with hd
  have hcr : e 0 * d 1 - e 1 * d 0 = 0 := by
    have : fk P k x = e 0 * d 1 - e 1 * d 0 := rfl
    linarith
  set t : ℝ := (e 0 * d 0 + e 1 * d 1) / (e 0 ^ 2 + e 1 ^ 2) with ht
  have hdt : x = P.v k + t • e := by
    have c0 : d 0 = t * e 0 := by
      rw [ht, div_mul_eq_mul_div, eq_div_iff hS.ne']
      linear_combination (-(e 1)) * hcr
    have c1 : d 1 = t * e 1 := by
      rw [ht, div_mul_eq_mul_div, eq_div_iff hS.ne']
      linear_combination (e 0) * hcr
    ext i
    fin_cases i
    · have : x 0 = P.v k 0 + d 0 := by simp [hd]
      simp [this, c0]
    · have : x 1 = P.v k 1 + d 1 := by simp [hd]
      simp [this, c1]
  refine ⟨t, ?_, ?_, hdt⟩
  · by_contra hneg
    rw [not_le] at hneg
    have h1 : 0 ≤ fk P (k - 1) x := hx (k - 1)
    have e1 : fk P (k - 1) x = t * cross2 (ee P (k - 1)) (ee P k) := by
      rw [hdt, fk_add_smul]
      have : fk P (k - 1) (P.v k) = 0 := by
        have := fk_next P (k - 1); rwa [sub_add_cancel] at this
      rw [this, zero_add]
    have c := c_pos P h3 (k - 1)
    rw [sub_add_cancel] at c
    rw [e1] at h1
    nlinarith
  · by_contra hbig
    rw [not_le] at hbig
    have h1 : 0 ≤ fk P (k + 1) x := hx (k + 1)
    have e1 : fk P (k + 1) x = (t - 1) * cross2 (ee P (k + 1)) (ee P k) := by
      have : x = P.v (k + 1) + (t - 1) • ee P k := by
        rw [hdt]; unfold ee; rw [sub_smul, one_smul]; abel
      rw [this, fk_add_smul, fk_self, zero_add]
    have c := c_pos P h3 k
    rw [e1, cross2_anti] at h1
    nlinarith

theorem extreme_mem_range (h3 : 3 ≤ M) (x : Plane) (hext : x ∈ P.carrier.extremePoints ℝ) : x ∈ Set.range P.v := by
  have hx : x ∈ P.carrier := hext.1
  by_cases hZ : ∃ k, fk P k x = 0
  swap
  · exfalso
    push Not at hZ
    refine wiggle P x (ee P 0) hx (ee_ne_zero P h3 0) (fun j _ => ?_) hext
    exact lt_of_le_of_ne (hx j) (hZ j).symm
  obtain ⟨k, hk⟩ := hZ
  obtain ⟨t, ht0, ht1, hxt⟩ := on_edge P h3 k x hx hk
  by_cases ht0' : t = 0
  · refine ⟨k, ?_⟩; rw [hxt, ht0']; simp
  by_cases ht1' : t = 1
  · refine ⟨k + 1, ?_⟩
    rw [hxt, ht1']; unfold ee; simp
  exfalso
  have htpos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht0')
  have htlt : t < 1 := lt_of_le_of_ne ht1 ht1'
  refine wiggle P x (ee P k) hx (ee_ne_zero P h3 k) (fun j hj => ?_) hext
  have hjk : j ≠ k := by
    rintro rfl; exact hj (cross2_self _)
  have hb : fk P j (P.v (k + 1)) = fk P j (P.v k) + cross2 (ee P j) (ee P k) := by
    have := fk_add_smul P j (P.v k) (ee P k) 1
    rw [one_smul, one_mul] at this
    rw [← this]; unfold ee; congr 2; abel
  have hxj : fk P j x = fk P j (P.v k) + t * cross2 (ee P j) (ee P k) := by
    rw [hxt, fk_add_smul]
  have ha0 := fk_vertex_nonneg P j k
  have hb0 := fk_vertex_nonneg P j (k + 1)
  have h1 := one_ne_zero3 h3
  by_cases hjk1 : j + 1 = k
  · -- the vertex v (k+1) = v (j+2) has positive slack
    have hbpos : 0 < fk P j (P.v (k + 1)) := by
      rw [← hjk1]
      refine fk_pos P j (j + 1 + 1) ?_ ?_
      · intro h; exact two_ne_zero3 h3 (add_left_cancel (a := j) (by rw [← add_assoc, add_zero]; exact h))
      · intro h; exact h1 (add_left_cancel (a := j + 1) (by rw [add_zero]; exact h))
    nlinarith
  · have hapos : 0 < fk P j (P.v k) := fk_pos P j k (Ne.symm hjk) (fun h => hjk1 h.symm)
    nlinarith

theorem vertex_extreme (h3 : 3 ≤ M) (i : Fin M) : P.v i ∈ P.carrier.extremePoints ℝ := by
  rw [mem_extremePoints]
  refine ⟨vertex_mem P i, ?_⟩
  intro x₁ hx₁ x₂ hx₂ hseg
  obtain ⟨a, b, ha, hb, hab, hv⟩ := hseg
  have hc := c_pos P h3 (i - 1)
  rw [sub_add_cancel] at hc
  -- slack at i - 1, written from v i
  have s1 : ∀ x : Plane, fk P (i - 1) x = cross2 (ee P (i - 1)) (x - P.v i) := by
    intro x
    unfold fk
    have : x - P.v (i - 1) = (x - P.v i) + ee P (i - 1) := by
      unfold ee; rw [sub_add_cancel]; abel
    rw [this, cross2_add_right, cross2_self, add_zero]
  have s0 : ∀ x : Plane, fk P i x = cross2 (ee P i) (x - P.v i) := fun x => rfl
  obtain rfl : b = 1 - a := by linarith
  have aff : ∀ (w c : Plane), cross2 w ((a • x₁ + (1 - a) • x₂) - c) =
      a * cross2 w (x₁ - c) + (1 - a) * cross2 w (x₂ - c) := by
    intro w c
    rw [show (a • x₁ + (1 - a) • x₂) - c = a • (x₁ - c) + (1 - a) • (x₂ - c) by module, cross2_add_right,
      cross2_smul_right, cross2_smul_right]
  have zero_of : ∀ w : Plane, (0 ≤ cross2 w (x₁ - P.v i)) → (0 ≤ cross2 w (x₂ - P.v i)) →
      cross2 w (x₁ - P.v i) = 0 ∧ cross2 w (x₂ - P.v i) = 0 := by
    intro w p1 p2
    have e := aff w (P.v i)
    rw [hv, sub_self, cross2_zero_right] at e
    have q1 := mul_nonneg ha.le p1
    have q2 := mul_nonneg hb.le p2
    have r1 : a * cross2 w (x₁ - P.v i) = 0 := by linarith
    have r2 : (1 - a) * cross2 w (x₂ - P.v i) = 0 := by linarith
    exact ⟨(mul_eq_zero.mp r1).resolve_left ha.ne', (mul_eq_zero.mp r2).resolve_left hb.ne'⟩
  have key : ∀ x : Plane, x ∈ P.carrier → cross2 (ee P i) (x - P.v i) = 0 → cross2 (ee P (i - 1)) (x - P.v i) = 0 →
      x = P.v i := by
    intro x _ E1 E2
    have hcc : cross2 (ee P (i - 1)) (ee P i) ≠ 0 := hc.ne'
    unfold cross2 at E1 E2 hcc
    have d0 : (x - P.v i) 0 = 0 := by
      have : (x - P.v i) 0 * ((ee P (i - 1)) 0 * (ee P i) 1 - (ee P (i - 1)) 1 * (ee P i) 0) = 0 := by
        linear_combination (-((ee P (i - 1)) 0)) * E1 + ((ee P i) 0) * E2
      exact (mul_eq_zero.mp this).resolve_right hcc
    have d1 : (x - P.v i) 1 = 0 := by
      have : (x - P.v i) 1 * ((ee P (i - 1)) 0 * (ee P i) 1 - (ee P (i - 1)) 1 * (ee P i) 0) = 0 := by
        linear_combination ((ee P i) 1) * E2 - ((ee P (i - 1)) 1) * E1
      exact (mul_eq_zero.mp this).resolve_right hcc
    ext j
    fin_cases j
    · have := d0; simp at this ⊢; linarith
    · have := d1; simp at this ⊢; linarith
  have n1 := zero_of (ee P i) (hx₁ i) (hx₂ i)
  have n2 := zero_of (ee P (i - 1)) (by rw [← s1]; exact hx₁ _) (by rw [← s1]; exact hx₂ _)
  exact ⟨key x₁ hx₁ n1.1 n2.1, key x₂ hx₂ n1.2 n2.2⟩

/-- **The extreme points of the filled strictly convex polygon are exactly its vertices.** -/
theorem extremePoints_carrier : P.carrier.extremePoints ℝ = Set.range P.v := by
  refine Set.Subset.antisymm (fun x hx => extreme_mem_range P P.three_le x hx) ?_
  rintro _ ⟨i, rfl⟩
  exact vertex_extreme P P.three_le i

end poly

/-- witness polygon: the triangle (0,0), (1,0), (0,1). -/
noncomputable def P0 : ConvPoly 3 where
  v := ![mkPt 0 0, mkPt 1 0, mkPt 0 1]
  three_le := le_rfl
  left := by
    intro i j hj1 hj2
    fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl hj1
      | (exfalso; exact hj2 (by decide))
      | (simp [cross2, mkPt_zero, mkPt_one] at hj1 hj2 ⊢ <;> norm_num)

theorem witness_extreme : P0.carrier.extremePoints ℝ = Set.range P0.v := extremePoints_carrier P0

theorem witness_nonempty : (P0.carrier.extremePoints ℝ).Nonempty := by
  rw [witness_extreme]; exact ⟨_, 0, rfl⟩

end Erdos634.Draft.LaczWrap2ExtPts

#print axioms Erdos634.Draft.LaczWrap2ExtPts.extremePoints_carrier
#print axioms Erdos634.Draft.LaczWrap2ExtPts.witness_nonempty
