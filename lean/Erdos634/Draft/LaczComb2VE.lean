import Mathlib
import Erdos634.CertCoord
import Erdos634.Draft.LaczComb2VD

/-!
# Laczkovich, Combinatorica 10 (1990), Theorem 2 (verbatim) -- part VE: the normalising frame

NOTE, UNAUDITED.  Credit: Miklos Laczkovich (Combinatorica 10 (1990), Theorem 2), Beeson-Zhang.
Formalization debt, not progress on the /goal outcomes.

Printed (p.286): "Since K is convex, there is a rotation R such that R(K) satisfies (i) and lies in the half-plane
x >= 0.  Then there is a homothetic transformation H such that HR(K) satisfies both (i) and (ii)."
Here: for an extreme point `p` of a convex region dissected into triangles there is a similarity
`E x = M (x - p)`, `M = [[a, b], [-b, a]]`, under which all tile vertices have abscissa in `[0, 1]`,
the abscissa `1` is attained, and some tile vertex `t` lies on the line `x = 0` above or below the origin `E p`.
The edge through `p` comes from the boundary connectivity lemma `conn` (the supporting line through `p` and a second
exposed point).
-/

namespace Erdos634.Laczkovich.LaczComb2V

open Erdos634.Geometry Erdos634.CertCoord Erdos634.RegionDissection

variable {N : ℕ}

/-- The set of all tile vertices. -/
def tilePts (R : RegionDissection N) : Set Plane :=
  Set.range fun q : Fin N × Fin 3 => (R.tile q.1).pts q.2

theorem tilePts_finite (R : RegionDissection N) : (tilePts R).Finite := Set.finite_range _

theorem mem_tilePts (R : RegionDissection N) (i : Fin N) (k : Fin 3) : (R.tile i).pts k ∈ tilePts R :=
  ⟨(i, k), rfl⟩

theorem region_eq_hull (R : RegionDissection N) (hconv : Convex ℝ R.region) :
    R.region = convexHull ℝ (tilePts R) := by
  apply Set.Subset.antisymm
  · rw [← R.covers]
    refine Set.iUnion_subset (fun i => ?_)
    show convexHull ℝ (Set.range (R.tile i).pts) ⊆ _
    exact convexHull_mono (by rintro _ ⟨k, rfl⟩; exact mem_tilePts R i k)
  · exact convexHull_min (by rintro _ ⟨q, rfl⟩; exact Erdos634.Laczkovich.L1990T1F.tile_vertex_mem_region R q.1 q.2)
      hconv

theorem expo_ne (P : Set Plane) (hP : P.Finite) {p x : Plane} (hx : x ∈ P) (hxp : x ≠ p) :
    ∃ u ∈ Expo P, u ≠ p := by
  obtain ⟨u, huP, hu⟩ := Set.exists_max_image P (fun y => dp (x - p) y) hP ⟨x, hx⟩
  have hd : x - p ≠ 0 := sub_ne_zero.mpr hxp
  refine ⟨u, ⟨x - p, hd, huP, hu⟩, ?_⟩
  rintro rfl
  have h1 := hu x hx
  have hpos := Erdos634.Laczkovich.L1990T1E.sq_pos_of_ne_zero hd
  simp only [dp, PiLp.sub_apply] at h1 hpos
  nlinarith

/-- Not all tile vertices lie on a line through a given base point with direction `u ≠ 0`. -/
theorem exists_off_line (R : RegionDissection N) (i : Fin N) {u : Plane} (hu : u ≠ 0) (p : Plane) :
    ∃ k, cross u ((R.tile i).pts k - p) ≠ 0 := by
  by_contra h
  push Not at h
  apply (R.tile i).det_ne_zero
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have hpos := Erdos634.Laczkovich.L1990T1E.sq_pos_of_ne_zero hu
  simp only [cross, PiLp.sub_apply] at h0 h1 h2
  unfold Tri.det
  simp only [PiLp.sub_apply]
  set w1x := (R.tile i).pts 1 0 - (R.tile i).pts 0 0
  set w1y := (R.tile i).pts 1 1 - (R.tile i).pts 0 1
  set w2x := (R.tile i).pts 2 0 - (R.tile i).pts 0 0
  set w2y := (R.tile i).pts 2 1 - (R.tile i).pts 0 1
  have e1 : u 0 * w1y - u 1 * w1x = 0 := by simp only [w1x, w1y]; linarith
  have e2 : u 0 * w2y - u 1 * w2x = 0 := by simp only [w2x, w2y]; linarith
  have k0 : u 0 * (w1x * w2y - w1y * w2x) = 0 := by linear_combination w1x * e2 - w2x * e1
  have k1 : u 1 * (w1x * w2y - w1y * w2x) = 0 := by linear_combination w1y * e2 - w2y * e1
  by_contra hne
  have hc : w1x * w2y - w1y * w2x ≠ 0 := hne
  have a0 : u 0 = 0 := by
    rcases mul_eq_zero.mp k0 with h | h
    · exact h
    · exact absurd h hc
  have a1 : u 1 = 0 := by
    rcases mul_eq_zero.mp k1 with h | h
    · exact h
    · exact absurd h hc
  rw [a0, a1] at hpos
  norm_num at hpos

/-- **The normalising frame.**  -/
theorem frame_exists (R : RegionDissection N) (hconv : Convex ℝ R.region) (p : Plane)
    (hp : p ∈ (R.region).extremePoints ℝ) :
    ∃ (a b : ℝ) (hab : a ^ 2 + b ^ 2 ≠ 0) (t : Plane), p ∈ tilePts R ∧ t ∈ tilePts R ∧
      (∀ x ∈ tilePts R, 0 ≤ (simE p a b hab x) 0 ∧ (simE p a b hab x) 0 ≤ 1) ∧
      (∃ x1 ∈ tilePts R, (simE p a b hab x1) 0 = 1) ∧
      (simE p a b hab t) 0 = 0 ∧ (simE p a b hab t) 1 ≠ 0 := by
  have hP := tilePts_finite R
  rw [region_eq_hull R hconv] at hp
  have hpP : p ∈ tilePts R := extremePoints_convexHull_subset hp
  obtain ⟨⟨i, k⟩, hik⟩ := hpP
  have hx : (R.tile i).pts (k + 1) ∈ tilePts R := mem_tilePts R i (k + 1)
  have hxp : (R.tile i).pts (k + 1) ≠ p := by
    have hik' : (R.tile i).pts k = p := hik
    rw [← hik']
    have key : ∀ k : Fin 3, k + 1 ≠ k := by decide
    exact (R.tile i).indep.injective.ne (key k)
  have hpE : p ∈ Expo (tilePts R) := expo_of_extreme _ hP p hp ⟨_, hx, hxp⟩
  obtain ⟨u1, hu1, hu1p⟩ := expo_ne _ hP hx hxp
  obtain ⟨d, hd0, s, hs, t, ht, hms, hmt⟩ :=
    conn (tilePts R) hP {p} (by simpa using hpE) ⟨p, rfl⟩ ⟨u1, hu1, by simpa using hu1p⟩
  have hsp : s = p := hs
  subst hsp
  have htP : t ∈ tilePts R := hmt.1
  have htp : t ≠ s := by simpa using ht.2
  have hdt : dp d t = dp d s := le_antisymm (hms.2 t htP) (hmt.2 s hms.1)
  set u : Plane := t - s with hu
  have hu0 : u ≠ 0 := sub_ne_zero.mpr htp
  have hdu : u 0 * d 0 + u 1 * d 1 = 0 := by
    have : dp d t - dp d s = 0 := by rw [hdt]; ring
    simp only [dp, hu, PiLp.sub_apply] at this ⊢
    linarith
  have hupos := Erdos634.Laczkovich.L1990T1E.sq_pos_of_ne_zero hu0
  have hdpos := Erdos634.Laczkovich.L1990T1E.sq_pos_of_ne_zero hd0
  set δ : ℝ := u 0 * d 1 - u 1 * d 0 with hδ
  have hδne : δ ≠ 0 := by
    intro h
    have : δ ^ 2 = (u 0 ^ 2 + u 1 ^ 2) * (d 0 ^ 2 + d 1 ^ 2) := by
      simp only [hδ]; linear_combination (-(u 0 * d 0 + u 1 * d 1)) * hdu
    rw [h] at this
    have := mul_pos hupos hdpos
    nlinarith
  -- the functional ell(x) = cross u (x - s)
  set ℓ : Plane → ℝ := fun x => u 0 * (x 1 - s 1) - u 1 * (x 0 - s 0) with hℓ
  have hid : ∀ x : Plane, (u 0 ^ 2 + u 1 ^ 2) * (dp d x - dp d s) = ℓ x * δ := by
    intro x
    simp only [hℓ, hδ, dp]
    linear_combination ((u 0 * (x 0 - s 0) + u 1 * (x 1 - s 1))) * hdu
  set lam : Plane → ℝ := fun x => -δ * ℓ x with hlam
  have hlam_nn : ∀ x ∈ tilePts R, 0 ≤ lam x := by
    intro x hx
    have h1 := hms.2 x hx
    have h2 := hid x
    have h3 : ℓ x * δ ≤ 0 := by
      rw [← h2]
      exact mul_nonpos_of_nonneg_of_nonpos hupos.le (by linarith)
    simp only [hlam]; linarith
  obtain ⟨x1, hx1P, hx1⟩ := Set.exists_max_image (tilePts R) lam hP ⟨s, hmt.1 |> fun _ => hms.1⟩
  -- lam x1 > 0
  obtain ⟨k0, hk0⟩ := exists_off_line R i hu0 s
  have hlam_pos : 0 < lam x1 := by
    have h1 : 0 ≤ lam ((R.tile i).pts k0) := hlam_nn _ (mem_tilePts R i k0)
    have h2 : lam ((R.tile i).pts k0) ≠ 0 := by
      simp only [hlam, hℓ]
      intro h
      rcases mul_eq_zero.mp h with h | h
      · exact hδne (by linarith)
      · exact hk0 (by simp only [cross, PiLp.sub_apply]; linarith)
    exact lt_of_lt_of_le (lt_of_le_of_ne h1 (Ne.symm h2)) (hx1 _ (mem_tilePts R i k0))
  have hm : ℓ x1 ≠ 0 := by
    intro h; simp only [hlam, h, mul_zero] at hlam_pos; exact lt_irrefl _ hlam_pos
  set m : ℝ := ℓ x1 with hmdef
  have hab : (-u 1 / m) ^ 2 + (u 0 / m) ^ 2 ≠ 0 := by
    have : (-u 1 / m) ^ 2 + (u 0 / m) ^ 2 = (u 0 ^ 2 + u 1 ^ 2) / m ^ 2 := by
      field_simp
      ring
    rw [this]
    exact div_ne_zero hupos.ne' (pow_ne_zero 2 hm)
  have hX : ∀ x : Plane, (simE s (-u 1 / m) (u 0 / m) hab x) 0 = ℓ x / m := by
    intro x
    rw [simE_apply, mkPt_zero]
    simp only [hℓ]
    field_simp
    ring
  refine ⟨-u 1 / m, u 0 / m, hab, t, hms.1, htP, ?_, ⟨x1, hx1P, ?_⟩, ?_, ?_⟩
  · intro x hx
    rw [hX]
    have hq : ℓ x / m = lam x / lam x1 := by
      simp only [hlam]
      rw [mul_div_mul_left _ _ (neg_ne_zero.mpr hδne)]
    rw [hq]
    exact ⟨div_nonneg (hlam_nn x hx) hlam_pos.le, (div_le_one hlam_pos).mpr (hx1 x hx)⟩
  · rw [hX]; exact div_self hm
  · rw [hX]
    have : ℓ t = 0 := by simp only [hℓ, hu, PiLp.sub_apply]; ring
    rw [this]; simp
  · rw [simE_apply, mkPt_one]
    have e : -(u 0 / m) * (t 0 - s 0) + (-u 1 / m) * (t 1 - s 1) = -(u 0 ^ 2 + u 1 ^ 2) / m := by
      simp only [hu, PiLp.sub_apply]
      field_simp
      ring
    rw [e]
    exact div_ne_zero (by linarith) hm

end Erdos634.Laczkovich.LaczComb2V

#print axioms Erdos634.Laczkovich.LaczComb2V.frame_exists
