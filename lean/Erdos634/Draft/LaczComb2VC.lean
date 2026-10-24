import Mathlib
import Erdos634.CertCoord
import Erdos634.Draft.LaczComb2VB

/-!
# Laczkovich, Combinatorica 10 (1990), Theorem 2 (verbatim) -- part VC: tiles on a vertical supporting line

NOTE, UNAUDITED.  Credit: Miklos Laczkovich (Combinatorica 10 (1990), Theorem 2), Beeson-Zhang.
Formalization debt, not progress on the /goal outcomes.

Tile-level facts for the ordinates of the vertices on a vertical side (the "vertical tiles" step of the printed
proof, p.286):
* `tile_ord_class`: in a tile with slopes and abscissas in `F`, one ordinate in `F` puts all three in `F`;
* `face_vertices`: a point of a tile on a supporting vertical line lies on the side spanned by the vertices there;
* `overlap_false`: two tiles with disjoint interiors cannot both reach a vertical side through a common interior
  point (separation theorem);
* `vertical_line_in_field`: if one tile vertex on a supporting vertical line has its ordinate in `F`, then all do.
-/

namespace Erdos634.Laczkovich.LaczComb2V

open Erdos634.Geometry Erdos634.CertCoord Erdos634.RegionDissection
open Erdos634.Laczkovich.L1990F5 (SlopeIn)

variable {N : ℕ}

theorem tri_not_all_x_eq (T : Tri) (c : ℝ) : ¬ ∀ m, T.pts m 0 = c := by
  intro h
  apply T.det_ne_zero
  unfold Tri.det
  simp only [PiLp.sub_apply, h]
  ring

theorem ord_step (F : Subfield ℝ) (T : Tri) (hsl : SlopeIn F T) (hx : ∀ k, T.pts k 0 ∈ F) {j k : Fin 3}
    (hne : T.pts j 0 ≠ T.pts k 0) (hj : T.pts j 1 ∈ F) : T.pts k 1 ∈ F := by
  have hs : (T.pts j 1 - T.pts k 1) / (T.pts j 0 - T.pts k 0) ∈ F := hsl j k hne
  have hd : T.pts j 0 - T.pts k 0 ≠ 0 := sub_ne_zero.mpr hne
  have h : T.pts k 1 = T.pts j 1 - ((T.pts j 1 - T.pts k 1) / (T.pts j 0 - T.pts k 0)) *
      (T.pts j 0 - T.pts k 0) := by
    rw [div_mul_cancel₀ _ hd]; ring
  rw [h]
  exact F.sub_mem hj (F.mul_mem hs (F.sub_mem (hx j) (hx k)))

/-- One ordinate in `F` puts all three ordinates of a tile in `F`. -/
theorem tile_ord_class (F : Subfield ℝ) (T : Tri) (hsl : SlopeIn F T) (hx : ∀ k, T.pts k 0 ∈ F)
    {j : Fin 3} (hj : T.pts j 1 ∈ F) (k : Fin 3) : T.pts k 1 ∈ F := by
  by_cases hk : T.pts k 0 = T.pts j 0
  · obtain ⟨m, hm⟩ : ∃ m, T.pts m 0 ≠ T.pts j 0 := by
      by_contra h
      push Not at h
      exact tri_not_all_x_eq T (T.pts j 0) h
    have hm1 : T.pts m 1 ∈ F := ord_step F T hsl hx (Ne.symm hm) hj
    exact ord_step F T hsl hx (by rw [hk]; exact hm) hm1
  · exact ord_step F T hsl hx (Ne.symm hk) hj

/-- Positive barycentric weight at a point of the tile on the supporting line forces the vertex onto the line. -/
theorem face_pos (T : Tri) (σ c : ℝ) (hσ : σ ≠ 0) (hside : ∀ k, 0 ≤ σ * (T.pts k 0 - c)) {z : Plane}
    (hz : z ∈ T.carrier) (hz0 : z 0 = c) (k : Fin 3) (hk : 0 < T.basis.coord k z) : T.pts k 0 = c := by
  rw [Tri.carrier_eq_nonneg_coord] at hz
  have hsum : ∑ i, T.basis.coord i z = 1 := T.basis.sum_coord_apply_eq_one z
  have hy : ∑ i, T.basis.coord i z • T.pts i = z := T.basis.linear_combination_coord_eq_self z
  simp only [Fin.sum_univ_three] at hsum hy
  have h0 := congrArg (fun v : Plane => v 0) hy
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h0
  have n0 : 0 ≤ T.basis.coord 0 z * (σ * (T.pts 0 0 - c)) := mul_nonneg (hz 0) (hside 0)
  have n1 : 0 ≤ T.basis.coord 1 z * (σ * (T.pts 1 0 - c)) := mul_nonneg (hz 1) (hside 1)
  have n2 : 0 ≤ T.basis.coord 2 z * (σ * (T.pts 2 0 - c)) := mul_nonneg (hz 2) (hside 2)
  have e : T.basis.coord 0 z * (σ * (T.pts 0 0 - c)) + T.basis.coord 1 z * (σ * (T.pts 1 0 - c))
      + T.basis.coord 2 z * (σ * (T.pts 2 0 - c)) = 0 := by
    have : T.basis.coord 0 z * (σ * (T.pts 0 0 - c)) + T.basis.coord 1 z * (σ * (T.pts 1 0 - c))
      + T.basis.coord 2 z * (σ * (T.pts 2 0 - c)) = σ * ((T.basis.coord 0 z * T.pts 0 0
        + T.basis.coord 1 z * T.pts 1 0 + T.basis.coord 2 z * T.pts 2 0) - c *
        (T.basis.coord 0 z + T.basis.coord 1 z + T.basis.coord 2 z)) := by ring
    rw [this, hsum, h0, hz0]; ring
  have key : ∀ (l x : ℝ), 0 < l → l * (σ * (x - c)) = 0 → x = c := by
    intro l x hl h
    rcases mul_eq_zero.mp h with h1 | h1
    · exact absurd h1 hl.ne'
    · rcases mul_eq_zero.mp h1 with h2 | h2
      · exact absurd h2 hσ
      · linarith
  fin_cases k
  · exact key _ _ hk (by simp only [Fin.zero_eta]; linarith)
  · exact key _ _ hk (by simp only [Fin.mk_one]; linarith)
  · exact key _ _ hk (by simp only [Fin.reduceFinMk]; linarith)

theorem tri_three_on_line (T : Tri) (c : ℝ) {k l m : Fin 3} (hkl : k ≠ l) (hkm : k ≠ m) (hlm : l ≠ m)
    (hk : T.pts k 0 = c) (hl : T.pts l 0 = c) (hm : T.pts m 0 = c) : False := by
  have hall : ∀ k l m : Fin 3, k ≠ l → k ≠ m → l ≠ m → ∀ j, j = k ∨ j = l ∨ j = m := by decide
  apply tri_not_all_x_eq T c
  intro j
  rcases hall k l m hkl hkm hlm j with rfl | rfl | rfl
  · exact hk
  · exact hl
  · exact hm

/-- The two vertices of the tile flanking a gap of the set `S` of ordinates on the supporting line. -/
theorem face_vertices (T : Tri) (σ c : ℝ) (hσ : σ ≠ 0) (hside : ∀ k, 0 ≤ σ * (T.pts k 0 - c))
    (S : Set ℝ) (hS : ∀ k, T.pts k 0 = c → T.pts k 1 ∈ S) (lo hi : ℝ) (hlh : lo < hi)
    (hno : ∀ y ∈ S, ¬ (lo < y ∧ y < hi)) {z : Plane} (hz : z ∈ T.carrier) (hz0 : z 0 = c)
    (hz1 : z 1 = (lo + hi) / 2) :
    (∃ k, T.pts k 0 = c ∧ T.pts k 1 ≤ lo) ∧ (∃ l, T.pts l 0 = c ∧ hi ≤ T.pts l 1) := by
  have hpos := face_pos T σ c hσ hside hz hz0
  rw [Tri.carrier_eq_nonneg_coord] at hz
  have hsum : ∑ i, T.basis.coord i z = 1 := T.basis.sum_coord_apply_eq_one z
  have hy : ∑ i, T.basis.coord i z • T.pts i = z := T.basis.linear_combination_coord_eq_self z
  have h1 : z 1 = ∑ i, T.basis.coord i z * T.pts i 1 := by
    have := congrArg (fun v : Plane => v 1) hy
    simp only [Fin.sum_univ_three, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at this ⊢
    exact this.symm
  constructor
  · by_contra h
    push Not at h
    have hk : ∀ i, hi * T.basis.coord i z ≤ T.basis.coord i z * T.pts i 1 := by
      intro i
      rcases (hz i).lt_or_eq with hp | hp
      · have hx := hpos i hp
        have hlo := h i hx
        have hSi := hS i hx
        have : hi ≤ T.pts i 1 := by
          by_contra hlt
          push Not at hlt
          exact hno _ hSi ⟨hlo, hlt⟩
        nlinarith
      · rw [← hp]; simp
    have : hi * 1 ≤ z 1 := by
      rw [h1, ← hsum, Finset.mul_sum]
      exact Finset.sum_le_sum (fun i _ => hk i)
    linarith
  · by_contra h
    push Not at h
    have hk : ∀ i, T.basis.coord i z * T.pts i 1 ≤ lo * T.basis.coord i z := by
      intro i
      rcases (hz i).lt_or_eq with hp | hp
      · have hx := hpos i hp
        have hhi := h i hx
        have hSi := hS i hx
        have : T.pts i 1 ≤ lo := by
          by_contra hlt
          push Not at hlt
          exact hno _ hSi ⟨hlt, hhi⟩
        nlinarith
      · rw [← hp]; simp
    have : z 1 ≤ lo * 1 := by
      rw [h1, ← hsum, Finset.mul_sum]
      exact Finset.sum_le_sum (fun i _ => hk i)
    linarith

theorem carrier_closure_le (T : Tri) (f : Plane →L[ℝ] ℝ) (u : ℝ)
    (h : ∀ a ∈ interior T.carrier, f a < u) : ∀ x ∈ T.carrier, f x ≤ u := by
  intro x hx
  have hcl : closure (interior T.carrier) = T.carrier := by
    rw [T.convex.closure_interior_eq_closure_of_nonempty_interior (Tri.interior_nonempty T)]
    exact T.isCompact.isClosed.closure_eq
  have hx' : x ∈ closure (interior T.carrier) := by rw [hcl]; exact hx
  have hclosed : IsClosed {y : Plane | f y ≤ u} := isClosed_le f.continuous continuous_const
  exact closure_minimal (fun a ha => (h a ha).le) hclosed hx'

theorem carrier_closure_ge (T : Tri) (f : Plane →L[ℝ] ℝ) (u : ℝ)
    (h : ∀ a ∈ interior T.carrier, u ≤ f a) : ∀ x ∈ T.carrier, u ≤ f x := by
  intro x hx
  have hcl : closure (interior T.carrier) = T.carrier := by
    rw [T.convex.closure_interior_eq_closure_of_nonempty_interior (Tri.interior_nonempty T)]
    exact T.isCompact.isClosed.closure_eq
  have hx' : x ∈ closure (interior T.carrier) := by rw [hcl]; exact hx
  have hclosed : IsClosed {y : Plane | u ≤ f y} := isClosed_le continuous_const f.continuous
  exact closure_minimal (fun a ha => h a ha) hclosed hx'

/-- **Two tiles with disjoint interiors cannot reach a vertical side through a common interior point.** -/
theorem overlap_false (R : RegionDissection N) {i j : Fin N} (hij : i ≠ j) (σ c : ℝ) (hσ : σ ≠ 0)
    (hsI : ∀ k, 0 ≤ σ * ((R.tile i).pts k 0 - c)) (hsJ : ∀ k, 0 ≤ σ * ((R.tile j).pts k 0 - c))
    {k l : Fin 3} (hk : (R.tile i).pts k 0 = c) (hl : (R.tile i).pts l 0 = c) {a b : ℝ}
    (ha : (R.tile i).pts k 1 = a) (hb : (R.tile i).pts l 1 = b) (hab : a < b)
    {Z : Plane} (hZ : Z ∈ (R.tile j).carrier) (hZ0 : Z 0 = c) (hZ1 : a < Z 1 ∧ Z 1 < b) : False := by
  have hdisj := R.interiors_disjoint hij
  obtain ⟨f, u, hf1, hf2⟩ := geometric_hahn_banach_open (R.tile i).convex.interior isOpen_interior
    (R.tile j).convex.interior hdisj
  have hfi := carrier_closure_le (R.tile i) f u hf1
  have hfj := carrier_closure_ge (R.tile j) f u hf2
  obtain ⟨d, hd⟩ := exists_vec f
  have hkmem : (R.tile i).pts k ∈ (R.tile i).carrier := subset_convexHull ℝ _ ⟨k, rfl⟩
  have hlmem : (R.tile i).pts l ∈ (R.tile i).carrier := subset_convexHull ℝ _ ⟨l, rfl⟩
  have hfk := hfi _ hkmem
  have hfl := hfi _ hlmem
  have hfZ := hfj _ hZ
  -- Z lies on the segment [pts k, pts l]
  set τ : ℝ := (Z 1 - a) / (b - a) with hτ
  have hba : 0 < b - a := by linarith
  have hτ0 : 0 < τ := div_pos (by linarith [hZ1.1]) hba
  have hτ1 : τ < 1 := by rw [hτ, div_lt_one hba]; linarith [hZ1.2]
  have hZeq : Z = (1 - τ) • (R.tile i).pts k + τ • (R.tile i).pts l := by
    ext m; fin_cases m
    · simp [hk, hl, hZ0]
      linarith [hk, hl]
    · simp [ha, hb, hτ]
      field_simp
      ring
  have hZin : Z ∈ (R.tile i).carrier := by
    rw [hZeq]
    exact (R.tile i).convex hkmem hlmem (by linarith) hτ0.le (by ring)
  have hfZ' := hfi _ hZin
  have hfZeq : f Z = (1 - τ) * f ((R.tile i).pts k) + τ * f ((R.tile i).pts l) := by
    rw [hZeq, map_add, map_smul, map_smul]; simp
  have hu : f ((R.tile i).pts k) = u ∧ f ((R.tile i).pts l) = u := by
    constructor <;> nlinarith [mul_pos hτ0 (sub_pos.mpr hτ1)]
  -- d 1 = 0
  have hd1 : d 1 = 0 := by
    have e1 : f ((R.tile i).pts k) = f ((R.tile i).pts l) := by rw [hu.1, hu.2]
    rw [hd, hd] at e1
    simp only [dp, hk, hl, ha, hb] at e1
    have : d 1 * (a - b) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · exact h
    · linarith
  have hu0 : u = d 0 * c := by
    have := hu.1
    rw [hd] at this
    simp only [dp, hk, ha, hd1] at this
    linarith
  obtain ⟨m, hm⟩ : ∃ m, (R.tile i).pts m 0 ≠ c := by
    by_contra h; push Not at h; exact tri_not_all_x_eq _ c h
  obtain ⟨m', hm'⟩ : ∃ m, (R.tile j).pts m 0 ≠ c := by
    by_contra h; push Not at h; exact tri_not_all_x_eq _ c h
  have hsm : 0 < σ * ((R.tile i).pts m 0 - c) :=
    lt_of_le_of_ne (hsI m) (fun h => hm (by
      have := h.symm
      rcases mul_eq_zero.mp this with h1 | h1
      · exact absurd h1 hσ
      · linarith))
  have hsm' : 0 < σ * ((R.tile j).pts m' 0 - c) :=
    lt_of_le_of_ne (hsJ m') (fun h => hm' (by
      have := h.symm
      rcases mul_eq_zero.mp this with h1 | h1
      · exact absurd h1 hσ
      · linarith))
  have fm := hfi _ (subset_convexHull ℝ _ ⟨m, rfl⟩ : (R.tile i).pts m ∈ (R.tile i).carrier)
  have fm' := hfj _ (subset_convexHull ℝ _ ⟨m', rfl⟩ : (R.tile j).pts m' ∈ (R.tile j).carrier)
  rw [hd] at fm fm'
  simp only [dp, hd1, zero_mul, add_zero] at fm fm'
  have h1 : d 0 * ((R.tile i).pts m 0 - c) ≤ 0 := by rw [hu0] at fm; linarith
  have h2 : 0 ≤ d 0 * ((R.tile j).pts m' 0 - c) := by rw [hu0] at fm'; linarith
  have k1 : (d 0 * ((R.tile i).pts m 0 - c)) * (σ * ((R.tile j).pts m' 0 - c)) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg h1 hsm'.le
  have k2 : 0 ≤ (d 0 * ((R.tile j).pts m' 0 - c)) * (σ * ((R.tile i).pts m 0 - c)) :=
    mul_nonneg h2 hsm.le
  have hz : (d 0 * ((R.tile i).pts m 0 - c)) * (σ * ((R.tile j).pts m' 0 - c)) = 0 := by
    apply le_antisymm k1
    have eq : (d 0 * ((R.tile j).pts m' 0 - c)) * (σ * ((R.tile i).pts m 0 - c)) =
        (d 0 * ((R.tile i).pts m 0 - c)) * (σ * ((R.tile j).pts m' 0 - c)) := by ring
    rw [← eq]; exact k2
  have hne : (σ * ((R.tile i).pts m 0 - c)) * ((R.tile j).pts m' 0 - c) ≠ 0 :=
    mul_ne_zero hsm.ne' (sub_ne_zero.mpr hm')
  have hd0 : d 0 = 0 := by
    have : d 0 * ((σ * ((R.tile i).pts m 0 - c)) * ((R.tile j).pts m' 0 - c)) = 0 := by
      linear_combination hz
    rcases mul_eq_zero.mp this with h | h
    · exact h
    · exact absurd h hne
  obtain ⟨q, hq⟩ := Tri.interior_nonempty (R.tile i)
  have := hf1 q hq
  rw [hd] at this
  simp only [dp, hd0, hd1, zero_mul, add_zero] at this
  rw [hu0, hd0] at this
  simp at this

end Erdos634.Laczkovich.LaczComb2V

#print axioms Erdos634.Laczkovich.LaczComb2V.overlap_false
