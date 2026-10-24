import Mathlib
import Erdos634.CertCoord
import Erdos634.Draft.LaczComb2VC

/-!
# Laczkovich, Combinatorica 10 (1990), Theorem 2 (verbatim) -- part VD: ordinates on a supporting vertical line

NOTE, UNAUDITED.  Credit: Miklos Laczkovich (Combinatorica 10 (1990), Theorem 2), Beeson-Zhang.
Formalization debt, not progress on the /goal outcomes.

`vertical_line_in_field`: let `R` be a region dissection of a convex region with all tile abscissas and all tile slopes
in a field `F`, lying on one side of the vertical line `x = c`.  If one tile vertex on that line has its ordinate in
`F`, then every tile vertex on that line has its ordinate in `F`.  (This replaces the printed sentence "the vertical
tiles give v_0 in F_A", p.286.)
-/

namespace Erdos634.Laczkovich.LaczComb2V

open Erdos634.Geometry Erdos634.CertCoord Erdos634.RegionDissection
open Erdos634.Laczkovich.L1990F5 (SlopeIn)

variable {N : ℕ}

theorem core_gap (R : RegionDissection N) (hconv : Convex ℝ R.region) (F : Subfield ℝ)
    (hsl : ∀ i, SlopeIn F (R.tile i)) (hx : ∀ i k, (R.tile i).pts k 0 ∈ F)
    (σ c : ℝ) (hσ : σ ≠ 0) (hside : ∀ i k, 0 ≤ σ * ((R.tile i).pts k 0 - c))
    (S : Set ℝ) (hSdef : ∀ i k, (R.tile i).pts k 0 = c → (R.tile i).pts k 1 ∈ S)
    (hSmem : ∀ y ∈ S, ∃ j m, (R.tile j).pts m 0 = c ∧ (R.tile j).pts m 1 = y)
    (lo hi : ℝ) (hlh : lo < hi) (hno : ∀ y ∈ S, ¬ (lo < y ∧ y < hi)) (hlo : lo ∈ S) (hhi : hi ∈ S)
    (hdiff : lo ∈ F ↔ hi ∉ F) : False := by
  obtain ⟨j1, m1, h1x, h1y⟩ := hSmem lo hlo
  obtain ⟨j2, m2, h2x, h2y⟩ := hSmem hi hhi
  have hA := Erdos634.Laczkovich.L1990T1F.tile_vertex_mem_region R j1 m1
  have hB := Erdos634.Laczkovich.L1990T1F.tile_vertex_mem_region R j2 m2
  have hz := hconv hA hB (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
  have hz0 : ((1 / 2 : ℝ) • (R.tile j1).pts m1 + (1 / 2 : ℝ) • (R.tile j2).pts m2) 0 = c := by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, h1x, h2x]; ring
  have hz1 : ((1 / 2 : ℝ) • (R.tile j1).pts m1 + (1 / 2 : ℝ) • (R.tile j2).pts m2) 1 = (lo + hi) / 2 := by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, h1y, h2y]; ring
  rw [← R.covers] at hz
  obtain ⟨i, hzi⟩ := Set.mem_iUnion.mp hz
  obtain ⟨⟨k, hkx, hky⟩, ⟨l, hlx, hly⟩⟩ :=
    face_vertices (R.tile i) σ c hσ (hside i) S (hSdef i) lo hi hlh hno hzi hz0 hz1
  have hab : (R.tile i).pts k 1 < (R.tile i).pts l 1 := lt_of_le_of_lt hky (lt_of_lt_of_le hlh hly)
  have hkl : k ≠ l := by
    rintro rfl; exact lt_irrefl _ hab
  have hcl : (R.tile i).pts k 1 ∈ F ↔ (R.tile i).pts l 1 ∈ F :=
    ⟨fun h => tile_ord_class F _ (hsl i) (hx i) h l, fun h => tile_ord_class F _ (hsl i) (hx i) h k⟩
  have hA' : (R.tile j1).pts m1 ∈ (R.tile j1).carrier := subset_convexHull ℝ _ ⟨m1, rfl⟩
  have hB' : (R.tile j2).pts m2 ∈ (R.tile j2).carrier := subset_convexHull ℝ _ ⟨m2, rfl⟩
  rcases lt_or_eq_of_le hky with hlt | heq
  · -- ordinate of k below lo: the vertex A of lo lies inside the side [k, l]
    have hij : i ≠ j1 := by
      rintro rfl
      have hmk : m1 ≠ k := by
        rintro rfl; rw [h1y] at hlt; exact lt_irrefl _ hlt
      have hml : m1 ≠ l := by
        rintro rfl; rw [h1y] at hly; linarith
      exact tri_three_on_line (R.tile i) c hkl (Ne.symm hmk) (Ne.symm hml) hkx hlx h1x
    exact overlap_false R hij σ c hσ (hside i) (hside j1) hkx hlx rfl rfl hab hA' h1x
      ⟨by rw [h1y]; exact hlt, by rw [h1y]; linarith⟩
  · rcases lt_or_eq_of_le hly with hgt | heq2
    · have hij : i ≠ j2 := by
        rintro rfl
        have hmk : m2 ≠ k := by
          rintro rfl; rw [h2y] at hky; linarith
        have hml : m2 ≠ l := by
          rintro rfl; rw [h2y] at hgt; exact lt_irrefl _ hgt
        exact tri_three_on_line (R.tile i) c hkl (Ne.symm hmk) (Ne.symm hml) hkx hlx h2x
      exact overlap_false R hij σ c hσ (hside i) (hside j2) hkx hlx rfl rfl hab hB' h2x
        ⟨by rw [h2y]; linarith, by rw [h2y]; exact hgt⟩
    · -- the side is exactly [lo, hi]: both ends in the same class, contradiction
      rw [heq, ← heq2] at hcl
      tauto

/-- **Vertical line lemma.** -/
theorem vertical_line_in_field (R : RegionDissection N) (hconv : Convex ℝ R.region) (F : Subfield ℝ)
    (hsl : ∀ i, SlopeIn F (R.tile i)) (hx : ∀ i k, (R.tile i).pts k 0 ∈ F)
    (σ c : ℝ) (hσ : σ ≠ 0) (hside : ∀ i k, 0 ≤ σ * ((R.tile i).pts k 0 - c))
    (i0 : Fin N) (k0 : Fin 3) (h0x : (R.tile i0).pts k0 0 = c) (h0y : (R.tile i0).pts k0 1 ∈ F) :
    ∀ i k, (R.tile i).pts k 0 = c → (R.tile i).pts k 1 ∈ F := by
  classical
  set S : Set ℝ := {y | ∃ i k, (R.tile i).pts k 0 = c ∧ (R.tile i).pts k 1 = y} with hS
  have hSfin : S.Finite := by
    have : S ⊆ Set.range (fun q : Fin N × Fin 3 => (R.tile q.1).pts q.2 1) := by
      rintro y ⟨i, k, _, rfl⟩; exact ⟨(i, k), rfl⟩
    exact (Set.finite_range _).subset this
  by_contra hbad
  push Not at hbad
  obtain ⟨ib, kb, hbx, hby⟩ := hbad
  have hSdef : ∀ i k, (R.tile i).pts k 0 = c → (R.tile i).pts k 1 ∈ S := fun i k h => ⟨i, k, h, rfl⟩
  have hSmem : ∀ y ∈ S, ∃ j m, (R.tile j).pts m 0 = c ∧ (R.tile j).pts m 1 = y := fun y hy => hy
  have hGne : ({y | y ∈ S ∧ y ∈ F} : Set ℝ).Nonempty := ⟨_, hSdef i0 k0 h0x, h0y⟩
  have hBne : ({y | y ∈ S ∧ y ∉ F} : Set ℝ).Nonempty := ⟨_, hSdef ib kb hbx, hby⟩
  have hfin : (({y | y ∈ S ∧ y ∈ F} : Set ℝ) ×ˢ ({y | y ∈ S ∧ y ∉ F} : Set ℝ)).Finite :=
    (hSfin.subset (fun y hy => hy.1)).prod (hSfin.subset (fun y hy => hy.1))
  obtain ⟨⟨u, v⟩, ⟨hu, hv⟩, hmin⟩ := Set.exists_min_image _ (fun q : ℝ × ℝ => |q.1 - q.2|) hfin
    (hGne.prod hBne)
  have huv : u ≠ v := fun h => hv.2 (h ▸ hu.2)
  rcases lt_or_gt_of_ne huv with h | h
  · refine core_gap R hconv F hsl hx σ c hσ hside S hSdef hSmem u v h ?_ hu.1 hv.1 ⟨fun _ => hv.2, fun _ => hu.2⟩
    intro y hy ⟨h1, h2⟩
    by_cases hyF : y ∈ F
    · have := hmin (y, v) ⟨⟨hy, hyF⟩, hv⟩
      simp only at this
      rw [abs_of_neg (by linarith : u - v < 0), abs_of_neg (by linarith : y - v < 0)] at this
      linarith
    · have := hmin (u, y) ⟨hu, ⟨hy, hyF⟩⟩
      simp only at this
      rw [abs_of_neg (by linarith : u - v < 0), abs_of_neg (by linarith : u - y < 0)] at this
      linarith
  · refine core_gap R hconv F hsl hx σ c hσ hside S hSdef hSmem v u h ?_ hv.1 hu.1
      ⟨fun hh => absurd hh hv.2, fun hh => absurd hu.2 hh⟩
    intro y hy ⟨h1, h2⟩
    by_cases hyF : y ∈ F
    · have := hmin (y, v) ⟨⟨hy, hyF⟩, hv⟩
      simp only at this
      rw [abs_of_pos (by linarith : 0 < u - v), abs_of_pos (by linarith : 0 < y - v)] at this
      linarith
    · have := hmin (u, y) ⟨hu, ⟨hy, hyF⟩⟩
      simp only at this
      rw [abs_of_pos (by linarith : 0 < u - v), abs_of_pos (by linarith : 0 < u - y)] at this
      linarith

end Erdos634.Laczkovich.LaczComb2V

#print axioms Erdos634.Laczkovich.LaczComb2V.vertical_line_in_field
