import Erdos634.Draft.L95CFig7SGen
import Erdos634.Draft.L95CFig7SNeg
import Erdos634.Draft.L95CFig7Bound

/-!
# L95C Fig7SIff: packaged iff for Fig. 7 second picture (Stage C5, 2026-10-26)

NOTE / UNAUDITED.  Credit: Laczkovich (Discrete Math. 140 (1995) 79-94, Thm 2.5, Fig. 7), Beeson, Beeson-Zhang, Zhang, Roșu, Paliy, Herdt, Mihaletzky.
GENERATED from scripts/iff7e.tpl.  The four pieces are the Mathlib sets `convexHull` of the vertex sets (raw coordinates `R7_*`, `r = sqrt 3`):
* piece 0: hull of ap L1 Z
* piece 1: hull of ap Z R
* piece 2: hull of B0 Zp R
* piece 3: hull of B0 Zp Z L1
**Theorem `fig7s_iff`**: for all `a, b > 0`, the four pieces have pairwise disjoint interiors iff `b <= a`; (b < a: full dissection of the target,
`L95CFig7SGen`; a = b: boundary, trapezoid has empty interior, three tiles tile the target, `L95CFig7Bound`; a < b: two pieces overlap, `L95CFig7SNeg`).
-/

namespace Erdos634.L95C.S7iff

open Erdos634.Geometry Erdos634.CertCoord Erdos634.CertGeom Erdos634.AreaDet Erdos634.L95C.Gen
open Erdos634.L95C

noncomputable def S (a b : ℝ) : Fin 4 → Set Plane
  | 0 => convexHull ℝ {pt (S7.R7_ap a b (Real.sqrt 3)), pt (S7.R7_L1 a b (Real.sqrt 3)), pt (S7.R7_Z a b (Real.sqrt 3))}
  | 1 => convexHull ℝ {pt (S7.R7_ap a b (Real.sqrt 3)), pt (S7.R7_Z a b (Real.sqrt 3)), pt (S7.R7_R a b (Real.sqrt 3))}
  | 2 => convexHull ℝ {pt (S7.R7_B0 a b (Real.sqrt 3)), pt (S7.R7_Zp a b (Real.sqrt 3)), pt (S7.R7_R a b (Real.sqrt 3))}
  | 3 => convexHull ℝ {pt (S7.R7_B0 a b (Real.sqrt 3)), pt (S7.R7_Zp a b (Real.sqrt 3)), pt (S7.R7_Z a b (Real.sqrt 3)), pt (S7.R7_L1 a b (Real.sqrt 3))}

theorem hull3 {p q r p' q' r' : P2} (h : 0 < D3 p q r) (hs : ({pt p', pt q', pt r'} : Set Plane) = {pt p, pt q, pt r}) :
    convexHull ℝ {pt p', pt q', pt r'} = (tri p q r h).carrier := by
  rw [carrier_tri, hs]

theorem sqrt3 : Real.sqrt 3 ^ 2 - 3 = 0 := by rw [Real.sq_sqrt (by norm_num)]; norm_num

/-- b < a: the four pieces are pairwise interior-disjoint (from the full dissection). -/
theorem closing_pairwise (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (hab : b < a) :
    Pairwise fun i j => Disjoint (interior (S a b i)) (interior (S a b j)) := by
  obtain ⟨P, h1, h2, ⟨-, hd⟩, -⟩ := S7.fig7s_closing a b ha hb hab
  have hr : Real.sqrt 3 = P.r := by
    have h0 := P.hr; have h3 := P.hr3
    have : P.r ^ 2 = Real.sqrt 3 ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; linarith
    exact ((sq_eq_sq₀ P.hr.le (Real.sqrt_nonneg 3)).mp this).symm
  subst h1 h2
  have e0 : S P.a P.b 0 = (S7.S7_tl P 0).carrier := by
    simp only [S]; rw [hr]; exact hull3 (S7.S7_pos P 0) (by ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] <;> tauto)
  have e1 : S P.a P.b 1 = (S7.S7_tl P 1).carrier := by
    simp only [S]; rw [hr]; exact hull3 (S7.S7_pos P 1) (by ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] <;> tauto)
  have e2 : S P.a P.b 2 = (S7.S7_tl P 2).carrier := by
    simp only [S]; rw [hr]; exact hull3 (S7.S7_pos P 2) (by ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] <;> tauto)
  have e3 : S P.a P.b 3 = (S7.S7_tl P 3).carrier ∪ (S7.S7_tl P 4).carrier := by
    have hs : ({pt (S7.R7_B0 P.a P.b P.r), pt (S7.R7_Zp P.a P.b P.r), pt (S7.R7_Z P.a P.b P.r), pt (S7.R7_L1 P.a P.b P.r)} : Set Plane) = {pt (S7.R7_B0 P.a P.b P.r), pt (S7.R7_Zp P.a P.b P.r), pt (S7.R7_Z P.a P.b P.r), pt (S7.R7_L1 P.a P.b P.r)} := by
      ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] <;> tauto
    simp only [S]; rw [hr, hs]
    exact hull_quad_eq (S7.S7_pos P 3) (S7.S7_pos P 4) (S7.S7_hB P) (S7.S7_hC P)
  have hcl : IsClosed (S7.S7_tl P 3).carrier := (S7.S7_tl P 3).isCompact.isClosed
  have d : ∀ i j : Fin 5, i ≠ j → Disjoint (interior (S7.S7_tl P i).carrier) (interior (S7.S7_tl P j).carrier) :=
    fun i j h => hd h
  have q3 : ∀ k : Fin 5, k = 0 ∨ k = 1 ∨ k = 2 →
      Disjoint (interior (S P.a P.b 3)) (interior (S7.S7_tl P k).carrier) := by
    intro k hk
    have hk1 : 3 ≠ k := by rcases hk with rfl | rfl | rfl <;> decide
    have hk2 : 4 ≠ k := by rcases hk with rfl | rfl | rfl <;> decide
    rw [e3]
    exact disjoint_interior_union' hcl (d _ _ hk1) (d _ _ hk2)
  intro i j hij
  match i, j, hij with
  | 0, 0, h => exact absurd rfl h
  | 0, 1, _ => rw [e0, e1]; exact d _ _ (by decide)
  | 0, 2, _ => rw [e0, e2]; exact d _ _ (by decide)
  | 0, 3, _ => rw [e0]; exact (q3 _ (by decide)).symm
  | 1, 0, _ => rw [e1, e0]; exact d _ _ (by decide)
  | 1, 1, h => exact absurd rfl h
  | 1, 2, _ => rw [e1, e2]; exact d _ _ (by decide)
  | 1, 3, _ => rw [e1]; exact (q3 _ (by decide)).symm
  | 2, 0, _ => rw [e2, e0]; exact d _ _ (by decide)
  | 2, 1, _ => rw [e2, e1]; exact d _ _ (by decide)
  | 2, 2, h => exact absurd rfl h
  | 2, 3, _ => rw [e2]; exact (q3 _ (by decide)).symm
  | 3, 0, _ => rw [e0]; exact q3 _ (by decide)
  | 3, 1, _ => rw [e1]; exact q3 _ (by decide)
  | 3, 2, _ => rw [e2]; exact q3 _ (by decide)
  | 3, 3, h => exact absurd rfl h

/-- a = b: the trapezoid hull has empty interior (its four points are collinear), the three tiles tile the target. -/
theorem boundary_pairwise (a : ℝ) (ha : 0 < a) :
    Pairwise fun i j => Disjoint (interior (S a a i)) (interior (S a a j)) := by
  have hr0 : (0:ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  let P : B7.Par := ⟨a, Real.sqrt 3, ha, hr0, sqrt3⟩
  have hd := (B7.B7S_tiling P).2
  have p_ap : S7.R7_ap a a (Real.sqrt 3) = B7.B7S_ap P := by
    refine Prod.ext ?_ ?_ <;> simp only [S7.R7_ap, B7.B7S_ap] <;> ring
  have p_L1 : S7.R7_L1 a a (Real.sqrt 3) = B7.B7S_L1 P := by
    refine Prod.ext ?_ ?_ <;> simp only [S7.R7_L1, B7.B7S_L1] <;> ring
  have p_Z : S7.R7_Z a a (Real.sqrt 3) = B7.B7S_Z P := by
    refine Prod.ext ?_ ?_ <;> simp only [S7.R7_Z, B7.B7S_Z] <;> ring
  have p_R : S7.R7_R a a (Real.sqrt 3) = B7.B7S_R P := by
    refine Prod.ext ?_ ?_ <;> simp only [S7.R7_R, B7.B7S_R] <;> ring
  have p_Zp : S7.R7_Zp a a (Real.sqrt 3) = B7.B7S_Z P := by
    refine Prod.ext ?_ ?_ <;> simp only [S7.R7_Zp, B7.B7S_Z] <;> ring
  have p_B0 : S7.R7_B0 a a (Real.sqrt 3) = B7.B7S_L1 P := by
    refine Prod.ext ?_ ?_ <;> simp only [S7.R7_B0, B7.B7S_L1] <;> ring
  have e0 : S a a 0 = (B7.B7S_tl P 0).carrier := by
    simp only [S]; rw [p_ap, p_L1, p_Z]; exact hull3 (B7.B7S_pos P 0) (by ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] <;> tauto)
  have e1 : S a a 1 = (B7.B7S_tl P 1).carrier := by
    simp only [S]; rw [p_ap, p_Z, p_R]; exact hull3 (B7.B7S_pos P 1) (by ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] <;> tauto)
  have e2 : S a a 2 = (B7.B7S_tl P 2).carrier := by
    simp only [S]; rw [p_B0, p_Zp, p_R]; exact hull3 (B7.B7S_pos P 2) (by ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] <;> tauto)
  have e3 : interior (S a a 3) = ∅ := by
    simp only [S]
    apply interior_hull_collinear_empty (p := S7.R7_Z a a (Real.sqrt 3)) (q := S7.R7_L1 a a (Real.sqrt 3)) (by right; simp only [S7.R7_Z, S7.R7_L1]; intro h; nlinarith [mul_pos (mul_pos ha ha) (mul_pos ha hr0)])
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> simp [xy_pt, D3, det3, S7.R7_B0, S7.R7_Zp, S7.R7_Z, S7.R7_L1] <;> ring
  intro i j hij
  match i, j, hij with
  | 0, 0, h => exact absurd rfl h
  | 0, 1, _ => rw [e0, e1]; exact hd (by decide)
  | 0, 2, _ => rw [e0, e2]; exact hd (by decide)
  | 0, 3, _ => rw [e3]; exact Set.disjoint_empty _
  | 1, 0, _ => rw [e1, e0]; exact hd (by decide)
  | 1, 1, h => exact absurd rfl h
  | 1, 2, _ => rw [e1, e2]; exact hd (by decide)
  | 1, 3, _ => rw [e3]; exact Set.disjoint_empty _
  | 2, 0, _ => rw [e2, e0]; exact hd (by decide)
  | 2, 1, _ => rw [e2, e1]; exact hd (by decide)
  | 2, 2, h => exact absurd rfl h
  | 2, 3, _ => rw [e3]; exact Set.disjoint_empty _
  | 3, 0, _ => rw [e3]; exact Set.empty_disjoint _
  | 3, 1, _ => rw [e3]; exact Set.empty_disjoint _
  | 3, 2, _ => rw [e3]; exact Set.empty_disjoint _
  | 3, 3, h => exact absurd rfl h

/-- a < b: pieces 3 and 0 overlap. -/
theorem neg_not_pairwise (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (hab : a < b) :
    ¬ Pairwise fun i j => Disjoint (interior (S a b i)) (interior (S a b j)) := by
  intro h
  have hr0 : (0:ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  let P : S7n.Par7s := ⟨a, b, Real.sqrt 3, ha, hb, hr0, sqrt3, by linarith⟩
  have := h (show (3 : Fin 4) ≠ 0 by decide)
  exact S7n.fig7s_overlap P this

theorem fig7s_iff (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (Pairwise fun i j => Disjoint (interior (S a b i)) (interior (S a b j))) ↔ b ≤ a := by
  rcases lt_trichotomy b a with h | h | h
  · exact ⟨fun _ => h.le, fun _ => closing_pairwise a b ha hb h⟩
  · subst h; exact ⟨fun _ => le_refl _, fun _ => boundary_pairwise b hb⟩
  · exact ⟨fun hp => absurd hp (neg_not_pairwise a b ha hb h), fun hle => absurd hle (not_le.mpr h)⟩

end Erdos634.L95C.S7iff
