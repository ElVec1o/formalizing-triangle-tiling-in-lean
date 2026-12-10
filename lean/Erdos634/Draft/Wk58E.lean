import Erdos634.Draft.Wk58D2

/-!
# Wk58E: the parallelogram piece: `P x Q` cells of a frame with slots `(beta, gamma, alpha)`, defect `-[g00] + [gP0] + [g0Q] - [gPQ]` (DCG 48 (2012), Theorem 2.1 (v) existence)

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  No label is raised by this file.
Credit: Miklos Laczkovich (Discrete Comput. Geom. 48 (2012) 330-372, pp. 334-335: the parallelogram `W' V_0 W V_k` of angles `beta` and `alpha + gamma`, tiled "by (i)").
The grid of `(i)` is regular for the split pair; here the UNSPLIT corner is `beta` (slot 0), so the labelling has `alpha` at slot 2 and the defect is nonzero exactly at the four corners
(the point the print does not state: the tile of (i) is used with roles `(alpha', beta', gamma') = (gamma, alpha, beta)`).

`ld_rect` (`P, Q >= 1`): `LD M0 {V + p u + q w : 0 <= p <= P, 0 <= q <= Q} d` with `d = -[V = X] + [V + P u = X] + [V + Q w = X] - [V + P u + Q w = X]`.
Slot `k` of every tile has label `finRotate 3 k` = `(beta, gamma, alpha)` for `k = 0, 1, 2`.
-/

open Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal.Thm21 Erdos634.TilePlacement Erdos634.Draft.Wk36 Erdos634.CertCoord Erdos634.Draft.Wk43

namespace Erdos634.Draft.Wk58

/-- the cells of the `P x Q` box (both an up and a down cell in each unit square). -/
def rectSet (P Q : ℕ) : Finset (Bool × ℤ × ℤ) :=
  ((Finset.range P) ×ˢ (Finset.range Q)).image (fun ab => upC ab.1 ab.2) ∪
  ((Finset.range P) ×ˢ (Finset.range Q)).image (fun ab => dnC ab.1 ab.2)

theorem mem_rectSet (P Q : ℕ) (c : Bool × ℤ × ℤ) :
    c ∈ rectSet P Q ↔ 0 ≤ c.2.1 ∧ c.2.1 + 1 ≤ P ∧ 0 ≤ c.2.2 ∧ c.2.2 + 1 ≤ Q := by
  obtain ⟨t, a, b⟩ := c
  simp only [rectSet, Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_range, upC, dnC, Prod.exists]
  constructor
  · rintro (⟨a', b', ⟨h1, h2⟩, h⟩ | ⟨a', b', ⟨h1, h2⟩, h⟩) <;>
    · simp only [Prod.mk.injEq] at h
      obtain ⟨-, h3, h4⟩ := h
      subst h3 h4
      refine ⟨by positivity, ?_, by positivity, ?_⟩ <;> exact_mod_cast (by omega : _ + 1 ≤ _)
  · rintro ⟨ha, hs, hb, ht⟩
    obtain ⟨a', rfl⟩ := Int.eq_ofNat_of_zero_le ha
    obtain ⟨b', rfl⟩ := Int.eq_ofNat_of_zero_le hb
    cases t
    · left; exact ⟨a', b', ⟨by omega, by omega⟩, rfl⟩
    · right; exact ⟨a', b', ⟨by omega, by omega⟩, rfl⟩

/-- slot labels `(beta, gamma, alpha)`: `finRotate 3 : k |-> k + 1`. -/
theorem fr_symm0 : (finRotate 3).symm 0 = 2 := by decide
theorem fr_symm1 : (finRotate 3).symm 1 = 0 := by decide

theorem dcell_up_R {u w : Plane} (V X : Plane) (a b : ℕ) :
    dcell u w V (finRotate 3) (upC a b) X = fX u w V X a (b + 1) - fX u w V X a b := by
  unfold dcell fX upC sPt svert
  rw [fr_symm0, fr_symm1]
  simp

theorem dcell_dn_R {u w : Plane} (V X : Plane) (a b : ℕ) :
    dcell u w V (finRotate 3) (dnC a b) X = fX u w V X (a + 1) b - fX u w V X (a + 1) (b + 1) := by
  unfold dcell fX dnC sPt svert
  rw [fr_symm0, fr_symm1]
  simp

theorem sum_rectSet {u w : Plane} (V X : Plane) (P Q : ℕ) :
    ∑ c ∈ rectSet P Q, dcell u w V (finRotate 3) c X =
      fX u w V X 0 Q - fX u w V X P Q + fX u w V X P 0 - fX u w V X 0 0 := by
  have hdisj : Disjoint (((Finset.range P) ×ˢ (Finset.range Q)).image (fun ab => upC ab.1 ab.2))
      (((Finset.range P) ×ˢ (Finset.range Q)).image (fun ab => dnC ab.1 ab.2)) := by
    rw [Finset.disjoint_left]
    intro c hc hc'
    simp only [Finset.mem_image, upC, dnC] at hc hc'
    obtain ⟨⟨a, b⟩, -, rfl⟩ := hc
    obtain ⟨⟨a', b'⟩, -, h⟩ := hc'
    simp at h
  unfold rectSet
  rw [Finset.sum_union hdisj, Finset.sum_image, Finset.sum_image]
  · simp only [dcell_up_R, dcell_dn_R]
    rw [Finset.sum_product, Finset.sum_product]
    have s1 : ∀ a ∈ Finset.range P, ∑ b ∈ Finset.range Q, (fX u w V X a (b + 1) - fX u w V X a b) =
        fX u w V X a Q - fX u w V X a 0 := fun a _ => Finset.sum_range_sub (fun b => fX u w V X a b) Q
    have s2 : ∀ a ∈ Finset.range P, ∑ b ∈ Finset.range Q, (fX u w V X (a + 1) b - fX u w V X (a + 1) (b + 1)) =
        fX u w V X (a + 1) 0 - fX u w V X (a + 1) Q := fun a _ => Finset.sum_range_sub' (fun b => fX u w V X (a + 1) b) Q
    rw [Finset.sum_congr rfl s1, Finset.sum_congr rfl s2]
    have t1 : ∑ a ∈ Finset.range P, (fX u w V X a Q - fX u w V X a 0) +
        ∑ a ∈ Finset.range P, (fX u w V X (a + 1) 0 - fX u w V X (a + 1) Q) =
        ∑ a ∈ Finset.range P, ((fX u w V X a Q - fX u w V X (a + 1) Q) + (fX u w V X (a + 1) 0 - fX u w V X a 0)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => by ring
    rw [t1, Finset.sum_add_distrib, Finset.sum_range_sub' (fun a => fX u w V X a Q) P,
      Finset.sum_range_sub (fun a => fX u w V X a 0) P]
    ring
  · intro x _ y _ h
    simp [dnC] at h
    exact Prod.ext h.1 h.2
  · intro x _ y _ h
    simp [upC] at h
    exact Prod.ext h.1 h.2

/-- the box region. -/
def rectReg (u w V : Plane) (P Q : ℕ) : Set Plane := {x | ∃ p q : ℝ, x = pq V u w p q ∧ 0 ≤ p ∧ p ≤ P ∧ 0 ≤ q ∧ q ≤ Q}

theorem rect_cover {u w : Plane} (hK : 0 < cross2 u w) (V : Plane) (P Q : ℕ) (hP : 1 ≤ P) (hQ : 1 ≤ Q) (x : Plane)
    (hx : x ∈ rectReg u w V P Q) : ∃ c ∈ rectSet P Q, x ∈ cset hK V c := by
  obtain ⟨p, q, rfl, hp0, hp1, hq0, hq1⟩ := hx
  have hD : ∀ j : Fin 4, ((![1, 0, 0, -1] : Fin 4 → ℤ) j, (![0, -1, 1, 0] : Fin 4 → ℤ) j) ∈ D6 := by
    intro j; fin_cases j <;> simp [D6]
  have hB : ∀ p q : ℝ, InR (![1, 0, 0, -1] : Fin 4 → ℤ) (![0, -1, 1, 0] : Fin 4 → ℤ) (![0, 0, -(P : ℤ), -(Q : ℤ)] : Fin 4 → ℤ) p q →
      |p| ≤ ((P + Q : ℕ) : ℝ) ∧ |q| ≤ ((P + Q : ℕ) : ℝ) := by
    intro p q h
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    have h3 := h 3
    simp at h0 h1 h2 h3
    push_cast
    have hP' : (0 : ℝ) ≤ P := by positivity
    have hQ' : (0 : ℝ) ≤ Q := by positivity
    exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  have hP' : (1 : ℝ) ≤ P := by exact_mod_cast hP
  have hQ' : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hst : ∃ p0 q0 : ℝ, ∀ j, ((![0, 0, -(P : ℤ), -(Q : ℤ)] : Fin 4 → ℤ) j : ℝ) <
      ((![1, 0, 0, -1] : Fin 4 → ℤ) j : ℝ) * q0 - ((![0, -1, 1, 0] : Fin 4 → ℤ) j : ℝ) * p0 := by
    refine ⟨(P : ℝ) / 2, (Q : ℝ) / 2, fun j => ?_⟩
    fin_cases j <;> simp <;> linarith
  have hin : InR (![1, 0, 0, -1] : Fin 4 → ℤ) (![0, -1, 1, 0] : Fin 4 → ℤ) (![0, 0, -(P : ℤ), -(Q : ℤ)] : Fin 4 → ℤ) p q := by
    intro j
    fin_cases j <;> simp <;> linarith
  obtain ⟨cell, hcell, hineq⟩ := cover_R (![1, 0, 0, -1] : Fin 4 → ℤ) (![0, -1, 1, 0] : Fin 4 → ℤ)
    (![0, 0, -(P : ℤ), -(Q : ℤ)] : Fin 4 → ℤ) hD (P + Q) hB hst p q hin
  rw [mem_cellsIn] at hcell
  obtain ⟨-, hOK⟩ := hcell
  refine ⟨cell, ?_, (mem_fcell hK V cell.1 cell.2.1 cell.2.2 p q).mpr hineq⟩
  obtain ⟨t, a, b⟩ := cell
  rw [mem_rectSet]
  have o := fun j k => hOK j k
  cases t
  · have o00 := o 0 0
    have o01 := o 1 0
    have o10 := o 2 1
    have o21 := o 3 2
    simp [cvert] at o00 o01 o10 o21
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only <;> omega
  · have o00 := o 0 0
    have o01 := o 1 2
    have o10 := o 2 0
    have o21 := o 3 1
    simp [cvert] at o00 o01 o10 o21
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only <;> omega

theorem ld_rect {u w : Plane} (hK : 0 < cross2 u w) (V : Plane) (M0 : Tri)
    (hu : ‖u‖ = dist (M0.pts 1) (M0.pts 2)) (hw : ‖w‖ = dist (M0.pts 1) (M0.pts 0))
    (huw : ‖u - w‖ = dist (M0.pts 2) (M0.pts 0)) (P Q : ℕ) (hP : 1 ≤ P) (hQ : 1 ≤ Q) :
    LD M0 (rectReg u w V P Q) (fun X =>
      (if V + (Q : ℝ) • w = X then 1 else 0) - (if V + (P : ℝ) • u + (Q : ℝ) • w = X then 1 else 0) +
        (if V + (P : ℝ) • u = X then 1 else 0) - (if V = X then 1 else 0)) := by
  classical
  have hl := ld_cells hK V M0 (finRotate 3) hu hw huw (rectSet P Q).toList
    ((rectSet P Q).nodup_toList.imp (fun {c c'} h => disj_fcell hK V c c' h))
  refine LD.congr_d (LD.congr_R hl ?_) ?_
  · ext x
    simp only [Set.mem_iUnion, Finset.mem_toList, exists_prop]
    constructor
    · rintro ⟨c, hc, hx⟩
      obtain ⟨p, q, rfl⟩ := exists_pq hK V x
      have hineq := (mem_fcell hK V c.1 c.2.1 c.2.2 p q).mp hx
      refine ⟨p, q, rfl, ?_⟩
      rw [mem_rectSet] at hc
      obtain ⟨ha, hs, hb, ht⟩ := hc
      have ha' : (0 : ℝ) ≤ c.2.1 := by exact_mod_cast ha
      have hb' : (0 : ℝ) ≤ c.2.2 := by exact_mod_cast hb
      have hs' : (c.2.1 : ℝ) + 1 ≤ P := by exact_mod_cast hs
      have ht' : (c.2.2 : ℝ) + 1 ≤ Q := by exact_mod_cast ht
      have hbox := cellIneq_box hineq
      exact ⟨by linarith [hbox.1], by linarith [hbox.2.1], by linarith [hbox.2.2.1], by linarith [hbox.2.2.2]⟩
    · intro hx
      obtain ⟨c, hc, hxc⟩ := rect_cover hK V P Q hP hQ x hx
      exact ⟨c, hc, hxc⟩
  · intro X
    show ((rectSet P Q).toList.map (fun c => dcell u w V (finRotate 3) c X)).sum = _
    rw [Finset.sum_map_toList, sum_rectSet]
    have p00 : pq V u w ((0 : ℕ) : ℝ) ((0 : ℕ) : ℝ) = V := by simp [pq]
    have p0Q : pq V u w ((0 : ℕ) : ℝ) ((Q : ℕ) : ℝ) = V + (Q : ℝ) • w := by simp [pq]
    have pP0 : pq V u w ((P : ℕ) : ℝ) ((0 : ℕ) : ℝ) = V + (P : ℝ) • u := by simp [pq]
    have pPQ : pq V u w ((P : ℕ) : ℝ) ((Q : ℕ) : ℝ) = V + (P : ℝ) • u + (Q : ℝ) • w := by simp [pq]
    unfold fX
    rw [p00, p0Q, pP0, pPQ]

end Erdos634.Draft.Wk58

#print axioms Erdos634.Draft.Wk58.ld_rect
