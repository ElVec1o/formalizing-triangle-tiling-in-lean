import Erdos634.Draft.Wk58D

/-!
# Wk58D2: `ld_tri`, the labelled triangle piece (DCG 48 (2012), Theorem 2.1 (v) existence)

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  No label is raised by this file.
Credit: Miklos Laczkovich (Discrete Comput. Geom. 48 (2012) 330-372, p. 335); cover `Wk43E2.cover_R`; defect by `Wk58D.sum_triSet`.

`ld_tri` (`n >= 1`): `LD M0 {V + p u + q w : p, q >= 0, p + q <= n} (X |-> [V = X] - [V + n u = X])`, tiles = the `n^2` up/down cells with slots `(0,1,2)` = labels `(alpha, beta, gamma)`.
-/

open Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal.Thm21 Erdos634.TilePlacement Erdos634.Draft.Wk36 Erdos634.CertCoord Erdos634.Draft.Wk43

namespace Erdos634.Draft.Wk58

/-- the triangle region `{V + p u + q w : p, q >= 0, p + q <= n}`. -/
def triReg (u w V : Plane) (n : ℕ) : Set Plane := {x | ∃ p q : ℝ, x = pq V u w p q ∧ 0 ≤ p ∧ 0 ≤ q ∧ p + q ≤ n}

theorem triReg_cover {u w : Plane} (hK : 0 < cross2 u w) (V : Plane) (n : ℕ) (hn : 1 ≤ n) (x : Plane) (hx : x ∈ triReg u w V n) :
    ∃ c ∈ triSet n, x ∈ cset hK V c := by
  obtain ⟨p, q, rfl, hp, hq, hpq⟩ := hx
  have hD : ∀ j : Fin 3, ((![1, 0, -1] : Fin 3 → ℤ) j, (![0, -1, 1] : Fin 3 → ℤ) j) ∈ D6 := by
    intro j; fin_cases j <;> simp [D6]
  have hB : ∀ p q : ℝ, InR (![1, 0, -1] : Fin 3 → ℤ) (![0, -1, 1] : Fin 3 → ℤ) (![0, 0, -(n : ℤ)] : Fin 3 → ℤ) p q →
      |p| ≤ (n : ℕ) ∧ |q| ≤ (n : ℕ) := by
    intro p q h
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    simp at h0 h1 h2
    exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hst : ∃ p0 q0 : ℝ, ∀ j, ((![0, 0, -(n : ℤ)] : Fin 3 → ℤ) j : ℝ) <
      ((![1, 0, -1] : Fin 3 → ℤ) j : ℝ) * q0 - ((![0, -1, 1] : Fin 3 → ℤ) j : ℝ) * p0 := by
    refine ⟨(n : ℝ) / 4, (n : ℝ) / 4, fun j => ?_⟩
    fin_cases j <;> simp <;> linarith
  have hin : InR (![1, 0, -1] : Fin 3 → ℤ) (![0, -1, 1] : Fin 3 → ℤ) (![0, 0, -(n : ℤ)] : Fin 3 → ℤ) p q := by
    intro j
    fin_cases j <;> simp <;> linarith
  obtain ⟨cell, hcell, hineq⟩ := cover_R (![1, 0, -1] : Fin 3 → ℤ) (![0, -1, 1] : Fin 3 → ℤ) (![0, 0, -(n : ℤ)] : Fin 3 → ℤ) hD n hB hst p q hin
  rw [mem_cellsIn] at hcell
  obtain ⟨-, hOK⟩ := hcell
  refine ⟨cell, ?_, (mem_fcell hK V cell.1 cell.2.1 cell.2.2 p q).mpr hineq⟩
  obtain ⟨t, a, b⟩ := cell
  rw [mem_triSet]
  have o := fun j k => hOK j k
  cases t
  · have o00 := o 0 0
    have o01 := o 1 0
    have o10 := o 2 1
    have o21 := o 2 2
    simp [cvert] at o00 o01 o10 o21
    left
    refine ⟨rfl, ?_, ?_, ?_⟩ <;> simp only <;> omega
  · have o00 := o 0 0
    have o01 := o 1 2
    have o10 := o 2 1
    simp [cvert] at o00 o01 o10
    right
    refine ⟨rfl, ?_, ?_, ?_⟩ <;> simp only <;> omega

theorem ld_tri {u w : Plane} (hK : 0 < cross2 u w) (V : Plane) (M0 : Tri)
    (hu : ‖u‖ = dist (M0.pts 0) (M0.pts 1)) (hw : ‖w‖ = dist (M0.pts 0) (M0.pts 2))
    (huw : ‖u - w‖ = dist (M0.pts 1) (M0.pts 2)) (n : ℕ) (hn : 1 ≤ n) :
    LD M0 (triReg u w V n) (fun X => (if V = X then 1 else 0) - (if V + (n : ℝ) • u = X then 1 else 0)) := by
  classical
  have hl := ld_cells hK V M0 1 (by simpa using hu) (by simpa using hw) (by simpa using huw) (triSet n).toList
    ((triSet n).nodup_toList.imp (fun {c c'} h => disj_fcell hK V c c' h))
  refine LD.congr_d (LD.congr_R hl ?_) ?_
  · ext x
    simp only [Set.mem_iUnion, Finset.mem_toList, exists_prop]
    constructor
    · rintro ⟨c, hc, hx⟩
      obtain ⟨p, q, rfl⟩ := exists_pq hK V x
      have hineq := (mem_fcell hK V c.1 c.2.1 c.2.2 p q).mp hx
      refine ⟨p, q, rfl, ?_⟩
      rw [mem_triSet] at hc
      rcases hc with ⟨h1, ha, hb, hs⟩ | ⟨h1, ha, hb, hs⟩
      · rw [h1] at hineq
        simp only [cellIneq] at hineq
        have ha' : (0 : ℝ) ≤ c.2.1 := by exact_mod_cast ha
        have hb' : (0 : ℝ) ≤ c.2.2 := by exact_mod_cast hb
        have hs' : (c.2.1 : ℝ) + c.2.2 + 1 ≤ n := by exact_mod_cast hs
        refine ⟨by linarith [hineq.1], by linarith [hineq.2.1], by linarith [hineq.2.2]⟩
      · rw [h1] at hineq
        simp only [cellIneq] at hineq
        have ha' : (0 : ℝ) ≤ c.2.1 := by exact_mod_cast ha
        have hb' : (0 : ℝ) ≤ c.2.2 := by exact_mod_cast hb
        have hs' : (c.2.1 : ℝ) + c.2.2 + 2 ≤ n := by exact_mod_cast hs
        have hbox := cellIneq_box (t := true) (a := c.2.1) (b := c.2.2) hineq
        refine ⟨by linarith [hbox.1], by linarith [hbox.2.2.1], by linarith [hbox.2.1, hbox.2.2.2]⟩
    · intro hx
      obtain ⟨c, hc, hxc⟩ := triReg_cover hK V n hn x hx
      exact ⟨c, hc, hxc⟩
  · intro X
    show ((triSet n).toList.map (fun c => dcell u w V 1 c X)).sum = _
    rw [Finset.sum_map_toList, sum_triSet]
    have p0 : pq V u w ((0 : ℕ) : ℝ) ((0 : ℕ) : ℝ) = V := by simp [pq]
    have pn : pq V u w ((n : ℕ) : ℝ) ((0 : ℕ) : ℝ) = V + (n : ℝ) • u := by simp [pq]
    unfold fX
    rw [p0, pn]

end Erdos634.Draft.Wk58

#print axioms Erdos634.Draft.Wk58.ld_tri
