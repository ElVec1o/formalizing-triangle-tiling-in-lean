import Erdos634.Draft.BeesonL85F

/-!
# Beeson 1206.1974 v7, Lemma 7.2 (ii), BM-L75, STEP R4d(d): the in-degree of a node of the printed graph is at most 1 (`tail_unique`)

NOTE, UNAUDITED.  Credit: Michael Beeson (1206.1974 v7, Lemma 7.2 proof: "the in-degree of each node Q of Gamma_c is at most 1"; Def. 6.1), Beeson-Rosu, Zhang, Laczkovich, Paliy.  Formalization debt, not progress on the /goal outcomes.

`tail_opposite`: two links `X -> Y` and `X' -> Y` (`LinkCPrint`, Def. 6.1 as printed) with `X'` on the opposite side of `Y` from `X` cannot coexist.  Case `sigma' = sigma`: the first Side-1 tile at `Y` (vertex at `Y`) overlaps the pivot tile of
`X'Y`, which lies on the same side (vertex vs open edge of one tile).  Case `sigma' = !sigma`: the non-`c` end tile `E'` of `X'Y` is on Side 1 of `XY`; if it fits in `[X,Y]` it contradicts clause (i) (all supported Side-1 edges are `c`), otherwise
`X` lies in the open edge of `E'` while a Side-1 tile with a vertex at `X` overlaps it.
`tail_unique`: `LinkCPrint D c X Y` and `LinkCPrint D c X' Y` give `X = X'` (non-collinear: `tail_noncollinear`; same ray: `tail_same_ray` (left-maximality); opposite ray: `tail_opposite`).
-/

open Erdos634.Geometry Erdos634.Draft.BeesonL71 Erdos634.Draft.LaczFormal.Graph Erdos634.Draft.BeesonL83

namespace Erdos634.Draft.BeesonL85

variable {N : ℕ}

theorem crX_Y (X Y P : Plane) : cross (Y - X) (P - Y) = crX X Y P := by
  rw [crX_eq]
  have : P - Y = (P - X) - (Y - X) := by abel
  rw [this, cross_sub_vec]
  simp only [cross, PiLp.sub_apply]; ring

theorem crX_line {X Y P : Plane} {τ : ℝ} (h : P = X + τ • (Y - X)) : cross (Y - X) (P - X) = 0 := by
  subst h
  simp only [cross, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

theorem cross_add_vec (w a b : Plane) : cross w (a + b) = cross w a + cross w b := by
  have := (crossL w).map_add a b
  simpa using this

theorem tail_opposite (D : Dissection N) (c : ℝ) {X X' Y : Plane} (hL : LinkCPrint D c X Y)
    (hL' : LinkCPrint D c X' Y) {r : ℝ} (hr : 0 < r) (hX' : X' = Y + r • (Y - X)) : False := by
  obtain ⟨hInt, -, σ, a1, a2, b, -, -, -, -, -⟩ := hL
  obtain ⟨hInt', -, σ', -, -, -, -, -, e', -, piv'⟩ := hL'
  set w : Plane := Y - X with hw
  have hzero : ∀ {P : Plane}, crX X' Y P = 0 → crX X Y P = 0 := by
    intro P h
    rw [crX_opp X Y X' P hX'] at h
    exact (mul_eq_zero.mp h).resolve_left (by linarith)
  by_cases hσ : σ' = σ
  · -- Case A
    obtain ⟨iΔ, mΔ, hSΔ, hOΔ, hendΔ⟩ := a2
    obtain ⟨i'', m'', hO'', c1'', c2'', hY''⟩ := piv'
    have hO3 : OnSide D σ X Y i'' m'' := by
      have := (onSide_flip D (!σ') hr hX' i'' m'').mp hO''
      simpa [hσ] using this
    have c1 : cross w ((D.tile i'').pts (m'' + 1) - Y) = 0 := by rw [hw, crX_Y]; exact hzero c1''
    have c2 : cross w ((D.tile i'').pts (m'' + 2) - Y) = 0 := by rw [hw, crX_Y]; exact hzero c2''
    have hW : 0 < sgn σ * cross w ((D.tile i'').pts m'' - Y) := by rw [hw, crX_Y]; exact onSide_pos D hO3
    obtain ⟨V, hV, -, hv⟩ := vertex_dir (D.tile iΔ) mΔ Y hendΔ
    have hVseg : V ∈ segment ℝ X Y := by rcases hV with rfl | rfl; exacts [hSΔ.1, hSΔ.2]
    have hu : 0 < sgn σ * cross w ((V - Y) + ((D.tile iΔ).pts mΔ - Y)) := by
      rw [cross_add_vec, hw, crX_Y, crX_Y, crX_seg hVseg, zero_add]; exact onSide_pos D hOΔ
    obtain ⟨s0, hs0, hall⟩ := edge_cone (D.tile i'') m'' w _ Y (sgn σ) (sgn_cases σ) c1 c2 hW hY'' hu
    have hs : 0 < min s0 (1 / 4) := lt_min hs0 (by norm_num)
    have p1 := hall _ hs (min_le_left _ _)
    have p2 := hv _ hs (by have := min_le_right s0 (1 / 4 : ℝ); linarith)
    by_cases hii : iΔ = i''
    · subst hii
      rcases hendΔ with h | h
      · exact vertex_not_open (D.tile iΔ) (mΔ + 1) m'' (by rw [h]; exact hY'')
      · exact vertex_not_open (D.tile iΔ) (mΔ + 2) m'' (by rw [h]; exact hY'')
    · exact Set.disjoint_left.mp (D.interiors_disjoint hii) p2 p1
  · -- Case B
    have hσ' : σ' = !σ := by cases σ <;> cases σ' <;> simp_all
    obtain ⟨iE, mE, hOE, hnc, hex⟩ := e'
    have hOE' : OnSide D σ X Y iE mE := by
      have := (onSide_flip D σ' hr hX' iE mE).mp hOE
      simpa [hσ'] using this
    have hYX' : Y - X' = r • (X - Y) := by
      rw [hX', hw]; ext i; simp; ring
    obtain ⟨P', ρ, hρ, hP', hends⟩ : ∃ (P' : Plane) (ρ : ℝ), 0 < ρ ∧ P' = Y + ρ • (X - Y) ∧
        (((D.tile iE).pts (mE + 1) = Y ∧ (D.tile iE).pts (mE + 2) = P') ∨
          ((D.tile iE).pts (mE + 2) = Y ∧ (D.tile iE).pts (mE + 1) = P')) := by
      rcases hex with ⟨h1, t, ht, h2⟩ | ⟨h1, t, ht, h2⟩
      · refine ⟨(D.tile iE).pts (mE + 2), t * r, mul_pos ht hr, ?_, Or.inl ⟨h1, rfl⟩⟩
        rw [h2, hYX', smul_smul]
      · refine ⟨(D.tile iE).pts (mE + 1), t * r, mul_pos ht hr, ?_, Or.inr ⟨h1, rfl⟩⟩
        rw [h2, hYX', smul_smul]
    by_cases hρ1 : ρ ≤ 1
    · have hPseg : P' ∈ segment ℝ X Y := by
        refine ⟨ρ, 1 - ρ, hρ.le, by linarith, by ring, ?_⟩
        rw [hP']; ext i; simp; ring
      have hSupp : Supp D X Y iE mE := by
        rcases hends with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨by rw [h1]; exact right_mem_segment ℝ X Y, by rw [h2]; exact hPseg⟩
        · exact ⟨by rw [h2]; exact hPseg, by rw [h1]; exact right_mem_segment ℝ X Y⟩
      exact hnc (b iE mE hSupp hOE')
    · push_neg at hρ1
      obtain ⟨iτ, mτ, hSτ, hOτ, hendτ⟩ := a1
      have hXopen : X ∈ openSegment ℝ ((D.tile iE).pts (mE + 1)) ((D.tile iE).pts (mE + 2)) := by
        have h1ρ : 0 < 1 / ρ := by positivity
        have h2ρ : 1 / ρ < 1 := by rw [div_lt_one hρ]; exact hρ1
        have hXe : X = (1 / ρ) • P' + (1 - 1 / ρ) • Y := by
          rw [hP']; ext i; simp; field_simp; ring
        rcases hends with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2]; exact ⟨1 - 1 / ρ, 1 / ρ, by linarith, h1ρ, by ring, by rw [hXe]; abel⟩
        · rw [h1, h2]; exact ⟨1 / ρ, 1 - 1 / ρ, h1ρ, by linarith, by ring, hXe.symm⟩
      have hYl : cross w (Y - X) = 0 := by rw [hw]; simp only [cross, PiLp.sub_apply]; ring
      have hPl : cross w (P' - X) = 0 := crX_line (τ := 1 - ρ) (by rw [hP']; ext i; simp; ring)
      have c1 : cross w ((D.tile iE).pts (mE + 1) - X) = 0 := by
        rcases hends with ⟨h1, -⟩ | ⟨-, h2⟩
        · rw [h1]; exact hYl
        · rw [h2]; exact hPl
      have c2 : cross w ((D.tile iE).pts (mE + 2) - X) = 0 := by
        rcases hends with ⟨-, h2⟩ | ⟨h1, -⟩
        · rw [h2]; exact hPl
        · rw [h1]; exact hYl
      have hW : 0 < sgn σ * cross w ((D.tile iE).pts mE - X) := by rw [hw, ← crX_eq]; exact onSide_pos D hOE'
      obtain ⟨V, hV, -, hv⟩ := vertex_dir (D.tile iτ) mτ X hendτ
      have hVseg : V ∈ segment ℝ X Y := by rcases hV with rfl | rfl; exacts [hSτ.1, hSτ.2]
      have hu : 0 < sgn σ * cross w ((V - X) + ((D.tile iτ).pts mτ - X)) := by
        rw [cross_add_vec, hw, ← crX_eq, ← crX_eq, crX_seg hVseg, zero_add]; exact onSide_pos D hOτ
      obtain ⟨s0, hs0, hall⟩ := edge_cone (D.tile iE) mE w _ X (sgn σ) (sgn_cases σ) c1 c2 hW hXopen hu
      have hs : 0 < min s0 (1 / 4) := lt_min hs0 (by norm_num)
      have p1 := hall _ hs (min_le_left _ _)
      have p2 := hv _ hs (by have := min_le_right s0 (1 / 4 : ℝ); linarith)
      by_cases hii : iτ = iE
      · subst hii
        rcases hendτ with h | h
        · exact vertex_not_open (D.tile iτ) (mτ + 1) mE (by rw [h]; exact hXopen)
        · exact vertex_not_open (D.tile iτ) (mτ + 2) mE (by rw [h]; exact hXopen)
      · exact Set.disjoint_left.mp (D.interiors_disjoint hii) p2 p1

theorem tail_unique (D : Dissection N) (c : ℝ) {X X' Y : Plane} (hL : LinkCPrint D c X Y)
    (hL' : LinkCPrint D c X' Y) : X = X' := by
  by_cases hnc : cross (Y - X) (Y - X') = 0
  · have hI := hL.1
    have hI' := hL'.1
    have hw : Y - X ≠ 0 := sub_ne_zero.mpr hI.1.symm
    obtain ⟨t, ht⟩ := parallel_smul (Y - X) (Y - X') hnc hw
    have hX' : X' = Y + (-t) • (Y - X) := by
      rw [neg_smul, ← ht]; abel
    rcases lt_trichotomy t 0 with hlt | rfl | hgt
    · exact (tail_opposite D c hL hL' (r := -t) (by linarith) hX').elim
    · exfalso; apply hI'.1
      rw [hX']; simp
    · exact tail_same_ray D hI hI' hL.2.1 hL'.2.1 hgt (by rw [hX', neg_smul, ← smul_neg, neg_sub])
  · obtain ⟨-, -, σ, -, -, -, -, -, -, -, piv⟩ := hL
    obtain ⟨-, -, σ', -, -, -, -, -, -, -, piv'⟩ := hL'
    exact (tail_noncollinear D piv piv' hnc).elim

end Erdos634.Draft.BeesonL85

#print axioms Erdos634.Draft.BeesonL85.tail_opposite
#print axioms Erdos634.Draft.BeesonL85.tail_unique
