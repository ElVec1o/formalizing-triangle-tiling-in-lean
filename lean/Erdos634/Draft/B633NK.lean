import Mathlib
import Erdos634.Draft.B633NI

/-!
# B633N batch K: Theorem 32 of Beeson-Laczkovich-Zhang (Erdos 633, arXiv 2604.03609 v3): the tile is unique except in two exceptional families

SUPERSEDED (2026-10-26, audit gap G8): the existence halves "modulo `E19 E20 E21`" are unconditional as `B633EG.thm32_exist1_unc`, `thm32_exist2_unc` (and `B633NL7.thm32_exist2_noinc` without `hinc`); statements below kept unchanged.

NOTE, UNAUDITED.  Credit: Michael Beeson, Miklos Laczkovich, Yan X. Zhang (Thm 32); Laczkovich (DM 140 Thm 4.1 via `thm11`); Zhang (Thm 8 via `comm_of_zhang`); Beeson-Rosu, Roșu, Paliy, Herdt.
Formalization debt, not progress on the /goal outcomes.  UNCONDITIONAL (no elliptic-curve hypothesis).

`thm32_unique`: let `D, D'` be two NON-reptile `CongruentDissection`s of triangles with the same angles (`T` non-isosceles).  Then their tiles have the same angles, OR the pair is exceptional:
(1) `T = (A, B, pi/3)`, `A < B`, `sqrt 3 tan(A/4)` rational, and the tiles are `(A/2, B/2, 2pi/3)` and `(A, pi/3 - A, 2pi/3)` (in either order); or
(2) `T = (A, 2A, pi - 3A)`, `sin(A/2)` and `sqrt 3 tan(A/2)` rational, and the tiles are `(A, pi/3 - A, 2pi/3)` and `(A, (pi - 3A)/2, (pi + A)/2)` (in either order).
This is the printed Thm 32 (1), (2) ("those are the only such tiles") and (3) (otherwise the tile is unique).  PRINTED SLIP: part (2) prints the second tile as `(alpha, (2/3) beta, gamma)`; the proof gives
`beta' = (3/2) beta`, i.e. `(A, (pi - 3A)/2, (pi + A)/2)`.  The existence half of (1), (2) is `B633NH.prop26_printed`/`prop31_printed` and `prop27_printed`/`prop28_printed` (modulo `E19 E20 E21`);
the "T matches exactly one row" statement of (3) is not formalized separately (it is implied by the uniqueness of the tile).
The proof is a 216-branch linear-arithmetic case analysis (6 shapes x 6 shapes x 6 orderings, generated), 202 branches contradict the linear independence of the tile angles `Inc`, 14 are consistent.
-/

open Real Erdos634.Geometry
open Erdos634.Draft.B633ND Erdos634.Draft.B633NH Erdos634.LaczL35 Erdos634.Draft.BeesonOther633A Erdos634.Draft.BeesonOther633B Erdos634.Draft.BeesonOther633C Erdos634.Draft.BeesonOther633F
  Erdos634.Draft.BeesonOther633G Erdos634.Draft.BeesonOther633I Erdos634.Draft.B633NC Erdos634.Draft.B633NF

namespace Erdos634.Draft.B633NK

variable {N N' : ℕ}

theorem pair_perm' {x y u v : ℝ} (h : [x, y].Perm [u, v]) : (x = u ∧ y = v) ∨ (x = v ∧ y = u) := pair_perm h

theorem perm3_eqs {x1 x2 x3 y1 y2 y3 : ℝ} (h : [x1, x2, x3].Perm [y1, y2, y3]) :
    (x1 = y1 ∧ x2 = y2 ∧ x3 = y3) ∨ (x1 = y1 ∧ x2 = y3 ∧ x3 = y2) ∨ (x1 = y2 ∧ x2 = y1 ∧ x3 = y3) ∨
    (x1 = y2 ∧ x2 = y3 ∧ x3 = y1) ∨ (x1 = y3 ∧ x2 = y1 ∧ x3 = y2) ∨ (x1 = y3 ∧ x2 = y2 ∧ x3 = y1) := by
  have hx : x1 ∈ [y1, y2, y3] := h.subset (by simp)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with h0 | h0 | h0
  · rw [h0] at h
    have h2 := (List.perm_cons _).mp h
    rcases pair_perm' h2 with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact Or.inl ⟨h0, e1, e2⟩
    · exact Or.inr (Or.inl ⟨h0, e1, e2⟩)
  · rw [h0] at h
    have h' : [y2, y1, y3].Perm [y1, y2, y3] := List.Perm.swap y1 y2 [y3]
    have h2 := (List.perm_cons y2).mp (h.trans h'.symm)
    rcases pair_perm' h2 with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact Or.inr (Or.inr (Or.inl ⟨h0, e1, e2⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h0, e1, e2⟩)))
  · rw [h0] at h
    have h' : [y3, y1, y2].Perm [y1, y2, y3] :=
      (List.Perm.swap y1 y3 [y2]).trans (List.Perm.cons y1 (List.Perm.swap y2 y3 []))
    have h2 := (List.perm_cons y3).mp (h.trans h'.symm)
    rcases pair_perm' h2 with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h0, e1, e2⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h0, e1, e2⟩))))

/-- Data of a non-reptile tiling of a non-isosceles triangle. -/
theorem getdata (D : CongruentDissection N)
    (hniso : ∀ i j, i ≠ j → D.target.angleAt i ≠ D.target.angleAt j)
    (hnr : ¬ [D.target.angleAt 0, D.target.angleAt 1, D.target.angleAt 2].Perm
      [D.model.angleAt 0, D.model.angleAt 1, D.model.angleAt 2]) :
    ∃ α β : ℝ, 0 < α ∧ 0 < β ∧ 0 < π - α - β ∧ Inc α β ∧
      [α, β, π - α - β].Perm [D.model.angleAt 0, D.model.angleAt 1, D.model.angleAt 2] ∧
      Thm11Shapes α β [D.target.angleAt 0, D.target.angleAt 1, D.target.angleAt 2] ∧ Comm α β := by
  have hpi := pi_pos
  rcases thm11 (Erdos634.Draft.LaczFormal4.toSimRD D.toRegion) D.target rfl hniso
      (fun hall => thm5_bridge D hniso hall) with h | ⟨α, β, hirr, hinc, sh, hp⟩
  · exact absurd h hnr
  have hp : [α, β, π - α - β].Perm [D.model.angleAt 0, D.model.angleAt 1, D.model.angleAt 2] := hp
  have mem : ∀ x ∈ [α, β, π - α - β], 0 < x := by
    intro x hx
    have := hp.subset hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with h | h | h <;> rw [h] <;> exact Erdos634.MarchFlank.cornerAngle_pos D.model _
  have hα : 0 < α := mem α (by simp)
  have hβ : 0 < β := mem β (by simp)
  have hγ : 0 < π - α - β := mem _ (by simp)
  have hrelAny : 3 * α + 2 * β = π ∨ 3 * α + 3 * β = π := by
    rcases sh with ⟨hr, -⟩ | ⟨hr, -⟩
    exacts [Or.inl hr, Or.inr hr]
  have hR : α ≠ π / 2 ∧ β ≠ π / 2 ∧ π - α - β ≠ π / 2 := by
    rcases hrelAny with hr | hr
    · refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> linarith
    · refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> linarith
  exact ⟨α, β, hα, hβ, hγ, hinc, hp, sh, comm_of_zhang D α β hp hirr hnr hR⟩

theorem nodup_of_noniso {T U : Erdos634.Geometry.Tri}
    (hniso : ∀ i j, i ≠ j → T.angleAt i ≠ T.angleAt j)
    (hp : [T.angleAt 0, T.angleAt 1, T.angleAt 2].Perm [U.angleAt 0, U.angleAt 1, U.angleAt 2]) :
    ∀ i j, i ≠ j → U.angleAt i ≠ U.angleAt j := by
  have hnd : [T.angleAt 0, T.angleAt 1, T.angleAt 2].Nodup := by
    refine List.nodup_cons.2 ⟨?_, List.nodup_cons.2 ⟨?_, List.nodup_cons.2 ⟨by simp, List.nodup_nil⟩⟩⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨hniso 0 1 (by decide), hniso 0 2 (by decide)⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      exact hniso 1 2 (by decide)
  have hnd' := hp.nodup_iff.mp hnd
  obtain ⟨hA, hB⟩ := List.nodup_cons.1 hnd'
  obtain ⟨hB1, -⟩ := List.nodup_cons.1 hB
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hA hB1
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp at hij ⊢
  · exact hA.1
  · exact hA.2
  · exact fun h => hA.1 h.symm
  · exact hB1
  · exact fun h => hA.2 h.symm
  · exact fun h => hB1 h.symm

/-- The exceptional pairs of tiles. -/
def Exc (L M M' : List ℝ) : Prop :=
  (∃ A B : ℝ, [A, B, π / 3].Perm L ∧ A < B ∧ Cond2 (A / 2) ∧
    (([A / 2, B / 2, 2 * π / 3].Perm M ∧ [A, π / 3 - A, 2 * π / 3].Perm M') ∨
     ([A, π / 3 - A, 2 * π / 3].Perm M ∧ [A / 2, B / 2, 2 * π / 3].Perm M'))) ∨
  (∃ A : ℝ, [A, 2 * A, π - 3 * A].Perm L ∧ (∃ q : ℚ, sin (A / 2) = q) ∧ Cond2 A ∧
    (([A, π / 3 - A, 2 * π / 3].Perm M ∧ [A, (π - 3 * A) / 2, (π + A) / 2].Perm M') ∨
     ([A, (π - 3 * A) / 2, (π + A) / 2].Perm M ∧ [A, π / 3 - A, 2 * π / 3].Perm M')))

theorem cond2_g2 {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hs : α + β = π / 3) (h : Comm α β) : Cond2 α := by
  have hpi := pi_pos
  exact (prop10_cond_iff hα (by linarith)).mp ((prop10_comm_iff (Or.inl hs)).mp h)

theorem sinhalf_g1 {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < π - α - β) (hrel : 3 * α + 2 * β = π)
    (hComm : Comm α β) : ∃ q : ℚ, sin (α / 2) = q := by
  obtain ⟨⟨q1, h1⟩, ⟨q2, h2⟩⟩ := hComm
  have hsγ : 0 < sin (π - α - β) := Real.sin_pos_of_pos_of_lt_pi hγ (by linarith)
  have hsa : (q1 : ℝ) * sin (π - α - β) = 1 * sin α := by rw [h1]; field_simp
  have hsb : (q2 : ℝ) * sin (π - α - β) = 1 * sin β := by rw [h2]; field_simp
  exact (prop9 hα hβ one_pos hrel hsa hsb).mp ⟨⟨q1, by simp⟩, ⟨q2, by simp⟩⟩


theorem perm_conv {a b c a2 b2 c2 : ℝ} {M : List ℝ} (h : [a, b, c].Perm M) (e1 : a = a2) (e2 : b = b2) (e3 : c = c2) :
    [a2, b2, c2].Perm M := by rw [← e1, ← e2, ← e3]; exact h

theorem perm_sw {a b c : ℝ} {M : List ℝ} (h : [a, b, c].Perm M) : [b, a, c].Perm M :=
  (List.Perm.swap a b [c]).trans h

theorem same_cl {M M' : List ℝ} {α β α' β' : ℝ} (hmod : [α, β, π - α - β].Perm M)
    (hmod' : [α', β', π - α' - β'].Perm M') (h1 : α' = α) (h2 : β' = β) : M.Perm M' := by
  rw [h1, h2] at hmod'
  exact hmod.symm.trans hmod'

theorem swap_cl {M M' : List ℝ} {α β α' β' : ℝ} (hmod : [α, β, π - α - β].Perm M)
    (hmod' : [α', β', π - α' - β'].Perm M') (h1 : α' = β) (h2 : β' = α) : M.Perm M' := by
  rw [h1, h2] at hmod'
  have e : π - β - α = π - α - β := by ring
  rw [e] at hmod'
  exact hmod.symm.trans ((List.Perm.swap β α [π - α - β]).trans hmod')

theorem exc1_r {L M M' : List ℝ} (A B : ℝ) (hL : [A, B, π / 3].Perm L) (hAB : A < B) (hc : Cond2 (A / 2))
    (hM : [A, π / 3 - A, 2 * π / 3].Perm M) (hM' : [A / 2, B / 2, 2 * π / 3].Perm M') : Exc L M M' :=
  Or.inl ⟨A, B, hL, hAB, hc, Or.inr ⟨hM, hM'⟩⟩

theorem exc1_l {L M M' : List ℝ} (A B : ℝ) (hL : [A, B, π / 3].Perm L) (hAB : A < B) (hc : Cond2 (A / 2))
    (hM : [A / 2, B / 2, 2 * π / 3].Perm M) (hM' : [A, π / 3 - A, 2 * π / 3].Perm M') : Exc L M M' :=
  Or.inl ⟨A, B, hL, hAB, hc, Or.inl ⟨hM, hM'⟩⟩

theorem exc2_l {L M M' : List ℝ} (A : ℝ) (hL : [A, 2 * A, π - 3 * A].Perm L) (hq : ∃ q : ℚ, sin (A / 2) = q)
    (hc : Cond2 A) (hM : [A, π / 3 - A, 2 * π / 3].Perm M) (hM' : [A, (π - 3 * A) / 2, (π + A) / 2].Perm M') :
    Exc L M M' := Or.inr ⟨A, hL, hq, hc, Or.inl ⟨hM, hM'⟩⟩

theorem exc2_r {L M M' : List ℝ} (A : ℝ) (hL : [A, 2 * A, π - 3 * A].Perm L) (hq : ∃ q : ℚ, sin (A / 2) = q)
    (hc : Cond2 A) (hM : [A, (π - 3 * A) / 2, (π + A) / 2].Perm M) (hM' : [A, π / 3 - A, 2 * π / 3].Perm M') :
    Exc L M M' := Or.inr ⟨A, hL, hq, hc, Or.inr ⟨hM, hM'⟩⟩

theorem thm32_unique (D : CongruentDissection N) (D' : CongruentDissection N')
    (hniso : ∀ i j, i ≠ j → D.target.angleAt i ≠ D.target.angleAt j)
    (hLL' : [D.target.angleAt 0, D.target.angleAt 1, D.target.angleAt 2].Perm
      [D'.target.angleAt 0, D'.target.angleAt 1, D'.target.angleAt 2])
    (hnr : ¬ [D.target.angleAt 0, D.target.angleAt 1, D.target.angleAt 2].Perm
      [D.model.angleAt 0, D.model.angleAt 1, D.model.angleAt 2])
    (hnr' : ¬ [D'.target.angleAt 0, D'.target.angleAt 1, D'.target.angleAt 2].Perm
      [D'.model.angleAt 0, D'.model.angleAt 1, D'.model.angleAt 2]) :
    [D.model.angleAt 0, D.model.angleAt 1, D.model.angleAt 2].Perm [D'.model.angleAt 0, D'.model.angleAt 1, D'.model.angleAt 2] ∨
    Exc [D.target.angleAt 0, D.target.angleAt 1, D.target.angleAt 2]
      [D.model.angleAt 0, D.model.angleAt 1, D.model.angleAt 2] [D'.model.angleAt 0, D'.model.angleAt 1, D'.model.angleAt 2] := by
  have hpi := pi_pos
  have hniso' := nodup_of_noniso hniso hLL'
  obtain ⟨α, β, hα, hβ, hγ, hinc, hmod, sh, hC⟩ := getdata D hniso hnr
  obtain ⟨α', β', hα', hβ', hγ', hinc', hmod', sh', hC'⟩ := getdata D' hniso' hnr'
  rcases sh with ⟨hr1, h1 | h1⟩ | ⟨hr1, h1 | h1 | h1 | h1⟩
  · -- G1a
    rcases sh' with ⟨hr2, h2 | h2⟩ | ⟨hr2, h2 | h2 | h2 | h2⟩
    · -- G1a
      rcases perm3_eqs (h1.symm.trans (hLL'.trans h2)) with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩
      · exact Or.inl (same_cl hmod hmod' (by linarith) (by linarith))
      · exfalso; have h := hinc (1 : ℚ) (-1 : ℚ) (by push_cast; linarith); norm_num at h
      · exfalso; have h := hinc (1 : ℚ) (0 : ℚ) (by push_cast; linarith); norm_num at h
      · exfalso; have h := hinc (1 : ℚ) (-4 : ℚ) (by push_cast; linarith); norm_num at h
      · exfalso; have h := hinc (2 : ℚ) (-1 : ℚ) (by push_cast; linarith); norm_num at h
      · exfalso; have h := hinc (1 : ℚ) (-2 : ℚ) (by push_cast; linarith); norm_num at h
    · -- G1b
      rcases perm3_eqs (h1.symm.trans (hLL'.trans h2)) with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩
      · exfalso; have h := hinc (5 : ℚ) (-4 : ℚ) (by push_cast; linarith); norm_num at h
      · exfalso; have h := hinc (3 : ℚ) (-4 : ℚ) (by push_cast; linarith); norm_num at h
      · exfalso; have h := hinc (1 : ℚ) (-1 : ℚ) (by push_cast; linarith); norm_num at h
      · exfalso; have h := hinc (1 : ℚ) (-1 : ℚ) (by push_cast; linarith); norm_num at h
      · exfalso; have h := hinc (0 : ℚ) (-1 : ℚ) (by push_cast; linarith); norm_num at h
      · exfalso; have h := hinc (1 : ℚ) (1 : ℚ) (by push_cast; linarith); norm_num at h
    · -- G2a
      rcases perm3_eqs (h1.symm.trans (hLL'.trans h2)) with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩
      · exact Or.inr (exc2_r α (by rw [show π - 3 * α = 2 * β by linarith]; exact h1.symm) (sinhalf_g1 hα hβ hγ hr1 hC)
                (by have := cond2_g2 hα' hβ' (by linarith) hC'; rwa [show α' = α by linarith] at this)
                (perm_conv hmod (by linarith) (by linarith) (by linarith)) (perm_conv hmod' (by linarith) (by linarith) (by linarith)))
      · exfalso; have h := hinc (1 : ℚ) (-1 : ℚ) (by push_cast; linarith); norm_num at h
      · exfalso; have h := hinc (1 : ℚ) (0 : ℚ) (by push_cast; linarith); norm_num at h
      · exfalso; have h := hinc (1 : ℚ) (-4 : ℚ) (by push_cast; linarith); norm_num at h
      · exfalso; have h := hinc (2 : ℚ) (-1 : ℚ) (by push_cast; linarith); norm_num at h
      · exfalso; have h := hinc (1 : ℚ) (-2 : ℚ) (by push_cast; linarith); norm_num at h
    · -- G2b
      rcases perm3_eqs (h1.symm.trans (hLL'.trans h2)) with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩
      · exfalso; have h := hinc (3 : ℚ) (-2 : ℚ) (by push_cast; linarith); norm_num at h
      · exfalso; have h := hinc (0 : ℚ) (-1 : ℚ) (by push_cast; linarith); norm_num at h
      · exfalso; have h := hinc (9 : ℚ) (-4 : ℚ) (by push_cast; linarith); norm_num at h
      · exfalso; have h := hinc (3 : ℚ) (-8 : ℚ) (by push_cast; linarith); norm_num at h
      · exfalso; have h := hinc (3 : ℚ) (1 : ℚ) (by push_cast; linarith); norm_num at h
      · exfalso; have h := hinc (0 : ℚ) (-1 : ℚ) (by push_cast; linarith); norm_num at h
    · -- G2c
      rcases perm3_eqs (h1.symm.trans (hLL'.trans h2)) with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩
      · exfalso; have h := hinc (3 : ℚ) (-2 : ℚ) (by push_cast; linarith); norm_num at h
      · exfalso; have h := hinc (3 : ℚ) (-4 : ℚ) (by push_cast; linarith); norm_num at h
      · exfalso; have h := hinc (0 : ℚ) (-1 : ℚ) (by push_cast; linarith); norm_num at h
      · exfalso; have h := hinc (0 : ℚ) (-1 : ℚ) (by push_cast; linarith); norm_num at h
      · exfalso; have h := hinc (3 : ℚ) (-4 : ℚ) (by push_cast; linarith); norm_num at h
      · exfalso; have h := hinc (3 : ℚ) (-2 : ℚ) (by push_cast; linarith); norm_num at h
    · -- G2d
      rcases perm3_eqs (h1.symm.trans (hLL'.trans h2)) with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩
      · exfalso; have h := hinc (3 : ℚ) (-4 : ℚ) (by push_cast; linarith); norm_num at h
      · exfalso; have h := hinc (3 : ℚ) (-2 : ℚ) (by push_cast; linarith); norm_num at h
      · exfalso; have h := hinc (3 : ℚ) (-4 : ℚ) (by push_cast; linarith); norm_num at h
      · exfalso; have h := hinc (3 : ℚ) (-2 : ℚ) (by push_cast; linarith); norm_num at h
      · exfalso; have h := hinc (0 : ℚ) (-1 : ℚ) (by push_cast; linarith); norm_num at h
      · exfalso; have h := hinc (0 : ℚ) (-1 : ℚ) (by push_cast; linarith); norm_num at h
  · -- G1b
    rcases sh' with ⟨hr2, h2 | h2⟩ | ⟨hr2, h2 | h2 | h2 | h2⟩
    · -- G1a
      rcases perm3_eqs (h1.symm.trans (hLL'.trans h2)) with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩
      · exfalso; have h := hinc (-4 : ℚ) (1 : ℚ) (by push_cast; linarith); norm_num at h
      · exfalso; have h := hinc (3 : ℚ) (-1 : ℚ) (by push_cast; linarith); norm_num at h
      · exfalso; have h := hinc (-1 : ℚ) (1 : ℚ) (by push_cast; linarith); norm_num at h
      · exfalso; have h := hinc (0 : ℚ) (-1 : ℚ) (by push_cast; linarith); norm_num at h
      · exfalso; have h := hinc (-1 : ℚ) (1 : ℚ) (by push_cast; linarith); norm_num at h
      · exfalso; have h := hinc (-2 : ℚ) (-1 : ℚ) (by push_cast; linarith); norm_num at h
    · -- G1b
      rcases perm3_eqs (h1.symm.trans (hLL'.trans h2)) with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩
      · exact Or.inl (same_cl hmod hmod' (by linarith) (by linarith))
      · exfalso; have h := hinc (-1 : ℚ) (0 : ℚ) (by push_cast; linarith); norm_num at h
      · exfalso; have h := hinc (2 : ℚ) (-1 : ℚ) (by push_cast; linarith); norm_num at h
      · exfalso; have h := hinc (-5 : ℚ) (1 : ℚ) (by push_cast; linarith); norm_num at h
      · exfalso; have h := hinc (2 : ℚ) (-3 : ℚ) (by push_cast; linarith); norm_num at h
      · exfalso; have h := hinc (-1 : ℚ) (1 : ℚ) (by push_cast; linarith); norm_num at h
    · -- G2a
      rcases perm3_eqs (h1.symm.trans (hLL'.trans h2)) with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩
      · exfalso; have h := hinc (-4 : ℚ) (1 : ℚ) (by push_cast; linarith); norm_num at h
      · exfalso; have h := hinc (3 : ℚ) (-1 : ℚ) (by push_cast; linarith); norm_num at h
      · exfalso; have h := hinc (-1 : ℚ) (1 : ℚ) (by push_cast; linarith); norm_num at h
      · exfalso; have h := hinc (0 : ℚ) (-1 : ℚ) (by push_cast; linarith); norm_num at h
      · exfalso; have h := hinc (-1 : ℚ) (1 : ℚ) (by push_cast; linarith); norm_num at h
      · exfalso; have h := hinc (-2 : ℚ) (-1 : ℚ) (by push_cast; linarith); norm_num at h
    · -- G2b
      rcases perm3_eqs (h1.symm.trans (hLL'.trans h2)) with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩
      · exfalso; have h := hinc (6 : ℚ) (-1 : ℚ) (by push_cast; linarith); norm_num at h
      · exfalso; have h := hinc (-9 : ℚ) (1 : ℚ) (by push_cast; linarith); norm_num at h
      · exfalso; have h := hinc (0 : ℚ) (1 : ℚ) (by push_cast; linarith); norm_num at h
      · exfalso; have h := hinc (-3 : ℚ) (-1 : ℚ) (by push_cast; linarith); norm_num at h
      · exfalso; have h := hinc (-3 : ℚ) (5 : ℚ) (by push_cast; linarith); norm_num at h
      · exfalso; have h := hinc (0 : ℚ) (-1 : ℚ) (by push_cast; linarith); norm_num at h
    · -- G2c
      rcases perm3_eqs (h1.symm.trans (hLL'.trans h2)) with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩
      · exfalso; have h := hinc (-3 : ℚ) (1 : ℚ) (by push_cast; linarith); norm_num at h
      · exfalso; have h := hinc (0 : ℚ) (-1 : ℚ) (by push_cast; linarith); norm_num at h
      · exfalso; have h := hinc (3 : ℚ) (-2 : ℚ) (by push_cast; linarith); norm_num at h
      · exfalso; have h := hinc (3 : ℚ) (-2 : ℚ) (by push_cast; linarith); norm_num at h
      · exfalso; have h := hinc (0 : ℚ) (-1 : ℚ) (by push_cast; linarith); norm_num at h
      · exfalso; have h := hinc (-3 : ℚ) (1 : ℚ) (by push_cast; linarith); norm_num at h
    · -- G2d
      rcases perm3_eqs (h1.symm.trans (hLL'.trans h2)) with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩
      · exfalso; have h := hinc (0 : ℚ) (-1 : ℚ) (by push_cast; linarith); norm_num at h
      · exfalso; have h := hinc (-3 : ℚ) (1 : ℚ) (by push_cast; linarith); norm_num at h
      · exfalso; have h := hinc (0 : ℚ) (-1 : ℚ) (by push_cast; linarith); norm_num at h
      · exfalso; have h := hinc (-3 : ℚ) (1 : ℚ) (by push_cast; linarith); norm_num at h
      · exfalso; have h := hinc (3 : ℚ) (-2 : ℚ) (by push_cast; linarith); norm_num at h
      · exfalso; have h := hinc (3 : ℚ) (-2 : ℚ) (by push_cast; linarith); norm_num at h
  · -- G2a
    rcases sh' with ⟨hr2, h2 | h2⟩ | ⟨hr2, h2 | h2 | h2 | h2⟩
    · -- G1a
      rcases perm3_eqs (h1.symm.trans (hLL'.trans h2)) with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩
      · exact Or.inr (exc2_l α (by rw [show π - 3 * α = 3 * β by linarith]; exact h1.symm)
                (by obtain ⟨q, hq⟩ := sinhalf_g1 hα' hβ' hγ' hr2 hC'; exact ⟨q, by rw [show α = α' by linarith]; exact hq⟩)
                (cond2_g2 hα hβ (by linarith) hC)
                (perm_conv hmod (by linarith) (by linarith) (by linarith)) (perm_conv hmod' (by linarith) (by linarith) (by linarith)))
      · exfalso; have h := hinc (2 : ℚ) (-3 : ℚ) (by push_cast; linarith); norm_num at h
      · exfalso; have h := hinc (1 : ℚ) (0 : ℚ) (by push_cast; linarith); norm_num at h
      · exfalso; have h := hinc (1 : ℚ) (-6 : ℚ) (by push_cast; linarith); norm_num at h
      · exfalso; have h := hinc (4 : ℚ) (-3 : ℚ) (by push_cast; linarith); norm_num at h
      · exfalso; have h := hinc (1 : ℚ) (-3 : ℚ) (by push_cast; linarith); norm_num at h
    · -- G1b
      rcases perm3_eqs (h1.symm.trans (hLL'.trans h2)) with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩
      · exfalso; have h := hinc (5 : ℚ) (-6 : ℚ) (by push_cast; linarith); norm_num at h
      · exfalso; have h := hinc (1 : ℚ) (-2 : ℚ) (by push_cast; linarith); norm_num at h
      · exfalso; have h := hinc (2 : ℚ) (-3 : ℚ) (by push_cast; linarith); norm_num at h
      · exfalso; have h := hinc (2 : ℚ) (-3 : ℚ) (by push_cast; linarith); norm_num at h
      · exfalso; have h := hinc (0 : ℚ) (-1 : ℚ) (by push_cast; linarith); norm_num at h
      · exfalso; have h := hinc (2 : ℚ) (3 : ℚ) (by push_cast; linarith); norm_num at h
    · -- G2a
      rcases perm3_eqs (h1.symm.trans (hLL'.trans h2)) with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩
      · exact Or.inl (same_cl hmod hmod' (by linarith) (by linarith))
      · exfalso; have h := hinc (2 : ℚ) (-3 : ℚ) (by push_cast; linarith); norm_num at h
      · exfalso; have h := hinc (1 : ℚ) (0 : ℚ) (by push_cast; linarith); norm_num at h
      · exfalso; have h := hinc (1 : ℚ) (-6 : ℚ) (by push_cast; linarith); norm_num at h
      · exfalso; have h := hinc (4 : ℚ) (-3 : ℚ) (by push_cast; linarith); norm_num at h
      · exfalso; have h := hinc (1 : ℚ) (-3 : ℚ) (by push_cast; linarith); norm_num at h
    · -- G2b
      rcases perm3_eqs (h1.symm.trans (hLL'.trans h2)) with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩
      · exfalso; have h := hinc (1 : ℚ) (-1 : ℚ) (by push_cast; linarith); norm_num at h
      · exfalso; have h := hinc (0 : ℚ) (-1 : ℚ) (by push_cast; linarith); norm_num at h
      · exfalso; have h := hinc (3 : ℚ) (-2 : ℚ) (by push_cast; linarith); norm_num at h
      · exfalso; have h := hinc (1 : ℚ) (-4 : ℚ) (by push_cast; linarith); norm_num at h
      · exfalso; have h := hinc (2 : ℚ) (1 : ℚ) (by push_cast; linarith); norm_num at h
      · exfalso; have h := hinc (0 : ℚ) (-1 : ℚ) (by push_cast; linarith); norm_num at h
    · -- G2c
      rcases perm3_eqs (h1.symm.trans (hLL'.trans h2)) with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩
      · exfalso; have h := hinc (1 : ℚ) (-1 : ℚ) (by push_cast; linarith); norm_num at h
      · exfalso; have h := hinc (1 : ℚ) (-2 : ℚ) (by push_cast; linarith); norm_num at h
      · exfalso; have h := hinc (0 : ℚ) (-1 : ℚ) (by push_cast; linarith); norm_num at h
      · exfalso; have h := hinc (0 : ℚ) (-1 : ℚ) (by push_cast; linarith); norm_num at h
      · exfalso; have h := hinc (1 : ℚ) (-2 : ℚ) (by push_cast; linarith); norm_num at h
      · exfalso; have h := hinc (1 : ℚ) (-1 : ℚ) (by push_cast; linarith); norm_num at h
    · -- G2d
      rcases perm3_eqs (h1.symm.trans (hLL'.trans h2)) with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩
      · exfalso; have h := hinc (1 : ℚ) (-2 : ℚ) (by push_cast; linarith); norm_num at h
      · exfalso; have h := hinc (1 : ℚ) (-1 : ℚ) (by push_cast; linarith); norm_num at h
      · exfalso; have h := hinc (1 : ℚ) (-2 : ℚ) (by push_cast; linarith); norm_num at h
      · exfalso; have h := hinc (1 : ℚ) (-1 : ℚ) (by push_cast; linarith); norm_num at h
      · exfalso; have h := hinc (0 : ℚ) (-1 : ℚ) (by push_cast; linarith); norm_num at h
      · exfalso; have h := hinc (0 : ℚ) (-1 : ℚ) (by push_cast; linarith); norm_num at h
  · -- G2b
    rcases sh' with ⟨hr2, h2 | h2⟩ | ⟨hr2, h2 | h2 | h2 | h2⟩
    · -- G1a
      rcases perm3_eqs (h1.symm.trans (hLL'.trans h2)) with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩
      · exfalso; have h := hinc (-1 : ℚ) (1 : ℚ) (by push_cast; linarith); norm_num at h
      · exfalso; have h := hinc (0 : ℚ) (-1 : ℚ) (by push_cast; linarith); norm_num at h
      · exfalso; have h := hinc (-1 : ℚ) (4 : ℚ) (by push_cast; linarith); norm_num at h
      · exfalso; have h := hinc (-3 : ℚ) (-2 : ℚ) (by push_cast; linarith); norm_num at h
      · exfalso; have h := hinc (-2 : ℚ) (3 : ℚ) (by push_cast; linarith); norm_num at h
      · exfalso; have h := hinc (-1 : ℚ) (0 : ℚ) (by push_cast; linarith); norm_num at h
    · -- G1b
      rcases perm3_eqs (h1.symm.trans (hLL'.trans h2)) with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩
      · exfalso; have h := hinc (-3 : ℚ) (2 : ℚ) (by push_cast; linarith); norm_num at h
      · exfalso; have h := hinc (-5 : ℚ) (2 : ℚ) (by push_cast; linarith); norm_num at h
      · exfalso; have h := hinc (-1 : ℚ) (0 : ℚ) (by push_cast; linarith); norm_num at h
      · exfalso; have h := hinc (-4 : ℚ) (3 : ℚ) (by push_cast; linarith); norm_num at h
      · exfalso; have h := hinc (-1 : ℚ) (-2 : ℚ) (by push_cast; linarith); norm_num at h
      · exfalso; have h := hinc (0 : ℚ) (1 : ℚ) (by push_cast; linarith); norm_num at h
    · -- G2a
      rcases perm3_eqs (h1.symm.trans (hLL'.trans h2)) with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩
      · exfalso; have h := hinc (-1 : ℚ) (1 : ℚ) (by push_cast; linarith); norm_num at h
      · exfalso; have h := hinc (0 : ℚ) (-1 : ℚ) (by push_cast; linarith); norm_num at h
      · exfalso; have h := hinc (-1 : ℚ) (4 : ℚ) (by push_cast; linarith); norm_num at h
      · exfalso; have h := hinc (-3 : ℚ) (-2 : ℚ) (by push_cast; linarith); norm_num at h
      · exfalso; have h := hinc (-2 : ℚ) (3 : ℚ) (by push_cast; linarith); norm_num at h
      · exfalso; have h := hinc (-1 : ℚ) (0 : ℚ) (by push_cast; linarith); norm_num at h
    · -- G2b
      rcases perm3_eqs (h1.symm.trans (hLL'.trans h2)) with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩
      · exact Or.inl (same_cl hmod hmod' (by linarith) (by linarith))
      · exfalso; have h := hinc (-2 : ℚ) (1 : ℚ) (by push_cast; linarith); norm_num at h
      · exfalso; have h := hinc (-1 : ℚ) (2 : ℚ) (by push_cast; linarith); norm_num at h
      · exfalso; have h := hinc (-1 : ℚ) (0 : ℚ) (by push_cast; linarith); norm_num at h
      · exfalso; have h := hinc (0 : ℚ) (1 : ℚ) (by push_cast; linarith); norm_num at h
      · exfalso; have h := hinc (-1 : ℚ) (-1 : ℚ) (by push_cast; linarith); norm_num at h
    · -- G2c
      rcases perm3_eqs (h1.symm.trans (hLL'.trans h2)) with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩
      · exfalso; have h := hinc (-1 : ℚ) (1 : ℚ) (by push_cast; linarith); norm_num at h
      · exfalso; have h := hinc (-1 : ℚ) (0 : ℚ) (by push_cast; linarith); norm_num at h
      · exfalso; have h := hinc (0 : ℚ) (-1 : ℚ) (by push_cast; linarith); norm_num at h
      · exfalso; have h := hinc (0 : ℚ) (-1 : ℚ) (by push_cast; linarith); norm_num at h
      · exfalso; have h := hinc (-1 : ℚ) (0 : ℚ) (by push_cast; linarith); norm_num at h
      · exfalso; have h := hinc (-1 : ℚ) (1 : ℚ) (by push_cast; linarith); norm_num at h
    · -- G2d
      rcases perm3_eqs (h1.symm.trans (hLL'.trans h2)) with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩
      · exfalso; have h := hinc (-1 : ℚ) (0 : ℚ) (by push_cast; linarith); norm_num at h
      · exfalso; have h := hinc (-1 : ℚ) (1 : ℚ) (by push_cast; linarith); norm_num at h
      · exfalso; have h := hinc (-1 : ℚ) (0 : ℚ) (by push_cast; linarith); norm_num at h
      · exfalso; have h := hinc (-1 : ℚ) (1 : ℚ) (by push_cast; linarith); norm_num at h
      · exfalso; have h := hinc (0 : ℚ) (-1 : ℚ) (by push_cast; linarith); norm_num at h
      · exfalso; have h := hinc (0 : ℚ) (-1 : ℚ) (by push_cast; linarith); norm_num at h
  · -- G2c
    rcases sh' with ⟨hr2, h2 | h2⟩ | ⟨hr2, h2 | h2 | h2 | h2⟩
    · -- G1a
      rcases perm3_eqs (h1.symm.trans (hLL'.trans h2)) with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩
      · exfalso; have h := hinc (-1 : ℚ) (1 : ℚ) (by push_cast; linarith); norm_num at h
      · exfalso; have h := hinc (1 : ℚ) (-2 : ℚ) (by push_cast; linarith); norm_num at h
      · exfalso; have h := hinc (1 : ℚ) (2 : ℚ) (by push_cast; linarith); norm_num at h
      · exfalso; have h := hinc (-1 : ℚ) (-4 : ℚ) (by push_cast; linarith); norm_num at h
      · exfalso; have h := hinc (1 : ℚ) (0 : ℚ) (by push_cast; linarith); norm_num at h
      · exfalso; have h := hinc (-1 : ℚ) (-3 : ℚ) (by push_cast; linarith); norm_num at h
    · -- G1b
      rcases perm3_eqs (h1.symm.trans (hLL'.trans h2)) with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩
      · exfalso; have h := hinc (1 : ℚ) (-2 : ℚ) (by push_cast; linarith); norm_num at h
      · exfalso; have h := hinc (-1 : ℚ) (-2 : ℚ) (by push_cast; linarith); norm_num at h
      · exfalso; have h := hinc (1 : ℚ) (-3 : ℚ) (by push_cast; linarith); norm_num at h
      · exfalso; have h := hinc (-1 : ℚ) (0 : ℚ) (by push_cast; linarith); norm_num at h
      · exfalso; have h := hinc (-1 : ℚ) (-5 : ℚ) (by push_cast; linarith); norm_num at h
      · exfalso; have h := hinc (1 : ℚ) (4 : ℚ) (by push_cast; linarith); norm_num at h
    · -- G2a
      rcases perm3_eqs (h1.symm.trans (hLL'.trans h2)) with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩
      · exfalso; have h := hinc (-1 : ℚ) (1 : ℚ) (by push_cast; linarith); norm_num at h
      · exfalso; have h := hinc (1 : ℚ) (-2 : ℚ) (by push_cast; linarith); norm_num at h
      · exfalso; have h := hinc (1 : ℚ) (2 : ℚ) (by push_cast; linarith); norm_num at h
      · exfalso; have h := hinc (-1 : ℚ) (-4 : ℚ) (by push_cast; linarith); norm_num at h
      · exfalso; have h := hinc (1 : ℚ) (0 : ℚ) (by push_cast; linarith); norm_num at h
      · exfalso; have h := hinc (-1 : ℚ) (-3 : ℚ) (by push_cast; linarith); norm_num at h
    · -- G2b
      rcases perm3_eqs (h1.symm.trans (hLL'.trans h2)) with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩
      · exfalso; have h := hinc (1 : ℚ) (-1 : ℚ) (by push_cast; linarith); norm_num at h
      · exfalso; have h := hinc (-1 : ℚ) (0 : ℚ) (by push_cast; linarith); norm_num at h
      · exfalso; have h := hinc (1 : ℚ) (0 : ℚ) (by push_cast; linarith); norm_num at h
      · exfalso; have h := hinc (-1 : ℚ) (-2 : ℚ) (by push_cast; linarith); norm_num at h
      · exfalso; have h := hinc (1 : ℚ) (2 : ℚ) (by push_cast; linarith); norm_num at h
      · exfalso; have h := hinc (-1 : ℚ) (-3 : ℚ) (by push_cast; linarith); norm_num at h
    · -- G2c
      rcases perm3_eqs (h1.symm.trans (hLL'.trans h2)) with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩
      · exact Or.inl (same_cl hmod hmod' (by linarith) (by linarith))
      · exfalso; have h := hinc (0 : ℚ) (-1 : ℚ) (by push_cast; linarith); norm_num at h
      · exfalso; have h := hinc (0 : ℚ) (-1 : ℚ) (by push_cast; linarith); norm_num at h
      · exfalso; have h := hinc (0 : ℚ) (-1 : ℚ) (by push_cast; linarith); norm_num at h
      · exfalso; have h := hinc (0 : ℚ) (-1 : ℚ) (by push_cast; linarith); norm_num at h
      · exfalso; linarith
    · -- G2d
      rcases perm3_eqs (h1.symm.trans (hLL'.trans h2)) with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩
      · exfalso; have h := hinc (0 : ℚ) (-1 : ℚ) (by push_cast; linarith); norm_num at h
      · exact Or.inr (exc1_r α (α + 2 * β) (by rw [show π / 3 = α + β by linarith]; exact (List.Perm.cons α (List.Perm.swap (α + β) (α + 2 * β) [])).trans h1.symm)
                (by linarith)
                (by have := cond2_g2 hα' hβ' (by linarith) hC'; rwa [show α' = α / 2 by linarith] at this)
                (perm_conv hmod (by linarith) (by linarith) (by linarith)) (perm_conv hmod' (by linarith) (by linarith) (by linarith)))
      · exfalso; have h := hinc (0 : ℚ) (-1 : ℚ) (by push_cast; linarith); norm_num at h
      · exact Or.inr (exc1_r α (α + 2 * β) (by rw [show π / 3 = α + β by linarith]; exact (List.Perm.cons α (List.Perm.swap (α + β) (α + 2 * β) [])).trans h1.symm)
                (by linarith)
                (by have := cond2_g2 hβ' hα' (by linarith) (Erdos634.Draft.B633NG.comm_symm hC'); rwa [show β' = α / 2 by linarith] at this)
                (perm_conv hmod (by linarith) (by linarith) (by linarith)) (perm_sw (perm_conv hmod' (by linarith) (by linarith) (by linarith))))
      · exfalso; have h := hinc (0 : ℚ) (-1 : ℚ) (by push_cast; linarith); norm_num at h
      · exfalso; have h := hinc (0 : ℚ) (-1 : ℚ) (by push_cast; linarith); norm_num at h
  · -- G2d
    rcases sh' with ⟨hr2, h2 | h2⟩ | ⟨hr2, h2 | h2 | h2 | h2⟩
    · -- G1a
      rcases perm3_eqs (h1.symm.trans (hLL'.trans h2)) with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩
      · exfalso; have h := hinc (-2 : ℚ) (1 : ℚ) (by push_cast; linarith); norm_num at h
      · exfalso; have h := hinc (3 : ℚ) (-1 : ℚ) (by push_cast; linarith); norm_num at h
      · exfalso; have h := hinc (-1 : ℚ) (2 : ℚ) (by push_cast; linarith); norm_num at h
      · exfalso; have h := hinc (0 : ℚ) (-1 : ℚ) (by push_cast; linarith); norm_num at h
      · exfalso; have h := hinc (-1 : ℚ) (3 : ℚ) (by push_cast; linarith); norm_num at h
      · exfalso; have h := hinc (-1 : ℚ) (0 : ℚ) (by push_cast; linarith); norm_num at h
    · -- G1b
      rcases perm3_eqs (h1.symm.trans (hLL'.trans h2)) with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩
      · exfalso; have h := hinc (0 : ℚ) (1 : ℚ) (by push_cast; linarith); norm_num at h
      · exfalso; have h := hinc (-2 : ℚ) (1 : ℚ) (by push_cast; linarith); norm_num at h
      · exfalso; have h := hinc (1 : ℚ) (0 : ℚ) (by push_cast; linarith); norm_num at h
      · exfalso; have h := hinc (-5 : ℚ) (3 : ℚ) (by push_cast; linarith); norm_num at h
      · exfalso; have h := hinc (1 : ℚ) (-2 : ℚ) (by push_cast; linarith); norm_num at h
      · exfalso; have h := hinc (-3 : ℚ) (5 : ℚ) (by push_cast; linarith); norm_num at h
    · -- G2a
      rcases perm3_eqs (h1.symm.trans (hLL'.trans h2)) with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩
      · exfalso; have h := hinc (-2 : ℚ) (1 : ℚ) (by push_cast; linarith); norm_num at h
      · exfalso; have h := hinc (3 : ℚ) (-1 : ℚ) (by push_cast; linarith); norm_num at h
      · exfalso; have h := hinc (-1 : ℚ) (2 : ℚ) (by push_cast; linarith); norm_num at h
      · exfalso; have h := hinc (0 : ℚ) (-1 : ℚ) (by push_cast; linarith); norm_num at h
      · exfalso; have h := hinc (-1 : ℚ) (3 : ℚ) (by push_cast; linarith); norm_num at h
      · exfalso; have h := hinc (-1 : ℚ) (0 : ℚ) (by push_cast; linarith); norm_num at h
    · -- G2b
      rcases perm3_eqs (h1.symm.trans (hLL'.trans h2)) with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩
      · exfalso; have h := hinc (1 : ℚ) (0 : ℚ) (by push_cast; linarith); norm_num at h
      · exfalso; have h := hinc (-3 : ℚ) (1 : ℚ) (by push_cast; linarith); norm_num at h
      · exfalso; have h := hinc (0 : ℚ) (1 : ℚ) (by push_cast; linarith); norm_num at h
      · exfalso; have h := hinc (-1 : ℚ) (0 : ℚ) (by push_cast; linarith); norm_num at h
      · exfalso; have h := hinc (-1 : ℚ) (3 : ℚ) (by push_cast; linarith); norm_num at h
      · exfalso; have h := hinc (0 : ℚ) (-1 : ℚ) (by push_cast; linarith); norm_num at h
    · -- G2c
      rcases perm3_eqs (h1.symm.trans (hLL'.trans h2)) with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩
      · exfalso; have h := hinc (-1 : ℚ) (1 : ℚ) (by push_cast; linarith); norm_num at h
      · exact Or.inr (exc1_l (2 * α) (2 * β) (by rw [show π / 3 = α + β by linarith]; exact h1.symm)
                (by linarith)
                (by rw [show 2 * α / 2 = α by ring]; exact cond2_g2 hα hβ (by linarith) hC)
                (perm_conv hmod (by linarith) (by linarith) (by linarith)) (perm_conv hmod' (by linarith) (by linarith) (by linarith)))
      · exfalso; have h := hinc (1 : ℚ) (-1 : ℚ) (by push_cast; linarith); norm_num at h
      · exfalso; have h := hinc (1 : ℚ) (-1 : ℚ) (by push_cast; linarith); norm_num at h
      · exact Or.inr (exc1_l (2 * β) (2 * α) (by rw [show π / 3 = α + β by linarith]; exact (List.Perm.swap (2 * α) (2 * β) [α + β]).trans h1.symm)
                (by linarith)
                (by rw [show 2 * β / 2 = β by ring]; exact cond2_g2 hβ hα (by linarith) (Erdos634.Draft.B633NG.comm_symm hC))
                (perm_sw (perm_conv hmod (by linarith) (by linarith) (by linarith))) (perm_conv hmod' (by linarith) (by linarith) (by linarith)))
      · exfalso; have h := hinc (-1 : ℚ) (1 : ℚ) (by push_cast; linarith); norm_num at h
    · -- G2d
      rcases perm3_eqs (h1.symm.trans (hLL'.trans h2)) with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩
      · exact Or.inl (same_cl hmod hmod' (by linarith) (by linarith))
      · exfalso; have h := hinc (-1 : ℚ) (1 : ℚ) (by push_cast; linarith); norm_num at h
      · exact Or.inl (swap_cl hmod hmod' (by linarith) (by linarith))
      · exfalso; have h := hinc (-1 : ℚ) (1 : ℚ) (by push_cast; linarith); norm_num at h
      · exfalso; have h := hinc (1 : ℚ) (-1 : ℚ) (by push_cast; linarith); norm_num at h
      · exfalso; have h := hinc (1 : ℚ) (-1 : ℚ) (by push_cast; linarith); norm_num at h


/-! ### existence of the two tilings in the exceptional families (printed Props 26-28, 31) -/

/-- A printed existence statement plus a printed non-square statement give an actual non-reptile tiling of `T` with the prescribed tile. -/
theorem glue2 {T : Erdos634.Geometry.Tri} {A B C α β γ : ℝ}
    (hABC : [A, B, C].Perm [T.angleAt 0, T.angleAt 1, T.angleAt 2]) (hEx : Erdos634.LaczL35.PrintedConcl T α β γ)
    (hStd : ∀ (n : ℕ) (D : CongruentDissection n),
      [α, β, γ].Perm [D.model.angleAt 0, D.model.angleAt 1, D.model.angleAt 2] →
      [A, B, C].Perm [D.target.angleAt 0, D.target.angleAt 1, D.target.angleAt 2] → ¬ IsSquare n)
    (hnot : ¬ [A, B, C].Perm [α, β, γ]) :
    ∃ (n : ℕ) (D : CongruentDissection n), D.target = T ∧ ¬ IsSquare n ∧
      [α, β, γ].Perm [D.model.angleAt 0, D.model.angleAt 1, D.model.angleAt 2] ∧
      ¬ [D.target.angleAt 0, D.target.angleAt 1, D.target.angleAt 2].Perm [D.model.angleAt 0, D.model.angleAt 1, D.model.angleAt 2] := by
  obtain ⟨Δ', h0, h1, h2, M, D, hc, hmod⟩ := hEx
  let D1 := retarget D T hc
  have hm : [α, β, γ].Perm [D1.model.angleAt 0, D1.model.angleAt 1, D1.model.angleAt 2] := by
    have := congr_angle_perm hmod
    rw [← h0, ← h1, ← h2]
    exact (show [Δ'.angleAt 0, Δ'.angleAt 1, Δ'.angleAt 2] = [vang Δ' 0, vang Δ' 1, vang Δ' 2] from rfl) ▸ this.symm
  have ht : [A, B, C].Perm [D1.target.angleAt 0, D1.target.angleAt 1, D1.target.angleAt 2] := hABC
  refine ⟨M, D1, rfl, hStd M D1 hm ht, hm, ?_⟩
  intro hp
  exact hnot (ht.trans (hp.trans hm.symm))

theorem not_perm_of_two_pi_third {A B C : ℝ} (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (hs : A + B + C = π)
    (h : 2 * π / 3 ∈ [A, B, C] → False) {x y : ℝ} : ¬ [A, B, C].Perm [x, y, 2 * π / 3] := by
  intro hp
  exact h (hp.symm.subset (by simp))

/-- **Thm 32 (1), existence**: `T = (A, B, pi/3)`, `A < B`, `sqrt 3 tan(A/4)` rational (and hence `sqrt 3 tan(A/2)`): both tilings exist (modulo `E19`). -/
theorem thm32_exist1 (h19 : E19) {T : Erdos634.Geometry.Tri} {A B : ℝ}
    (hABC : [A, B, π / 3].Perm [T.angleAt 0, T.angleAt 1, T.angleAt 2]) (hAB : A < B)
    (hr4 : ∃ r : ℚ, (r : ℝ) = √3 * tan (A / 4)) (hr2 : Cond2 A) :
    (∃ (n : ℕ) (D : CongruentDissection n), D.target = T ∧ ¬ IsSquare n ∧
      [A / 2, B / 2, 2 * π / 3].Perm [D.model.angleAt 0, D.model.angleAt 1, D.model.angleAt 2] ∧
      ¬ [D.target.angleAt 0, D.target.angleAt 1, D.target.angleAt 2].Perm [D.model.angleAt 0, D.model.angleAt 1, D.model.angleAt 2]) ∧
    (∃ (n : ℕ) (D : CongruentDissection n), D.target = T ∧ ¬ IsSquare n ∧
      [A, π / 3 - A, 2 * π / 3].Perm [D.model.angleAt 0, D.model.angleAt 1, D.model.angleAt 2] ∧
      ¬ [D.target.angleAt 0, D.target.angleAt 1, D.target.angleAt 2].Perm [D.model.angleAt 0, D.model.angleAt 1, D.model.angleAt 2]) := by
  have hpi := pi_pos
  obtain ⟨hA, hB, -, hs⟩ := perm_facts hABC
  have hnot : ∀ {x y : ℝ}, ¬ [A, B, π / 3].Perm [x, y, 2 * π / 3] := by
    intro x y hp
    have hm : 2 * π / 3 ∈ [A, B, π / 3] := hp.symm.subset (by simp)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h | h | h <;> linarith
  obtain ⟨e31, f31⟩ := B633NH.prop31_printed hABC hr4
  obtain ⟨e26, f26⟩ := B633NH.prop26_printed h19 hABC hAB hr2
  exact ⟨glue2 hABC e31 f31 hnot, glue2 hABC e26 f26 hnot⟩

/-- **Thm 32 (2), existence**: `T = (A, 2A, pi - 3A)`, `sin(A/2)` and `sqrt 3 tan(A/2)` rational: both tilings exist (modulo `E20`, `E21`). -/
theorem thm32_exist2 (h20 : E20) (h21 : E21) {T : Erdos634.Geometry.Tri} {A : ℝ}
    (hABC : [A, 2 * A, π - 3 * A].Perm [T.angleAt 0, T.angleAt 1, T.angleAt 2])
    (q : ℚ) (hq : (q : ℝ) = sin (A / 2)) (hr2 : Cond2 A) (hinc : ¬ ∃ r : ℚ, A = r * π) :
    (∃ (n : ℕ) (D : CongruentDissection n), D.target = T ∧ ¬ IsSquare n ∧
      [A, π / 3 - A, 2 * π / 3].Perm [D.model.angleAt 0, D.model.angleAt 1, D.model.angleAt 2] ∧
      ¬ [D.target.angleAt 0, D.target.angleAt 1, D.target.angleAt 2].Perm [D.model.angleAt 0, D.model.angleAt 1, D.model.angleAt 2]) ∧
    (∃ (n : ℕ) (D : CongruentDissection n), D.target = T ∧ ¬ IsSquare n ∧
      [A, (π - 3 * A) / 2, (π + A) / 2].Perm [D.model.angleAt 0, D.model.angleAt 1, D.model.angleAt 2] ∧
      ¬ [D.target.angleAt 0, D.target.angleAt 1, D.target.angleAt 2].Perm [D.model.angleAt 0, D.model.angleAt 1, D.model.angleAt 2]) := by
  have hpi := pi_pos
  obtain ⟨hA, hB, hC, hs⟩ := perm_facts hABC
  have h1 : A < π / 3 := by linarith
  obtain ⟨e28, f28⟩ := B633NH.prop28_printed h21 hABC hr2
  obtain ⟨e27, f27⟩ := B633NH.prop27_printed h20 hABC q hq
  refine ⟨glue2 hABC e28 f28 ?_, glue2 hABC e27 f27 ?_⟩
  · intro hp
    have hm2 : 2 * π / 3 ∈ [A, π / 3 - A, 2 * π / 3] := by simp
    have := hp.symm.subset hm2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with h | h | h
    · linarith
    · linarith
    · exact hinc ⟨1 / 9, by push_cast; linarith⟩
  · intro hp
    have hm2 : (π + A) / 2 ∈ [A, (π - 3 * A) / 2, (π + A) / 2] := by simp
    have := hp.symm.subset hm2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with h | h | h
    · linarith
    · linarith
    · exact hinc ⟨1 / 7, by push_cast; linarith⟩

#print axioms thm32_unique
#print axioms thm32_exist1
#print axioms thm32_exist2

end Erdos634.Draft.B633NK
