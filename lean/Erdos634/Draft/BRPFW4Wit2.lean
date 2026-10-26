import Mathlib
import Erdos634.Draft.BRPFW4Wit1
import Erdos634.Draft.BRPFW4Sector3
import Erdos634.Subdivision
import Erdos634.CellCoord
import Erdos634.Draft.LaczFormal32e3
import Erdos634.Draft.SideRunGRow

/-!
# BRPF W4, session S2 witness: the K = 3 ladder of the tile (2,3,4) satisfies the hypotheses of `sector_five_uniqueG` and `sector_dichotomyG` at its interior lattice vertex

NOTE, UNAUDITED.  Credit: Beeson-Rosu (Lemmas 32, 33), Beeson, Laczkovich, Bonfioli, Zhang, Paliy, Herdt.

`D3 : CongruentDissection 9` is the ladder subdivision (`Subdivision.ladderDissection`, 9 cells) of the triangle `3 * tw`, `tw` the tile of `BRPFW4Wit1`, with model `tw`.  In the lattice `lpG 1 2 1 0` (`e = 1, f = 2, eps = 1, x = 0`):
`lpG xi eta = xi (4,0) + eta W`.  The interior vertex is `lpG 1 1`; the five tiles are the ladder cells `cellUp 0 1`, `cellUp 1 0`, `cellDown 0 0`, `cellDown 0 1`, `cellDown 1 0`.
-/

open scoped Classical
open Erdos634.Geometry Erdos634.CertCoord Erdos634.Subdivision Erdos634.Draft.SideRun Erdos634.Draft.SideRunG Erdos634.MarchInduction Erdos634.MarchSlots

namespace Erdos634.Draft.BRPFW4

noncomputable def hindTw : AffineIndependent ℝ ![tw.pts 0, tw.pts 1, tw.pts 2] := by
  have h : (![tw.pts 0, tw.pts 1, tw.pts 2] : Fin 3 → Plane) = tw.pts := by
    funext x; fin_cases x <;> rfl
  rw [h]; exact tw.indep

noncomputable def D3 : CongruentDissection (3 * 3) where
  toDissection := ladderDissection (tw.pts 0) (tw.pts 1) (tw.pts 2) hindTw 3 (by norm_num)
  model := tw
  tiles_congruent := fun n => (ladderDissection_congruent (tw.pts 0) (tw.pts 1) (tw.pts 2) hindTw 3 (by norm_num) n).symm

theorem D3_tile (n : Fin (3 * 3)) : D3.tile n = cellOf (tw.pts 0) (tw.pts 1) (tw.pts 2) hindTw (cellIdx 3 n : Bool × ℕ × ℕ) := rfl

theorem D3_tile_of (p : Bool × ℕ × ℕ) (hp : p ∈ cellSet 3) :
    ∃ n, D3.tile n = cellOf (tw.pts 0) (tw.pts 1) (tw.pts 2) hindTw p := by
  obtain ⟨n, hn⟩ := (cellIdx 3).surjective ⟨p, hp⟩
  refine ⟨n, ?_⟩
  rw [D3_tile]
  have : ((cellIdx 3 n : cellSet 3) : Bool × ℕ × ℕ) = p := by rw [hn]
  rw [this]

theorem D3_up (i j : ℕ) (h : i + j + 1 ≤ 3) : ∃ n, D3.tile n = cellUp (tw.pts 0) (tw.pts 1) (tw.pts 2) hindTw i j := by
  have hm : ((true, i, j) : Bool × ℕ × ℕ) ∈ cellSet 3 := by
    simp only [cellSet, Finset.mem_union, Finset.mem_image]
    left; exact ⟨(i, j), mem_upSet.mpr h, rfl⟩
  obtain ⟨n, hn⟩ := D3_tile_of _ hm
  refine ⟨n, hn.trans ?_⟩
  unfold cellOf
  exact if_pos rfl

theorem D3_down (i j : ℕ) (h : i + j + 2 ≤ 3) : ∃ n, D3.tile n = cellDown (tw.pts 0) (tw.pts 1) (tw.pts 2) hindTw i j := by
  have hm : ((false, i, j) : Bool × ℕ × ℕ) ∈ cellSet 3 := by
    simp only [cellSet, Finset.mem_union, Finset.mem_image]
    right; exact ⟨(i, j), mem_downSet.mpr h, rfl⟩
  obtain ⟨n, hn⟩ := D3_tile_of _ hm
  refine ⟨n, hn.trans ?_⟩
  unfold cellOf
  exact if_neg Bool.false_ne_true


section consts

theorem uuG_12 : uuG 1 2 = 11 / 8 := by unfold uuG; norm_num

theorem hhG_12 : hhG 1 2 = s135 / 8 := by
  unfold hhG rtG s135
  have h : Real.sqrt (4 * (2 : ℝ) ^ 2 - 1 ^ 2) = Real.sqrt 15 := by norm_num
  have h2 : Real.sqrt 135 = 3 * Real.sqrt 15 := by
    rw [show (135 : ℝ) = 3 ^ 2 * 15 by norm_num, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  rw [h, h2]; ring

theorem P_lp (i j : ℕ) : P (tw.pts 0) (tw.pts 1) (tw.pts 2) i j = lpG 1 2 1 0 (i : ℝ) (j : ℝ) := by
  rw [lpG, uuG_12, hhG_12]
  apply plane_ext
  · simp [P, tw_pts0, tw_pts1, tw_pts2, mkPt]; ring
  · simp [P, tw_pts0, tw_pts1, tw_pts2, mkPt]

end consts


section setup

theorem tw_d12 : dist (tw.pts 1) (tw.pts 2) = 2 := by
  rw [tw_pts1, tw_pts2, dist_mk, show ((4 : ℝ) - 21 / 8) ^ 2 + (0 - s135 / 8) ^ 2 = 2 ^ 2 by
    have := s135_sq; nlinarith]
  exact Real.sqrt_sq (by norm_num)

theorem tw_d01 : dist (tw.pts 0) (tw.pts 1) = 4 := by
  rw [tw_pts0, tw_pts1, dist_mk, show ((0 : ℝ) - 4) ^ 2 + (0 - 0) ^ 2 = 4 ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

theorem tw_d20 : dist (tw.pts 2) (tw.pts 0) = 3 := by
  rw [tw_pts2, tw_pts0, dist_mk, show ((21 : ℝ) / 8 - 0) ^ 2 + (s135 / 8 - 0) ^ 2 = 3 ^ 2 by
    have := s135_sq; nlinarith]
  exact Real.sqrt_sq (by norm_num)

theorem cos_beta_tw : Real.cos (cornerAngle (tw.pts 2) (tw.pts 1) (tw.pts 0)) = 11 / 16 := by
  have h := EuclideanGeometry.law_cos (tw.pts 2) (tw.pts 1) (tw.pts 0)
  rw [tw_d20, dist_comm (tw.pts 2) (tw.pts 1), tw_d12, tw_d01] at h
  unfold cornerAngle
  nlinarith

theorem beta_tw : cornerAngle (tw.pts 2) (tw.pts 1) (tw.pts 0) = betaT 1 2 := by
  have hbeta : Erdos634.BaseBetaTargetCoord.modelBeta (1 : ℝ) 2 = Real.arccos (11 / 16) := by
    unfold Erdos634.BaseBetaTargetCoord.modelBeta Erdos634.BaseBetaTargetCoord.baseLen Erdos634.BaseBetaTargetCoord.Nq; norm_num
  unfold betaT
  push_cast
  rw [hbeta, ← cos_beta_tw]
  exact (Real.arccos_cos (EuclideanGeometry.angle_nonneg _ _ _) (EuclideanGeometry.angle_le_pi _ _ _)).symm

theorem gamma_tw : cornerAngle (tw.pts 0) (tw.pts 2) (tw.pts 1) = 2 * alphaT 1 2 + betaT 1 2 := by
  have hs := Erdos634.Draft.LaczFormal.angleAt_sum tw
  have h3 : 3 * alphaT 1 2 + 2 * betaT 1 2 = Real.pi := by
    unfold alphaT betaT; push_cast; exact Erdos634.BaseBetaTargetCoord.modelAngle_rel 1 2
  have e0 : tw.angleAt 0 = cornerAngle (tw.pts 1) (tw.pts 0) (tw.pts 2) := rfl
  have e1 : tw.angleAt 1 = cornerAngle (tw.pts 2) (tw.pts 1) (tw.pts 0) := rfl
  have e2 : tw.angleAt 2 = cornerAngle (tw.pts 0) (tw.pts 2) (tw.pts 1) := rfl
  rw [e0, e1, e2, alpha_tw, beta_tw] at hs
  linarith

end setup


section ctx

noncomputable def aW : ℝ := alphaT 1 2
noncomputable def bW : ℝ := betaT 1 2
noncomputable def gW : ℝ := 2 * alphaT 1 2 + betaT 1 2

theorem model_D3 : ModelDataG D3 ((1 : ℕ) : ℝ) ((2 : ℕ) : ℝ) (alphaT 1 2) (betaT 1 2) (2 * alphaT 1 2 + betaT 1 2) :=
  ⟨by show dist (tw.pts (0 + 1)) (tw.pts (0 + 2)) = _; norm_num [show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl, tw_d12],
   by show dist (tw.pts (1 + 1)) (tw.pts (1 + 2)) = _; norm_num [show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl, tw_d20],
   by show dist (tw.pts (2 + 1)) (tw.pts (2 + 2)) = _; norm_num [show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl, tw_d01],
   alpha_tw, beta_tw, gamma_tw⟩

theorem angleData_tw : AngleData (alphaT 1 2) (betaT 1 2) (2 * alphaT 1 2 + betaT 1 2) := by
  have h3 : 3 * alphaT 1 2 + 2 * betaT 1 2 = Real.pi := by
    unfold alphaT betaT; push_cast; exact Erdos634.BaseBetaTargetCoord.modelAngle_rel 1 2
  have hca : Real.cos (alphaT 1 2) = 7 / 8 := by rw [← alpha_tw]; exact cos_alpha_tw
  have hcb : Real.cos (betaT 1 2) = 11 / 16 := by rw [← beta_tw]; exact cos_beta_tw
  have hαn : 0 ≤ alphaT 1 2 := by rw [← alpha_tw]; exact EuclideanGeometry.angle_nonneg _ _ _
  have hβn : 0 ≤ betaT 1 2 := by rw [← beta_tw]; exact EuclideanGeometry.angle_nonneg _ _ _
  have hα0 : 0 < alphaT 1 2 := by
    rcases hαn.lt_or_eq with h | h
    · exact h
    · exfalso; rw [← h, Real.cos_zero] at hca; norm_num at hca
  have hβ0 : 0 < betaT 1 2 := by
    rcases hβn.lt_or_eq with h | h
    · exact h
    · exfalso; rw [← h, Real.cos_zero] at hcb; norm_num at hcb
  refine ⟨hα0, hβ0, ?_, rfl, h3, ?_⟩
  · intro h; rw [h] at hca; rw [hca] at hcb; norm_num at hcb
  · refine Erdos634.BeesonRow.lemma27_h1 3 4 (by norm_num) (by norm_num) _ ?_ hα0.le ?_
    · rw [hca]; norm_num
    · rw [← alpha_tw]; exact EuclideanGeometry.angle_le_pi _ _ _

end ctx


section tgt

theorem D3_target_pts0 : D3.target.pts 0 = mkPt 0 0 := rfl
theorem D3_target_pts1 : D3.target.pts 1 = mkPt 12 0 := by
  show P (tw.pts 0) (tw.pts 1) (tw.pts 2) 3 0 = _
  apply plane_ext <;> simp [P, tw_pts0, tw_pts1, tw_pts2, mkPt]; norm_num
theorem D3_target_pts2 : D3.target.pts 2 = mkPt (63 / 8) (3 * s135 / 8) := by
  show P (tw.pts 0) (tw.pts 1) (tw.pts 2) 0 3 = _
  apply plane_ext <;> simp [P, tw_pts0, tw_pts1, tw_pts2, mkPt] <;> ring

theorem hay3 : 0 < 3 * s135 / 8 := by have := s135_pos; linarith

theorem D3_target : D3.target = Tg 12 (63 / 8) (3 * s135 / 8) (by norm_num) hay3 := by
  apply Tri.ext'
  funext i
  fin_cases i
  · exact D3_target_pts0
  · exact D3_target_pts1
  · exact D3_target_pts2

theorem setup_D3 : SetupG D3 1 2 (alphaT 1 2) (betaT 1 2) (2 * alphaT 1 2 + betaT 1 2) 12 (63 / 8) (3 * s135 / 8) :=
  ⟨le_refl 1, by norm_num, by norm_num, model_D3, angleData_tw, by norm_num, hay3, fun _ _ => D3_target⟩

theorem ctx_D3 : CtxBase D3 1 2 (alphaT 1 2) (betaT 1 2) (2 * alphaT 1 2 + betaT 1 2) 12 (63 / 8) (3 * s135 / 8) 1 0 :=
  ⟨setup_D3, Or.inl rfl⟩

theorem interior_D3 : lpG ((1 : ℕ) : ℝ) ((2 : ℕ) : ℝ) 1 0 1 1 ∈ interior D3.target.carrier := by
  rw [Tri.interior_iff_pos_coord]
  intro k
  have hx : lpG ((1 : ℕ) : ℝ) ((2 : ℕ) : ℝ) 1 0 1 1 = (1 / 3 : ℝ) • D3.target.pts 0 + (1 / 3 : ℝ) • D3.target.pts 1 + (1 / 3 : ℝ) • D3.target.pts 2 := by
    rw [D3_target_pts0, D3_target_pts1, D3_target_pts2]
    unfold lpG
    push_cast
    rw [uuG_12, hhG_12]
    apply plane_ext <;> simp [mkPt] <;> ring
  rw [Erdos634.Subdivision.Tri.coord_eq_of_combo D3.target _ (fun _ => 1 / 3) (by norm_num) hx k]
  norm_num

end tgt


section five

theorem hasV_up (i j : ℕ) (h : i + j + 1 ≤ 3) : ∃ n, HasV D3 n (lpG ((1 : ℕ) : ℝ) ((2 : ℕ) : ℝ) 1 0 (i : ℝ) (j : ℝ))
    (lpG ((1 : ℕ) : ℝ) ((2 : ℕ) : ℝ) 1 0 ((i : ℝ) + 1) (j : ℝ)) (lpG ((1 : ℕ) : ℝ) ((2 : ℕ) : ℝ) 1 0 (i : ℝ) ((j : ℝ) + 1)) := by
  obtain ⟨n, hn⟩ := D3_up i j h
  refine ⟨n, 0, 1, 2, by decide, by decide, by decide, ?_, ?_, ?_⟩
  · rw [hn, cellUp_pts0, P_lp]; push_cast; rfl
  · rw [hn, cellUp_pts1, P_lp]; push_cast; rfl
  · rw [hn, cellUp_pts2, P_lp]; push_cast; rfl

theorem hasV_down (i j : ℕ) (h : i + j + 2 ≤ 3) : ∃ n, HasV D3 n (lpG ((1 : ℕ) : ℝ) ((2 : ℕ) : ℝ) 1 0 ((i : ℝ) + 1) (j : ℝ))
    (lpG ((1 : ℕ) : ℝ) ((2 : ℕ) : ℝ) 1 0 (i : ℝ) ((j : ℝ) + 1)) (lpG ((1 : ℕ) : ℝ) ((2 : ℕ) : ℝ) 1 0 ((i : ℝ) + 1) ((j : ℝ) + 1)) := by
  obtain ⟨n, hn⟩ := D3_down i j h
  refine ⟨n, 0, 1, 2, by decide, by decide, by decide, ?_, ?_, ?_⟩
  · rw [hn, cellDown_pts0, P_lp]; push_cast; rfl
  · rw [hn, cellDown_pts1, P_lp]; push_cast; rfl
  · rw [hn, cellDown_pts2, P_lp]; push_cast; rfl

theorem sector_witness :
    (UTG D3 ((1 : ℕ) : ℝ) ((2 : ℕ) : ℝ) 1 0 1 1 ∨ BEastG D3 ((1 : ℕ) : ℝ) ((2 : ℕ) : ℝ) 1 0 (alphaT 1 2) 1 1) := by
  obtain ⟨t1, h1⟩ := hasV_up 0 1 (by norm_num)
  obtain ⟨t2, h2⟩ := hasV_up 1 0 (by norm_num)
  obtain ⟨t3, h3⟩ := hasV_down 0 0 (by norm_num)
  obtain ⟨t4, h4⟩ := hasV_down 0 1 (by norm_num)
  obtain ⟨t5, h5⟩ := hasV_down 1 0 (by norm_num)
  have c : ∀ a b : ℝ, ∀ a' b' : ℝ, a = a' → b = b' → lpG ((1 : ℕ) : ℝ) ((2 : ℕ) : ℝ) 1 0 a b = lpG ((1 : ℕ) : ℝ) ((2 : ℕ) : ℝ) 1 0 a' b' :=
    fun a b a' b' ha hb => lpG_congr ha hb
  refine sector_dichotomyG ctx_D3 interior_D3 (t1 := t1) (t2 := t2) (t3 := t3) (t4 := t4) (t5 := t5) ?_ ?_ ?_ ?_ ?_
  · refine hasV_congr h1 (c _ _ _ _ (by norm_num) (by norm_num)) (c _ _ _ _ (by norm_num) (by norm_num)) (c _ _ _ _ (by norm_num) (by norm_num))
  · refine hasV_congr h2 (c _ _ _ _ (by norm_num) (by norm_num)) (c _ _ _ _ (by norm_num) (by norm_num)) (c _ _ _ _ (by norm_num) (by norm_num))
  · refine hasV_congr h3 (c _ _ _ _ (by norm_num) (by norm_num)) (c _ _ _ _ (by norm_num) (by norm_num)) (c _ _ _ _ (by norm_num) (by norm_num))
  · refine hasV_congr h4 (c _ _ _ _ (by norm_num) (by norm_num)) (c _ _ _ _ (by norm_num) (by norm_num)) (c _ _ _ _ (by norm_num) (by norm_num))
  · refine hasV_congr h5 (c _ _ _ _ (by norm_num) (by norm_num)) (c _ _ _ _ (by norm_num) (by norm_num)) (c _ _ _ _ (by norm_num) (by norm_num))


/-- **Negative control**: the FIVE-tile hypothesis of `sector_five_uniqueG` is essential.  With only the four tiles `t2..t5` named, the tile `t1 = Delta_{0,1}` (angle `beta` at the vertex) is
a tile different from them with a nonzero angle `<> alpha`; so the conclusion of `sector_five_uniqueG` fails for four tiles. -/
theorem sector_neg_control : ∃ (t1 t2 t3 t4 t5 : Fin (3 * 3)),
    (D3.tile t1).localAngle (lpG ((1 : ℕ) : ℝ) ((2 : ℕ) : ℝ) 1 0 1 1) ≠ 0 ∧
    (D3.tile t1).localAngle (lpG ((1 : ℕ) : ℝ) ((2 : ℕ) : ℝ) 1 0 1 1) ≠ alphaT 1 2 ∧
    t1 ≠ t2 ∧ t1 ≠ t3 ∧ t1 ≠ t4 ∧ t1 ≠ t5 := by
  obtain ⟨t1, h1⟩ := hasV_up 0 1 (by norm_num)
  obtain ⟨t2, h2⟩ := hasV_up 1 0 (by norm_num)
  obtain ⟨t3, h3⟩ := hasV_down 0 0 (by norm_num)
  obtain ⟨t4, h4⟩ := hasV_down 0 1 (by norm_num)
  obtain ⟨t5, h5⟩ := hasV_down 1 0 (by norm_num)
  have S := setup_D3
  have hε : (1 : ℝ) ^ 2 = 1 := by norm_num
  have he := S.e0
  have hef := S.hef'
  -- the angle of t1 at the vertex lp(1,1)
  have h1' : HasV D3 t1 (lpG ((1 : ℕ) : ℝ) ((2 : ℕ) : ℝ) 1 0 ((0 : ℕ) : ℝ) ((1 : ℕ) : ℝ))
      (lpG ((1 : ℕ) : ℝ) ((2 : ℕ) : ℝ) 1 0 (((0 : ℕ) : ℝ) + 1) ((1 : ℕ) : ℝ))
      (lpG ((1 : ℕ) : ℝ) ((2 : ℕ) : ℝ) 1 0 ((0 : ℕ) : ℝ) (((1 : ℕ) : ℝ) + 1)) := h1
  have ang := (U_anglesG S hε h1').2.1
  have hx1 : lpG ((1 : ℕ) : ℝ) ((2 : ℕ) : ℝ) 1 0 (((0 : ℕ) : ℝ) + 1) ((1 : ℕ) : ℝ) =
      lpG ((1 : ℕ) : ℝ) ((2 : ℕ) : ℝ) 1 0 1 1 := lpG_congr (by norm_num) (by norm_num)
  rw [hx1] at ang
  have hbpos : 0 < betaT 1 2 := angleData_tw.hβ
  have hne : alphaT 1 2 ≠ betaT 1 2 := angleData_tw.hαβ
  have ne_of_vert : ∀ {s : Fin (3 * 3)} {A B C : Plane}, HasV D3 s A B C →
      (∀ {X : Plane}, (∃ i, (D3.tile s).pts i = X) → X = A ∨ X = B ∨ X = C) := by
    intro s A B C h X ⟨i, hi⟩
    rcases h.cases i with h' | h' | h'
    · exact Or.inl (hi.symm.trans h')
    · exact Or.inr (Or.inl (hi.symm.trans h'))
    · exact Or.inr (Or.inr (hi.symm.trans h'))
  have lp_inj : ∀ {a b a' b' : ℝ}, lpG ((1 : ℕ) : ℝ) ((2 : ℕ) : ℝ) 1 0 a b = lpG ((1 : ℕ) : ℝ) ((2 : ℕ) : ℝ) 1 0 a' b' →
      a = a' ∧ b = b' := by
    intro a b a' b' h
    have hb := lpG_eta_eq he hef h
    refine ⟨?_, hb⟩
    subst hb
    exact lpG_xi_eq he hef (by norm_num) h
  have key : ∀ {s s' : Fin (3 * 3)} {A B C A' B' C' : Plane}, HasV D3 s A B C → HasV D3 s' A' B' C' → s = s' →
      (A' = A ∨ A' = B ∨ A' = C) := by
    intro s s' A B C A' B' C' h h' hss
    subst hss
    obtain ⟨k, m, j, -, -, -, hk, -, -⟩ := h'
    exact ne_of_vert h ⟨k, hk⟩
  have key3 : ∀ {s s' : Fin (3 * 3)} {A B C A' B' C' : Plane}, HasV D3 s A B C → HasV D3 s' A' B' C' → s = s' →
      (C' = A ∨ C' = B ∨ C' = C) := by
    intro s s' A B C A' B' C' h h' hss
    subst hss
    obtain ⟨k, m, j, -, -, -, -, -, hj⟩ := h'
    exact ne_of_vert h ⟨j, hj⟩
  refine ⟨t1, t2, t3, t4, t5, by rw [ang]; exact hbpos.ne', by rw [ang]; exact hne.symm, ?_, ?_, ?_, ?_⟩
  · intro hEq
    rcases key h1 h2 hEq with h | h | h <;> have := lp_inj h <;> norm_num at this
  · intro hEq
    rcases key h1 h3 hEq with h | h | h <;> have := lp_inj h <;> norm_num at this
  · intro hEq
    rcases key3 h1 h4 hEq with h | h | h <;> have := lp_inj h <;> norm_num at this
  · intro hEq
    rcases key h1 h5 hEq with h | h | h <;> have := lp_inj h <;> norm_num at this

end five

end Erdos634.Draft.BRPFW4

#print axioms Erdos634.Draft.BRPFW4.sector_witness
#print axioms Erdos634.Draft.BRPFW4.sector_neg_control
