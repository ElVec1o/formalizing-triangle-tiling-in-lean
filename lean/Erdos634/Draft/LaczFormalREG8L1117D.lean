-- Draft/LaczFormalREG8L1117D.lean -- BM-L1117 chunk D: the angle sum along a line and the chord/gamma core.
--   `same_tile_both_sides`: no tile lies on both sides of a directed edge.
--   `ang_line`: tiles T, T' with a common vertex Pt; T has the neighbours A, Q and T' the neighbours X', y of Pt with X' - Pt a negative multiple of A - Pt (A, Pt, X' on a line, Pt between) and Q
--       one of the neighbours of T': then angle_T(Pt) = pi or angle_T(Pt) + angle_T'(Pt) = pi.
--   `chord_gamma_core`: T1 = (A alpha, Pt beta, Q gamma); a second tile T2 holds the chord Pt Q (this is the single step of the far side, `chord_both_single`).  Then T2 has its GAMMA corner at Pt
--       and T2 is NOT a tile having a neighbour X' of Pt on the ray opposite to A (printed: "j = T3 excluded by angle sum at P": pi - beta = 3 alpha but gamma = 2 alpha).
-- NOTE, UNAUDITED.  Credit: Beeson (arXiv 1206.1974 v7, Lemma 11.17), Beeson-Rosu, Zhang, Laczkovich.
import Erdos634.Draft.LaczFormalREG8L1117C
import Erdos634.Draft.BeesonIso4a

open scoped Classical
open Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal.Graph Erdos634.Draft.LaczFormal.Thm21 Erdos634.TilePlacement

namespace Erdos634.Draft.LaczFormal.RG

variable {N M : ℕ} [NeZero M]

theorem same_tile_both_sides (T : Tri) {d : V2} {E F : Plane} (h1 : TriStep T d E F) (h2 : TriStep T (neg2 d) F E) : False := by
  obtain ⟨kk, f, g, hk, hf, hfk, hgk, hgf, hpar, hleft⟩ := h1
  obtain ⟨kk', f', g', hk', hf', hfk', hgk', hgf', hpar', hleft'⟩ := h2
  have e1 : kk = f' := T.indep.injective (hk.trans hf'.symm)
  have e2 : f = kk' := T.indep.injective (hf.trans hk'.symm)
  subst e1; subst e2
  have hg : g = g' := by
    revert hgk hgf hgk' hgf' hfk; fin_cases kk <;> fin_cases f <;> fin_cases g <;> fin_cases g' <;> decide
  subst hg
  subst hk; subst hf
  obtain ⟨c, hc, hcw⟩ := hpar.smul
  have : crs (neg2 d) (toV2 (T.pts g - T.pts f)) = - crs d (toV2 (T.pts g - T.pts kk)) := by
    have e : toV2 (T.pts g - T.pts f) = toV2 (T.pts g - T.pts kk) - toV2 (T.pts f - T.pts kk) := by unfold toV2; ext <;> simp
    rw [e, hcw]; unfold crs neg2; simp only [Prod.fst_sub, Prod.snd_sub]; ring
  rw [this] at hleft'
  linarith

theorem angleAt_eq_corner' (T : Tri) {m n k : Fin 3} (hmn : m ≠ n) (hmk : m ≠ k) (hnk : n ≠ k) :
    T.angleAt m = cornerAngle (T.pts n) (T.pts m) (T.pts k) := by
  have : (n = m + 1 ∧ k = m + 2) ∨ (n = m + 2 ∧ k = m + 1) := by
    revert hmn hmk hnk; revert m n k; decide
  rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · unfold Tri.angleAt cornerAngle
    exact EuclideanGeometry.angle_comm (V := Plane) _ _ _

theorem ang_line {T T' : Tri} {k0 k1 k2 m0 m1 m2 : Fin 3} (hk10 : k1 ≠ k0) (hk12 : k1 ≠ k2) (hk02 : k0 ≠ k2)
    (hm01 : m0 ≠ m1) (hm02 : m0 ≠ m2) (hm12 : m1 ≠ m2)
    (hP : T'.pts m0 = T.pts k1) {s : ℝ} (hs : 0 < s) (hX : T'.pts m1 - T.pts k1 = (-s) • (T.pts k0 - T.pts k1))
    (hQ : T'.pts m2 = T.pts k2 ∨ T'.pts m1 = T.pts k2) :
    T.angleAt k1 = Real.pi ∨ T.angleAt k1 + T'.angleAt m0 = Real.pi := by
  rw [angleAt_eq_corner' T hk10 hk12 hk02]
  have hv : T.pts k0 - T.pts k1 ≠ 0 := sub_ne_zero.mpr (fun h => hk10 (T.indep.injective h).symm)
  have e1 : (-s) • (T.pts k0 - T.pts k1) = s • (-(T.pts k0 - T.pts k1)) := by rw [smul_neg, neg_smul]
  rcases hQ with hQ | hQ
  · right
    rw [angleAt_eq_corner' T' hm01 hm02 hm12, hP, hQ]
    unfold cornerAngle EuclideanGeometry.angle
    simp only [vsub_eq_sub]
    rw [hX, e1, InnerProductGeometry.angle_smul_left_of_pos _ _ hs,
      InnerProductGeometry.angle_neg_left]
    ring
  · left
    unfold cornerAngle EuclideanGeometry.angle
    simp only [vsub_eq_sub]
    rw [← hQ, hX, e1, InnerProductGeometry.angle_smul_right_of_pos _ _ hs]
    exact InnerProductGeometry.angle_self_neg_of_nonzero hv

theorem fin3_two_labels : ∀ a b c : Fin 3, a ≠ b → a ≠ c → b ≠ c → c = 0 → (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) := by decide
theorem fin3_third_idx : ∀ m m' : Fin 3, m' ≠ m → ∃ w, w ≠ m ∧ w ≠ m' := by decide
theorem fin3_ang_idx : ∀ m0 m1 m' : Fin 3, m1 ≠ m0 → m' ≠ m0 → ∃ m2, m2 ≠ m0 ∧ m2 ≠ m1 ∧ (m' = m2 ∨ m' = m1) := by decide

theorem chord_gamma_core {C : CongruentRegionDissection N} {P : ConvPoly M} {idx : Fin N → Equiv.Perm (Fin 3)} (S : Ctx C P idx)
    {j1 : Fin N} {k0 k1 k2 : Fin 3} (hk10 : k1 ≠ k0) (hk20 : k2 ≠ k0) (hk21 : k2 ≠ k1)
    (hl0 : idx j1 k0 = 0) (hl1 : idx j1 k1 = 1) (hl2 : idx j1 k2 = 2)
    (hcapQ : cnt C idx ((C.tile j1).pts k2) 2 ≤ 1)
    (hother : ∃ j2, j2 ≠ j1 ∧ ∃ m m' : Fin 3, m' ≠ m ∧ (C.tile j2).pts m = (C.tile j1).pts k1 ∧ (C.tile j2).pts m' = (C.tile j1).pts k2) :
    ∃ j2 m, (C.tile j2).pts m = (C.tile j1).pts k1 ∧ idx j2 m = 2 ∧
      ∀ (j3 : Fin N) (n0 n1 : Fin 3) (s : ℝ), 0 < s → n1 ≠ n0 → (C.tile j3).pts n0 = (C.tile j1).pts k1 →
        (C.tile j3).pts n1 - (C.tile j1).pts k1 = (-s) • ((C.tile j1).pts k0 - (C.tile j1).pts k1) → j3 = j2 → False := by
  obtain ⟨j2, hne, m, m', hmm, hm, hm'⟩ := hother
  obtain ⟨w, hwm, hwm'⟩ := fin3_third_idx m m' hmm
  have hd2 : dist ((C.tile j2).pts m) ((C.tile j2).pts m') = slen C (idx j2 w) := tile_dist_third C idx S.hidx j2 hmm hwm hwm'
  have hd1 : dist ((C.tile j1).pts k1) ((C.tile j1).pts k2) = slen C (idx j1 k0) :=
    tile_dist_third C idx S.hidx j1 hk21 (Ne.symm hk10) (Ne.symm hk20)
  rw [hl0] at hd1
  rw [hm, hm'] at hd2
  have hw0 : idx j2 w = 0 := slen_inj S (hd2.symm.trans hd1)
  have hne1 : idx j2 m ≠ idx j2 m' := fun h => hmm ((idx j2).injective h).symm
  have hne2 : idx j2 m ≠ idx j2 w := fun h => hwm ((idx j2).injective h).symm
  have hne3 : idx j2 m' ≠ idx j2 w := fun h => hwm' ((idx j2).injective h).symm
  have hm2 : idx j2 m = 2 := by
    rcases fin3_two_labels _ _ _ hne1 hne2 hne3 hw0 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exfalso
      exact hne (corner_eq_of_cnt_le_one_h1 C idx hcapQ rfl hl2 hm' h2).symm
    · exact h1
  refine ⟨j2, m, hm, hm2, ?_⟩
  intro j3 n0 n1 s hs hn1 hn0 hX hj
  rw [hj] at hn0 hX
  have hn0m : n0 = m := (C.tile j2).indep.injective (hn0.trans hm.symm)
  subst hn0m
  obtain ⟨m2, hm2n0, hm2n1, hm2'⟩ := fin3_ang_idx n0 n1 m' hn1 hmm
  have hQ : (C.tile j2).pts m2 = (C.tile j1).pts k2 ∨ (C.tile j2).pts n1 = (C.tile j1).pts k2 := by
    rcases hm2' with h | h
    · left; rw [← h]; exact hm'
    · right; rw [← h]; exact hm'
  have hang := ang_line (T := C.tile j1) (T' := C.tile j2) (hk10) (Ne.symm hk21) (Ne.symm hk20) (Ne.symm hn1) (Ne.symm hm2n0) (Ne.symm hm2n1) hn0 hs hX hQ
  have hA1 := S.hidxA j1 k1
  have hA2 := S.hidxA j2 n0
  rw [hl1] at hA1
  rw [hm2] at hA2
  have hα0 : C.model.angleAt 0 ≠ 0 := fun h => S.hα ⟨0, by simp [h]⟩
  rcases hang with h | h
  · rw [← hA1, S.hβ] at h
    apply hα0; linarith
  · rw [← hA1, ← hA2, S.hβ, S.hγ] at h
    apply hα0; linarith

end Erdos634.Draft.LaczFormal.RG

#print axioms Erdos634.Draft.LaczFormal.RG.chord_gamma_core
#print axioms Erdos634.Draft.LaczFormal.RG.ang_line
