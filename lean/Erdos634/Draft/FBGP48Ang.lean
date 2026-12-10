-- PROMOTED 2026-11-19 (internal notes) from FBG_P48Ang_Scratch20261116.lean by plain copy: statements and proofs unchanged; the 'scratch, never imported' wording below is the original header. NOTE/UNAUDITED (internal, one reader). Credit: Beeson, Beeson-Rosu, Laczkovich, Zhang, Paliy as in the original header.
import Erdos634.Draft.LaczFormalRG12ShapeTile
import Erdos634.Draft.LaczFormalRG4Wit

/-!
# FBG_P48Ang_Scratch20261116 (scratch, never imported; internal notes AI reader 2026-11-16, the build)
G-RG-5d: the literal angle data of Laczkovich (DCG 48 (2012)) Lemma 4.8 as a corollary of `pair_shape_tiles`:
two tiles with a common side `UV` of length `c` on opposite sides form a PARALLELOGRAM (angles `alpha+beta` at `U` and `V`, `gamma`, `gamma` at the other two corners)
or a KITE (angles `2 A(t_U)` at `U`, `2 A(t_V)` at `V`, `gamma`, `gamma`, where `{t_U, t_V} = {alpha, beta}`).  UNAUDITED.  Credit: Laczkovich, Beeson, Beeson-Zhang.
-/
open scoped Classical Fin.NatCast
open Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal.Graph Erdos634.Draft.LaczFormal.Thm21 Erdos634.TilePlacement Erdos634.CertCoord

namespace Erdos634.Draft.LaczFormal.RG
namespace FBGP48

variable {N : ℕ}

theorem sum_ab (A : Fin 3 → ℝ) : ∀ x y : Fin 3, x ≠ y → x ≠ 2 → y ≠ 2 → A x + A y = A 0 + A 1 := by
  intro x y
  fin_cases x <;> fin_cases y <;> simp <;> first | exact add_comm _ _ | skip

theorem pair_shape_angles (D : CongruentRegionDissection N) (idx : Fin N → Equiv.Perm (Fin 3))
    (hidx : ∀ i k k', dist ((D.tile i).pts k) ((D.tile i).pts k') = dist (D.model.pts (idx i k)) (D.model.pts (idx i k')))
    (hidxA : ∀ i v, D.model.angleAt (idx i v) = (D.tile i).angleAt v)
    (h0 : slen D 0 ≠ slen D 2) (h1 : slen D 1 ≠ slen D 2) {i j : Fin N} {d : V2} {U V : Plane}
    (hS : TriStep (D.tile i) d U V) (hS' : TriStep (D.tile j) (neg2 d) V U) (hc : dist U V = slen D 2) :
    ∃ kk f g kk' f' g' : Fin 3, (D.tile i).pts kk = U ∧ (D.tile i).pts f = V ∧ (D.tile j).pts kk' = V ∧ (D.tile j).pts f' = U ∧
      idx i g = 2 ∧ idx j g' = 2 ∧
      (D.tile i).angleAt g = D.model.angleAt 2 ∧ (D.tile j).angleAt g' = D.model.angleAt 2 ∧
      -- KITE: reflection of the third vertex in the line UV; angle 2 A(type at U) at U and 2 A(type at V) at V
      ((((((V 0 - U 0) ^ 2 + (V 1 - U 1) ^ 2) * (((D.tile j).pts g') 0 - U 0) = 2 * ((V 0 - U 0) * ((D.tile i).pts g 0 - U 0) + (V 1 - U 1) * ((D.tile i).pts g 1 - U 1)) * (V 0 - U 0) - ((V 0 - U 0) ^ 2 + (V 1 - U 1) ^ 2) * ((D.tile i).pts g 0 - U 0) ∧
          ((V 0 - U 0) ^ 2 + (V 1 - U 1) ^ 2) * (((D.tile j).pts g') 1 - U 1) = 2 * ((V 0 - U 0) * ((D.tile i).pts g 0 - U 0) + (V 1 - U 1) * ((D.tile i).pts g 1 - U 1)) * (V 1 - U 1) - ((V 0 - U 0) ^ 2 + (V 1 - U 1) ^ 2) * ((D.tile i).pts g 1 - U 1))) ∧
        (D.tile i).angleAt kk + (D.tile j).angleAt f' = 2 * D.model.angleAt (idx i kk) ∧
        (D.tile i).angleAt f + (D.tile j).angleAt kk' = 2 * D.model.angleAt (idx i f)) ∨
       -- PARALLELOGRAM: point reflection; alpha + beta at U and at V
       ((((D.tile j).pts g') 0 = U 0 + V 0 - (D.tile i).pts g 0 ∧ ((D.tile j).pts g') 1 = U 1 + V 1 - (D.tile i).pts g 1) ∧
        (D.tile i).angleAt kk + (D.tile j).angleAt f' = D.model.angleAt 0 + D.model.angleAt 1 ∧
        (D.tile i).angleAt f + (D.tile j).angleAt kk' = D.model.angleAt 0 + D.model.angleAt 1)) := by
  obtain ⟨kk, f, g, kk', f', g', e1, e2, e3, e4, ig, ig', hcase⟩ := pair_shape_tiles D idx hidx h0 h1 hS hS' hc
  have s2 : slen D 2 = dist (D.model.pts 0) (D.model.pts 1) :=
    (dist_model_opp D 0 1 2 (by decide) (by decide) (by decide)).symm
  have s2pos : 0 < slen D 2 := by
    rw [s2]; exact dist_pos.mpr (fun h => absurd (D.model.indep.injective h) (by decide))
  have hUV : U ≠ V := fun h => by rw [h, dist_self] at hc; linarith
  have hkf : kk ≠ f := fun h => hUV (by rw [← e1, ← e2, h])
  have key : ∀ x y : Fin 3, x ≠ y → dist (D.model.pts x) (D.model.pts y) = slen D 2 → x ≠ 2 ∧ y ≠ 2 := by
    intro x y hxy h
    fin_cases x <;> fin_cases y
    · exact absurd rfl hxy
    · exact ⟨by decide, by decide⟩
    · have := dist_model_opp D 0 2 1 (by decide) (by decide) (by decide)
      exact absurd (this.symm.trans h) h1
    · exact ⟨by decide, by decide⟩
    · exact absurd rfl hxy
    · have := dist_model_opp D 1 2 0 (by decide) (by decide) (by decide)
      exact absurd (this.symm.trans h) h0
    · have := dist_model_opp D 2 0 1 (by decide) (by decide) (by decide)
      exact absurd (this.symm.trans h) h1
    · have := dist_model_opp D 2 1 0 (by decide) (by decide) (by decide)
      exact absurd (this.symm.trans h) h0
    · exact absurd rfl hxy
  have hne : idx i kk ≠ idx i f := fun h => hkf ((idx i).injective h)
  have hd : dist (D.model.pts (idx i kk)) (D.model.pts (idx i f)) = slen D 2 := by
    rw [← hidx i kk f, e1, e2]; exact hc
  obtain ⟨t1, t2⟩ := key _ _ hne hd
  have A := fun v => (hidxA i v).symm
  have A' := fun v => (hidxA j v).symm
  have S := sum_ab D.model.angleAt _ _ hne t1 t2
  have S' := sum_ab D.model.angleAt _ _ hne.symm t2 t1
  refine ⟨kk, f, g, kk', f', g', e1, e2, e3, e4, ig, ig', ?_, ?_, ?_⟩
  · rw [A g, ig]
  · rw [A' g', ig']
  · rcases hcase with ⟨hco, k1, k2⟩ | ⟨hco, k1, k2⟩
    · refine Or.inl ⟨hco, ?_, ?_⟩
      · rw [A kk, A' f', k1]; ring
      · rw [A f, A' kk', k2]; ring
    · refine Or.inr ⟨hco, ?_, ?_⟩
      · rw [A kk, A' f', k1]; exact S
      · rw [A f, A' kk', k2]; exact S'

/-- NON-VACUITY: the hypotheses of `pair_shape_angles` are met by the two tiles of the real parallelogram `wTiling` (tile `(a, 1, 2)`, `a = (1+sqrt 13)/2`, `NotComb`)
along their common side `U = (1,0)`, `V = (s,t)` of length `c = 2 = slen 2`; the corollary is applied there. -/
theorem wT_pair_instance : ∃ idx : Fin 2 → Equiv.Perm (Fin 3), ∃ kk f g kk' f' g' : Fin 3,
    (wTiling.C.tile 0).pts kk = mkPt 1 0 ∧ (wTiling.C.tile 0).pts f = mkPt wS wT ∧
    (wTiling.C.tile 1).pts kk' = mkPt wS wT ∧ (wTiling.C.tile 1).pts f' = mkPt 1 0 ∧
    idx 0 g = 2 ∧ idx 1 g' = 2 ∧ (wTiling.C.tile 0).angleAt g = wTiling.C.model.angleAt 2 ∧
    (wTiling.C.tile 1).angleAt g' = wTiling.C.model.angleAt 2 := by
  obtain ⟨idx, hA, -⟩ := pDiss_regular (b := 1) (s := wS) one_pos wT_pos
  have hidx := idx_dist_of_angle wTiling.C idx hA
  have hwT := wT_pos
  have hS : TriStep (wTiling.C.tile 0) (toV2 (mkPt wS wT - mkPt 1 0)) (mkPt 1 0) (mkPt wS wT) := by
    refine ⟨0, 1, 2, rfl, rfl, by decide, by decide, by decide, ?_, ?_⟩
    · unfold Par
      simp only [crs, dt, toV2, PiLp.sub_apply, mkPt_zero, mkPt_one]
      constructor <;> nlinarith [sq_nonneg (wS - 1), sq_nonneg wT, mul_pos hwT hwT]
    · show 0 < crs _ (toV2 (mkPt 0 0 - mkPt 1 0))
      simp only [crs, toV2, PiLp.sub_apply, mkPt_zero, mkPt_one]
      nlinarith
  have hS' : TriStep (wTiling.C.tile 1) (neg2 (toV2 (mkPt wS wT - mkPt 1 0))) (mkPt wS wT) (mkPt 1 0) := by
    refine ⟨0, 1, 2, rfl, rfl, by decide, by decide, by decide, ?_, ?_⟩
    · unfold Par
      simp only [crs, dt, neg2, toV2, PiLp.sub_apply, mkPt_zero, mkPt_one]
      constructor <;> nlinarith [sq_nonneg (wS - 1), sq_nonneg wT, mul_pos hwT hwT]
    · show 0 < crs _ (toV2 (mkPt (1 + wS) wT - mkPt wS wT))
      simp only [crs, neg2, toV2, PiLp.sub_apply, mkPt_zero, mkPt_one]
      nlinarith
  have hc : dist (mkPt 1 0) (mkPt wS wT) = slen wTiling.C 2 := (show slen wTiling.C 2 = dist (mkPt 1 0) (mkPt wS wT) from rfl).symm
  have h0 : slen wTiling.C 0 ≠ slen wTiling.C 2 := by
    rw [wDiss_slen0, wDiss_slen2]; intro h; exact wA_irrational ⟨2, by rw [h]; norm_num⟩
  have h1 : slen wTiling.C 1 ≠ slen wTiling.C 2 := by
    rw [wDiss_slen1, wDiss_slen2]; norm_num
  obtain ⟨kk, f, g, kk', f', g', e1, e2, e3, e4, ig, ig', a1, a2, -⟩ :=
    pair_shape_angles wTiling.C idx hidx hA h0 h1 hS hS' hc
  exact ⟨idx, kk, f, g, kk', f', g', e1, e2, e3, e4, ig, ig', a1, a2⟩

end FBGP48
end Erdos634.Draft.LaczFormal.RG

#print axioms Erdos634.Draft.LaczFormal.RG.FBGP48.pair_shape_angles
#print axioms Erdos634.Draft.LaczFormal.RG.FBGP48.wT_pair_instance
