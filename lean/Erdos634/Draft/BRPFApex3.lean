import Mathlib
import Erdos634.Draft.BRPFApex2
import Erdos634.Draft.BRPFW4Sec3G
import Erdos634.Draft.BRPFW4T0

/-!
# BRPFApex3: the polar-angle core of the apex fan  (NOTE/UNAUDITED)
Credit: Michael Beeson and Rosu (Theorem 37 proof: three alpha tiles at the apex, the outer two with c edges on the legs, b edges against the middle tile), Laczkovich, Bonfioli, Zhang, Paliy, Herdt.

In a frame with the apex `B = 0`, all tile points in `y >= 0`, and all tile vertices `!= 0` with polar angle `<= 3 alpha`; three tiles `t1, t2, t3` with alpha at `B` and all others with angle 0 there:
their wedges are `[0, alpha], [alpha, 2 alpha], [2 alpha, 3 alpha]` in some order, and the printed end hypothesis (`ApexEnd`) holds for the leg along `(1,0)` or for the leg along any unit vector `dC` of polar angle `3 alpha`.
-/

open scoped Classical
open Erdos634.Geometry Erdos634.CertCoord Erdos634.Draft.SideRun

namespace Erdos634.Draft.BRPFW4

variable {N : ℕ}

theorem order3 {α l1 l2 l3 : ℝ} (hα : 0 < α) (a1 : 0 ≤ l1) (a2 : 0 ≤ l2) (a3 : 0 ≤ l3)
    (b1 : l1 ≤ 2 * α) (b2 : l2 ≤ 2 * α) (b3 : l3 ≤ 2 * α)
    (d12 : l1 + α ≤ l2 ∨ l2 + α ≤ l1) (d13 : l1 + α ≤ l3 ∨ l3 + α ≤ l1) (d23 : l2 + α ≤ l3 ∨ l3 + α ≤ l2) :
    l1 = α ∨ l2 = α ∨ l3 = α := by
  by_contra hne
  push_neg at hne
  obtain ⟨n1, n2, n3⟩ := hne
  rcases d12 with x | x <;> rcases d13 with y | y <;> rcases d23 with z | z <;>
    first
    | exact absurd (by linarith : l1 = α) n1
    | exact absurd (by linarith : l2 = α) n2
    | exact absurd (by linarith : l3 = α) n3


set_option maxHeartbeats 2000000 in
theorem apex_core (D : CongruentDissection N) (m k : ℕ) (hm : 1 ≤ m) (hmk : m < k)
    (hMod : Erdos634.Draft.FDBBaseBetaE1.HasSides D.model ((m : ℝ) * k) ((k : ℝ) ^ 2 - (m : ℝ) ^ 2) ((k : ℝ) ^ 2))
    (hy : ∀ i j, 0 ≤ ((D.tile i).pts j) 1)
    (hcone : ∀ i j, (D.tile i).pts j ≠ 0 → pol ((D.tile i).pts j) ≤ 3 * alphaT m k)
    (t1 t2 t3 : Fin N) (h12 : t1 ≠ t2) (h13 : t1 ≠ t3) (h23 : t2 ≠ t3)
    (a1 : (D.tile t1).localAngle 0 = alphaT m k) (a2 : (D.tile t2).localAngle 0 = alphaT m k)
    (a3 : (D.tile t3).localAngle 0 = alphaT m k)
    (dC : Plane) (hdC0 : dC ≠ 0) (hdC1 : 0 ≤ dC 1) (hpdC : pol dC = 3 * alphaT m k) :
    ApexEnd D k m 0 (mkPt 1 0) ∨ ApexEnd D k m 0 dC := by
  have hα := alphaT_pos_gen m k hm hmk
  have hβ := betaT_pos_gen m k hm hmk
  have hrel := rel_gen m k
  have hpi := Real.pi_pos
  set α := alphaT m k with hαd
  have hαπ : α < Real.pi := by linarith
  have hk : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hmk' : (m : ℝ) < k := by exact_mod_cast hmk
  have hc : (0 : ℝ) < (k : ℝ) ^ 2 := by positivity
  have hO1 : (0 : Plane) 1 = 0 := rfl
  -- wedge data
  have hW : ∀ t, (D.tile t).localAngle 0 = α → ∃ (kk jl jh : Fin 3) (lo hi : ℝ), jl ≠ kk ∧ jh ≠ kk ∧ jl ≠ jh ∧
      (D.tile t).pts kk = 0 ∧ lo < hi ∧ hi - lo = α ∧ 0 ≤ lo ∧ hi ≤ Real.pi ∧
      pol ((D.tile t).pts jl) = lo ∧ pol ((D.tile t).pts jh) = hi ∧
      ∀ φ : ℝ, 0 < φ → φ < Real.pi →
        ((0 < (((D.tile t).basis.coord (kk + 1)).linear (mkPt (Real.cos φ) (Real.sin φ))) ∧
          0 < (((D.tile t).basis.coord (kk + 2)).linear (mkPt (Real.cos φ) (Real.sin φ)))) ↔ (lo < φ ∧ φ < hi)) := by
    intro t ht
    obtain ⟨kk, hkk⟩ := vertex_of_angle (D := D) (i := t) (P := 0) (by rw [ht]; exact hα.ne') (by rw [ht]; exact hαπ)
    obtain ⟨lo, hi, hlt, hw, h0, hπ, ⟨jl, jh, hjl, hjh, hjj, pl, ph⟩, hf⟩ :=
      wedge_edges (D.tile t) kk (hy t) (by rw [hkk]; exact hO1)
    refine ⟨kk, jl, jh, lo, hi, hjl, hjh, hjj, hkk, hlt, ?_, h0, hπ, ?_, ?_, hf⟩
    · rw [hw, ← Erdos634.Geometry.Tri.localAngle_vertex, hkk]; exact ht
    · rw [hkk, sub_zero] at pl; exact pl
    · rw [hkk, sub_zero] at ph; exact ph
  choose! kk jl jh lo hi hP using hW
  have hbd : ∀ t, (D.tile t).localAngle 0 = α → hi t ≤ 3 * α := by
    intro t ht
    obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11⟩ := hP t ht
    have hne : (D.tile t).pts (jh t) ≠ 0 := by
      intro h
      have : (D.tile t).pts (jh t) = (D.tile t).pts (kk t) := by rw [h, p4]
      exact p2 ((D.tile t).indep.injective this)
    have := hcone t (jh t) hne
    rw [p10] at this; exact this
  have hdisj : ∀ t t', t ≠ t' → (D.tile t).localAngle 0 = α → (D.tile t').localAngle 0 = α →
      hi t ≤ lo t' ∨ hi t' ≤ lo t := by
    intro t t' htt' ht ht'
    obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11⟩ := hP t ht
    obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11⟩ := hP t' ht'
    exact wedge_disj D.toDissection htt' p4 q4 p7 p8 q7 q8 p5 q5 p11 q11
  -- the middle tile
  have hlo2 : ∀ t, (D.tile t).localAngle 0 = α → lo t + α = hi t := by
    intro t ht; obtain ⟨p1, p2, p3, p4, p5, p6, -⟩ := hP t ht; linarith
  obtain ⟨M, hMA, hMlo⟩ : ∃ M, (D.tile M).localAngle 0 = α ∧ lo M = α := by
    have := order3 (α := α) (l1 := lo t1) (l2 := lo t2) (l3 := lo t3) hα
      (hP t1 a1).2.2.2.2.2.2.1 (hP t2 a2).2.2.2.2.2.2.1 (hP t3 a3).2.2.2.2.2.2.1
      (by have := hbd t1 a1; have := hlo2 t1 a1; linarith) (by have := hbd t2 a2; have := hlo2 t2 a2; linarith)
      (by have := hbd t3 a3; have := hlo2 t3 a3; linarith)
      (by rcases hdisj t1 t2 h12 a1 a2 with h | h
          · left; rw [← hlo2 t1 a1] at h; exact h
          · right; rw [← hlo2 t2 a2] at h; exact h)
      (by rcases hdisj t1 t3 h13 a1 a3 with h | h
          · left; rw [← hlo2 t1 a1] at h; exact h
          · right; rw [← hlo2 t3 a3] at h; exact h)
      (by rcases hdisj t2 t3 h23 a2 a3 with h | h
          · left; rw [← hlo2 t2 a2] at h; exact h
          · right; rw [← hlo2 t3 a3] at h; exact h)
    rcases this with h | h | h
    · exact ⟨t1, a1, h⟩
    · exact ⟨t2, a2, h⟩
    · exact ⟨t3, a3, h⟩
  obtain ⟨M1, M2, M3, M4, M5, M6, M7, M8, M9, M10, M11⟩ := hP M hMA
  have hMhi : hi M = 2 * α := by linarith [hlo2 M hMA]
  -- the two edges of M at the apex
  set Xl := (D.tile M).pts (jl M) with hXl
  set Xh := (D.tile M).pts (jh M) with hXh
  have hXl0 : Xl ≠ 0 := by
    intro h
    have : (D.tile M).pts (jl M) = (D.tile M).pts (kk M) := by rw [← hXl, h, M4]
    exact M1 ((D.tile M).indep.injective this)
  have hXh0 : Xh ≠ 0 := by
    intro h
    have : (D.tile M).pts (jh M) = (D.tile M).pts (kk M) := by rw [← hXh, h, M4]
    exact M2 ((D.tile M).indep.injective this)
  have hM1 : (kk M) ≠ (jl M) := M1.symm
  have hM2 : (kk M) ≠ (jh M) := M2.symm
  have hHasV1 : HasV D M 0 Xl Xh := ⟨kk M, jl M, jh M, hM1, hM2, M3, M4.symm ▸ rfl, rfl, rfl⟩
  have hHasV2 : HasV D M 0 Xh Xl := ⟨kk M, jh M, jl M, hM2, hM1, M3.symm, M4.symm ▸ rfl, rfl, rfl⟩
  have hedges := alpha_edges D m k hm hmk hMod M hM1 hM2 M3 (by rw [M4]; exact hMA)
  rw [M4] at hedges
  have hdXl : dist (0 : Plane) Xl = ‖Xl‖ := by rw [dist_zero_left]
  have hdXh : dist (0 : Plane) Xh = ‖Xh‖ := by rw [dist_zero_left]
  -- the facts about a tile whose c edge lies along a ray
  have hray : ∀ (i₀ : Fin N) (E W : Plane) (θ : ℝ), HasV D i₀ 0 E W → (D.tile i₀).localAngle 0 = α →
      E ≠ 0 → pol E = θ → (θ = 0 ∨ θ = 3 * α) →
      (θ = 0 → lo i₀ = 0 ∧ pol W = α) ∧ (θ = 3 * α → lo i₀ = 2 * α ∧ pol W = 2 * α) := by
    intro i₀ E W θ hV hA hE0 hpE hθ
    obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11⟩ := hP i₀ hA
    obtain ⟨kv, mv, jv, hkm, hkj, hmj, hk0, hmE, hjW⟩ := hV
    have hkv : kv = kk i₀ := (D.tile i₀).indep.injective (hk0.trans p4.symm)
    have hmc : mv = jl i₀ ∨ mv = jh i₀ := by
      have key : ∀ a b c q : Fin 3, b ≠ a → c ≠ a → b ≠ c → q ≠ a → q = b ∨ q = c := by decide
      exact key _ _ _ _ p1 p2 p3 (by rw [← hkv]; exact hkm.symm)
    have hjc : jv = jl i₀ ∨ jv = jh i₀ := by
      have key : ∀ a b c q : Fin 3, b ≠ a → c ≠ a → b ≠ c → q ≠ a → q = b ∨ q = c := by decide
      exact key _ _ _ _ p1 p2 p3 (by rw [← hkv]; exact hkj.symm)
    have hpm : pol E = (if mv = jl i₀ then lo i₀ else hi i₀) := by
      rcases hmc with h | h
      · rw [if_pos h, ← hmE, h]; exact p9
      · have : mv ≠ jl i₀ := fun h' => p3 (h'.symm.trans h)
        rw [if_neg this, ← hmE, h]; exact p10
    have hjpol : pol W = (if jv = jl i₀ then lo i₀ else hi i₀) := by
      rcases hjc with h | h
      · rw [if_pos h, ← hjW, h]; exact p9
      · have : jv ≠ jl i₀ := fun h' => p3 (h'.symm.trans h)
        rw [if_neg this, ← hjW, h]; exact p10
    have hmj' : mv ≠ jv := hmj
    have hb3 := hbd i₀ hA
    have hl2 := hlo2 i₀ hA
    refine ⟨fun h0 => ?_, fun h3 => ?_⟩
    · subst h0
      rw [hpE] at hpm
      rcases hmc with h | h
      · rw [if_pos h] at hpm
        have : jv = jh i₀ := by
          rcases hjc with h' | h'
          · exact absurd (h.trans h'.symm) hmj'
          · exact h'
        rw [if_neg (fun h' => p3 (h'.symm.trans this))] at hjpol
        exact ⟨hpm.symm, by rw [hjpol]; linarith⟩
      · have : mv ≠ jl i₀ := fun h' => p3 (h'.symm.trans h)
        rw [if_neg this] at hpm
        exfalso; linarith
    · subst h3
      rw [hpE] at hpm
      rcases hmc with h | h
      · rw [if_pos h] at hpm
        exfalso; linarith
      · have hne : mv ≠ jl i₀ := fun h' => p3 (h'.symm.trans h)
        rw [if_neg hne] at hpm
        have : jv = jl i₀ := by
          rcases hjc with h' | h'
          · exact h'
          · exact absurd (h.trans h'.symm) hmj'
        rw [if_pos this] at hjpol
        exact ⟨by linarith, by rw [hjpol]; linarith⟩
  have hWne : ∀ (i₀ : Fin N) (W : Plane), HasV D i₀ 0 0 W → False := by
    intro i₀ W hV
    obtain ⟨kv, mv, jv, hkm, hkj, hmj, hk0, hmE, hjW⟩ := hV
    exact hkm ((D.tile i₀).indep.injective (hk0.trans hmE.symm))
  have hWne' : ∀ (i₀ : Fin N) (E W : Plane), HasV D i₀ 0 E W → W ≠ 0 := by
    intro i₀ E W hV hW0
    obtain ⟨kv, mv, jv, hkm, hkj, hmj, hk0, hmE, hjW⟩ := hV
    exact hkj ((D.tile i₀).indep.injective (hk0.trans (hW0 ▸ hjW).symm))
  by_cases hc1 : ‖Xl‖ = (k : ℝ) ^ 2
  · left
    intro i₀ E W hV _ hE hAng
    have hE' : E = (k : ℝ) ^ 2 • mkPt 1 0 := by rw [hE, zero_add]
    have hmkne : (mkPt 1 0 : Plane) ≠ 0 := by
      intro h; have := congrArg (fun x : Plane => x 0) h; simp at this
    have hE0 : E ≠ 0 := by
      rw [hE']; exact smul_ne_zero hc.ne' hmkne
    have hpE : pol E = 0 := by
      rw [hE', pol_smul hc]; exact pol_edge_zero (by simp) (by simp)
    obtain ⟨hl0, hpW⟩ := (hray i₀ E W 0 hV hAng hE0 hpE (Or.inl rfl)).1 rfl
    have hW0 := hWne' i₀ E W hV
    have hWy : 0 ≤ W 1 := by
      obtain ⟨kv, mv, jv, hkm, hkj, hmj, hk0, hmE, hjW⟩ := hV
      rw [← hjW]; exact hy i₀ jv
    refine ⟨M, ?_, Xl, Xh, ‖Xl‖ / ‖W‖, ?_, hHasV1, ?_, Or.inr ?_⟩
    · intro hMi; rw [hMi] at hMlo; rw [hl0] at hMlo; exact hα.ne hMlo
    · exact div_pos (norm_pos_of_ne hXl0) (norm_pos_of_ne hW0)
    · rw [zero_add, sub_zero]
      exact eq_smul_of_pol_eq hXl0 hW0 (hy M (jl M)) hWy (by rw [M9, hMlo, hpW])
    · rw [dist_zero_right]; exact hc1
  · right
    have hXh_c : ‖Xh‖ = (k : ℝ) ^ 2 := by
      rcases hedges with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · rw [dist_zero_left] at e2; exact e2
      · rw [dist_zero_left] at e1; exact absurd e1 hc1
    intro i₀ E W hV _ hE hAng
    have hE' : E = (k : ℝ) ^ 2 • dC := by rw [hE, zero_add]
    have hE0 : E ≠ 0 := by
      rw [hE']; exact smul_ne_zero hc.ne' hdC0
    have hpE : pol E = 3 * α := by
      rw [hE', pol_smul hc]; exact hpdC
    obtain ⟨hl0, hpW⟩ := (hray i₀ E W (3 * α) hV hAng hE0 hpE (Or.inr rfl)).2 rfl
    have hW0 := hWne' i₀ E W hV
    have hWy : 0 ≤ W 1 := by
      obtain ⟨kv, mv, jv, hkm, hkj, hmj, hk0, hmE, hjW⟩ := hV
      rw [← hjW]; exact hy i₀ jv
    refine ⟨M, ?_, Xh, Xl, ‖Xh‖ / ‖W‖, ?_, hHasV2, ?_, Or.inr ?_⟩
    · intro hMi; rw [hMi] at hMlo; rw [hl0] at hMlo; linarith
    · exact div_pos (norm_pos_of_ne hXh0) (norm_pos_of_ne hW0)
    · rw [zero_add, sub_zero]
      exact eq_smul_of_pol_eq hXh0 hW0 (hy M (jh M)) hWy (by rw [M10, hMhi, hpW])
    · rw [dist_zero_right]; exact hXh_c

end Erdos634.Draft.BRPFW4

#print axioms Erdos634.Draft.BRPFW4.apex_core
#print axioms Erdos634.Draft.BRPFW4.order3
