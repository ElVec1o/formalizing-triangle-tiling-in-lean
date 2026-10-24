-- Draft/LaczFormalDCG19Ear22.lean -- STEP G1+G2 ASSEMBLED: `ear_case`.  For a SimplePoly P on `Fin (m+3)` whose vertex 0 is weakly leftmost, with ear (u,v,w) = (v_{m+2}, v_0, v_1) positively oriented
--   and no other vertex in the closed ear triangle, the cut loop Q = (v_1, ..., v_{m+2}) satisfies parity(Q) = 0 on the open triangle and
--   parity(P) = 1  <->  parity(Q) = 1 or x in the open triangle (off the three edge lines).  (hv, hl, hdis of `ear_step` are DERIVED from simplicity.)
-- NOTE, UNAUDITED.  Credit: Laczkovich (DCG 19 (1998), Thm 4), Beeson-Zhang.
import Erdos634.Draft.LaczFormalDCG19Ear21

open scoped Classical
open Erdos634.Geometry
open Erdos634.Draft.LaczFormal4
open Fin.NatCast

namespace Erdos634.Draft.LaczFormal4E

theorem ear_hyps {m : ℕ} (P : SimplePoly (m + 3)) (hA : 0 < oriP (VN P (m + 2)) (VN P 0) (VN P 1))
    (hleft : ∀ i : Fin (m + 3), (VN P 0) 0 ≤ (P.v i) 0)
    (hempty : ∀ t : ℕ, 2 ≤ t → t ≤ m + 1 → OutTri (VN P (m + 2)) (VN P 0) (VN P 1) (VN P t)) :
    VN P 0 ∉ bndF (fun j : Fin (m + 2) => P.v j.succ) ∧
    (∀ q ∈ bndF (fun j : Fin (m + 2) => P.v j.succ), (VN P 0) 0 ≤ q 0) ∧
    (∀ q ∈ bndF (fun j : Fin (m + 2) => P.v j.succ), q ∉ openTri (VN P (m + 2)) (VN P 0) (VN P 1)) := by
  have hleftN : ∀ t : ℕ, (VN P 0) 0 ≤ (VN P t) 0 := fun t => hleft _
  have hwhere : ∀ q ∈ bndF (fun j : Fin (m + 2) => P.v j.succ),
      (q ∈ segment ℝ (VN P (m + 2)) (VN P 1)) ∨ (∃ k : ℕ, k ≤ m ∧ q ∈ segment ℝ (VN P (k + 1)) (VN P (k + 2))) := by
    intro q hq
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hq
    rcases Qedge P j with ⟨_, e1, e2⟩ | ⟨hj1, e1, e2⟩
    · left; simpa [e1, e2] using hj
    · right; exact ⟨j.val, hj1, by simpa [e1, e2] using hj⟩
  refine ⟨?_, ?_, ?_⟩
  · intro hv
    rcases hwhere _ hv with h | ⟨k, hk, h⟩
    · have := oriP_seg_zero' _ _ _ h
      rw [oriP_cyc, oriP_cyc] at this; linarith
    · have hf := edge_facts P (k + 1) (by omega) (by omega)
      have := hf.2.2.2 _ h (left_mem_segment ℝ _ _)
      rw [← this, oriP_self_right] at hA; exact lt_irrefl _ hA
  · intro q hq
    rcases hwhere _ hq with h | ⟨k, hk, h⟩
    · obtain ⟨a, b, ha, hb, hab, rfl⟩ := h
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have e : a * (VN P 0) 0 + b * (VN P 0) 0 = (VN P 0) 0 := by rw [← add_mul, hab, one_mul]
      nlinarith [mul_nonneg ha (sub_nonneg.2 (hleftN (m + 2))), mul_nonneg hb (sub_nonneg.2 (hleftN 1))]
    · obtain ⟨a, b, ha, hb, hab, rfl⟩ := h
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have e : a * (VN P 0) 0 + b * (VN P 0) 0 = (VN P 0) 0 := by rw [← add_mul, hab, one_mul]
      nlinarith [mul_nonneg ha (sub_nonneg.2 (hleftN (k + 1))), mul_nonneg hb (sub_nonneg.2 (hleftN (k + 2)))]
  · intro q hq hqT
    rcases hwhere _ hq with h | ⟨k, hk, h⟩
    · have := oriP_seg_zero' _ _ _ h
      have h3 := hqT.2.2
      linarith
    · have hf := edge_facts P (k + 1) (by omega) (by omega)
      have hp : VN P (k + 1) = VN P 1 ∨ OutTri (VN P (m + 2)) (VN P 0) (VN P 1) (VN P (k + 1)) := by
        by_cases hk0 : k = 0
        · left; subst hk0; rfl
        · right; exact hempty (k + 1) (by omega) (by omega)
      have hr : VN P (k + 2) = VN P (m + 2) ∨ OutTri (VN P (m + 2)) (VN P 0) (VN P 1) (VN P (k + 2)) := by
        by_cases hkm : k = m
        · left; subst hkm; rfl
        · right; exact hempty (k + 2) (by omega) (by omega)
      exact seg_miss_openTri _ _ _ _ _ hA hp hr hf.1 hf.2.1 hf.2.2.1 hf.2.2.2 q h hqT

end Erdos634.Draft.LaczFormal4E

#print axioms Erdos634.Draft.LaczFormal4E.ear_hyps
