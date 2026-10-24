-- Draft/LaczFormalDCG19Ear75.lean -- H1 DISCHARGED: `exists_dissection`.  Every SimpleLoop on k ≥ 3 vertices with injective vertex map has a RegionDissection of `loopRegion P` by exactly k-2 triangles
--   (strong induction on k: base `tri_dissection`; step `exists_ear_or_diagonal_reg` normalization, then `ear_dissection` (empty ear) or `diag_dissection` (diagonal split)).
--   For k ≥ 4 injectivity is automatic (`inj_P`).
-- NOTE, UNAUDITED.  Credit: Laczkovich (DCG 19 (1998), Thm 4), Beeson-Zhang.
import Erdos634.Draft.LaczFormalDCG19Ear74

open scoped Classical
open Erdos634.Geometry Erdos634.RegionDissection
open Erdos634.Draft.LaczFormal4
open Fin.NatCast

namespace Erdos634.Draft.LaczFormal4E

theorem P1_inj {m : ℕ} {P : SimpleLoop (m + 3)} {t : ℕ} (H : SplitHyp P t) : Function.Injective (P1 H).v := by
  have ht1 := H.ht1
  have ht2 := H.ht2
  have hv : ∀ j : Fin (t + 1), (P1 H).v j = VNL P j.val := fun j => by
    show f1 P t j.val = _; exact f1_lt P t j.val (by have := j.isLt; omega)
  intro a b h
  rw [hv, hv] at h
  exact Fin.ext (VNL_inj P H.hm _ _ (by have := a.isLt; omega) (by have := b.isLt; omega) h)

theorem P2_inj {m : ℕ} {P : SimpleLoop (m + 3)} {t : ℕ} (H : SplitHyp P t) (r : ℕ) (hr : t + r = m + 3) :
    Function.Injective (P2 H r hr).v := by
  have ht1 := H.ht1
  have ht2 := H.ht2
  have hv : ∀ j : Fin (r + 1), (P2 H r hr).v j = VNL P (t + j.val) := fun j => by
    show f2 P t r j.val = _; exact f2_lt P t r j.val (by have := j.isLt; omega)
  intro a b h
  rw [hv, hv] at h
  have ha := a.isLt
  have hb := b.isLt
  apply Fin.ext
  by_cases ha' : t + a.val = m + 3 <;> by_cases hb' : t + b.val = m + 3
  · omega
  · rw [ha', VNL_m3] at h
    have := VNL_inj P H.hm 0 (t + b.val) (by omega) (by omega) h
    omega
  · rw [hb', VNL_m3] at h
    have := VNL_inj P H.hm (t + a.val) 0 (by omega) (by omega) h
    omega
  · have := VNL_inj P H.hm (t + a.val) (t + b.val) (by omega) (by omega) h
    omega

theorem exists_dissection : ∀ (k : ℕ) [NeZero k], 3 ≤ k → ∀ P : SimpleLoop k, Function.Injective P.v →
    ∃ (N : ℕ) (E : RegionDissection N), N + 2 = k ∧ E.region = loopRegion P := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro _ hk P hinj
    rcases (show k = 3 ∨ 4 ≤ k by omega) with h3 | h4
    · subst h3; exact tri_dissection P hinj
    · obtain ⟨m, rfl⟩ : ∃ m, k = m + 3 := ⟨k - 3, by omega⟩
      have hm : 1 ≤ m := by omega
      obtain ⟨P', hreg, hinj', -, hA, hleft, hlex, hcase⟩ := exists_ear_or_diagonal_reg P hm
      have hinj'' := hinj' hinj
      rcases hcase with hempty | ⟨t, H⟩
      · have hQinj : Function.Injective (cutLoop P' hm hA hempty).v := fun a b h => Fin.succ_injective _ (hinj'' h)
        obtain ⟨N1, E1, hN1, hreg1⟩ := ih (m + 2) (by omega) (by omega) (cutLoop P' hm hA hempty) hQinj
        obtain ⟨N, E, hN, hE⟩ := ear_dissection P' hm hA hleft hempty ⟨N1, E1, hN1, hreg1⟩
        exact ⟨N, E, hN, by rw [hE, hreg]⟩
      · have ht1 := H.ht1
        have ht2 := H.ht2
        obtain ⟨r, hr⟩ : ∃ r, t + r = m + 3 := ⟨m + 3 - t, by omega⟩
        obtain ⟨N1, E1, hN1, hreg1⟩ := ih (t + 1) (by omega) (by omega) (P1 H) (P1_inj H)
        obtain ⟨N2, E2, hN2, hreg2⟩ := ih (r + 1) (by omega) (by omega) (P2 H r hr) (P2_inj H r hr)
        obtain ⟨N, E, hN, hE⟩ := diag_dissection H r hr hlex ⟨N1, E1, hN1, hreg1⟩ ⟨N2, E2, hN2, hreg2⟩
        exact ⟨N, E, hN, by rw [hE, hreg]⟩

end Erdos634.Draft.LaczFormal4E

#print axioms Erdos634.Draft.LaczFormal4E.exists_dissection
