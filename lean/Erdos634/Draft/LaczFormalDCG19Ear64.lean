-- Draft/LaczFormalDCG19Ear64.lean -- STEP E6b: the reverse edge inclusion edgeSetP Q ⊆ edgeSetP P ∪ closedTri, and the sharper edgeSetP P ⊆ edgeSetP Q ∪ {oriP u v = 0} ∪ {oriP v w = 0} (so the open ear triangle misses edgeSetP P).
-- NOTE, UNAUDITED.  Credit: Laczkovich (DCG 19 (1998), Thm 4), Beeson-Zhang.
import Erdos634.Draft.LaczFormalDCG19Ear63

open scoped Classical
open Erdos634.Geometry Erdos634.RegionDissection
open Erdos634.Draft.LaczFormal4
open Fin.NatCast
open Erdos634.Draft.LaczFormal.WN (windP edgeSetP)

namespace Erdos634.Draft.LaczFormal4E

theorem edgeQ_sub {m : ℕ} (P : SimpleLoop (m + 3)) (hA : 0 < oriP (VNL P (m + 2)) (VNL P 0) (VNL P 1)) :
    edgeSetP (fun j : Fin (m + 2) => P.v j.succ) ⊆ edgeSetP P.v ∪ closedTri (VNL P (m + 2)) (VNL P 0) (VNL P 1) := by
  obtain ⟨hu, hv, hw⟩ := mem_closedTri_vertices _ _ _ hA
  intro z hz
  obtain ⟨j, hzj⟩ := Set.mem_iUnion.mp hz
  have hj := j.isLt
  rcases QedgeL P j with ⟨hj1, e1, e2⟩ | ⟨hj1, e1, e2⟩
  · right
    have : z ∈ segment ℝ (P.v j.succ) (P.v (j + 1).succ) := hzj
    rw [e1, e2] at this
    rw [VN_oneL] at *
    exact seg_sub_closedTri _ _ _ _ _ hu hw (by simpa [VN_oneL] using this)
  · left
    refine Set.mem_iUnion.mpr ⟨((j.val + 1 : ℕ) : Fin (m + 3)), ?_⟩
    have : z ∈ segment ℝ (P.v j.succ) (P.v (j + 1).succ) := hzj
    rw [e1, e2] at this
    have e3 : ((j.val + 1 : ℕ) : Fin (m + 3)) + 1 = ((j.val + 2 : ℕ) : Fin (m + 3)) := by rw [← Nat.cast_succ]
    rw [e3]; exact this

theorem edgeP_sub' {m : ℕ} (P : SimpleLoop (m + 3)) :
    ∀ z ∈ edgeSetP P.v, z ∈ edgeSetP (fun j : Fin (m + 2) => P.v j.succ) ∨ oriP (VNL P (m + 2)) (VNL P 0) z = 0 ∨ oriP (VNL P 0) (VNL P 1) z = 0 := by
  intro z hz
  obtain ⟨i, hzi⟩ := Set.mem_iUnion.mp hz
  have hi := i.isLt
  have e0 : VNL P 0 = P.v 0 := VN_zeroL P
  by_cases h0 : i.val = 0
  · right; right
    have : i = 0 := Fin.ext h0
    subst this
    rw [zero_add, ← VN_oneL P, ← e0] at hzi
    exact oriP_seg_zero _ _ _ hzi
  by_cases hl : i.val = m + 2
  · right; left
    have : i = ((m + 2 : ℕ) : Fin (m + 3)) := Fin.ext (by rw [Fin.val_natCast, Nat.mod_eq_of_lt (by omega)]; exact hl)
    subst this
    have h1 : ((m + 2 : ℕ) : Fin (m + 3)) + 1 = 0 := by
      rw [← Nat.cast_succ]; exact Fin.natCast_self (m + 3)
    rw [h1] at hzi
    have e3 : P.v ((m + 2 : ℕ) : Fin (m + 3)) = VNL P (m + 2) := rfl
    rw [e3, ← e0] at hzi
    exact oriP_seg_zero _ _ _ hzi
  · left
    obtain ⟨j, hj⟩ : ∃ j : Fin (m + 2), j.val = i.val - 1 := ⟨⟨i.val - 1, by omega⟩, rfl⟩
    rcases QedgeL P j with ⟨hj1, _, _⟩ | ⟨hj1, e1, e2⟩
    · omega
    · refine Set.mem_iUnion.mpr ⟨j, ?_⟩
      have hi' : i = ((j.val + 1 : ℕ) : Fin (m + 3)) := Fin.ext (by rw [Fin.val_natCast, Nat.mod_eq_of_lt (by omega)]; omega)
      have eq1 : P.v j.succ = P.v i := by rw [e1, hi']; rfl
      have eq2 : P.v (j + 1).succ = P.v (i + 1) := by
        rw [e2, hi', ← Nat.cast_succ]; rfl
      show z ∈ segment ℝ (P.v j.succ) (P.v (j + 1).succ)
      rw [eq1, eq2]; exact hzi

end Erdos634.Draft.LaczFormal4E
