import Mathlib
import Erdos634.Draft.L1990NC3B

/-!
# Laczkovich, Combinatorica 10 (1990), Theorem 1 -- non-convex part NC3-C: the region of a simple polygon is `GoodP`

NOTE, UNAUDITED.  Credit: Laczkovich (DCG 19 (1998), Thm 4; Combinatorica 10 (1990), Thm 1), Beeson-Zhang.

`invP_all`: for every injective `SimpleLoop`, `GoodP (loopRegion P)` (region minus any finite set is preconnected) and every
edge lies in the region.  Ear / diagonal induction following `exists_dissection_phi_vtx` (Ear95); the glueing uses
`goodP_union` along the chord / the diagonal, an edge of the smaller polygon contained in the glued triangle / other piece.
-/

open scoped Classical
open Erdos634.Geometry Erdos634.RegionDissection
open Erdos634.Draft.LaczFormal4 Erdos634.Draft.LaczFormal4E
open Fin.NatCast
open Erdos634.Draft.LaczFormal.WN (windP wind turnSum angStep edgeSetP edgeSet)
open Erdos634.Laczkovich.L1990NC3

namespace Erdos634.Laczkovich.L1990NC3

def InvP {n : ℕ} [NeZero n] (P : SimpleLoop n) : Prop := GoodP (loopRegion P) ∧ edgeSetP P.v ⊆ loopRegion P

theorem chord_edgeQ {m : ℕ} (P : SimpleLoop (m + 3)) :
    segment ℝ (VNL P (m + 2)) (VNL P 1) ⊆ edgeSetP (fun j : Fin (m + 2) => P.v j.succ) := by
  intro z hz
  refine Set.mem_iUnion.mpr ⟨Fin.last (m + 1), ?_⟩
  have h1 : (fun j : Fin (m + 2) => P.v j.succ) (Fin.last (m + 1)) = VNL P (m + 2) := by
    have e : ((m + 2 : ℕ) : Fin (m + 3)) = Fin.last (m + 2) := Fin.natCast_eq_last (m + 2)
    show P.v (Fin.last (m + 1)).succ = P.v ((m + 2 : ℕ) : Fin (m + 3))
    rw [e, Fin.succ_last]
  have h2 : (fun j : Fin (m + 2) => P.v j.succ) (Fin.last (m + 1) + 1) = VNL P 1 := by
    simp [VNL, Fin.last_add_one]
  rw [h1, h2]; exact hz

theorem invP_ear {m : ℕ} (P : SimpleLoop (m + 3)) (hm : 1 ≤ m) (hA : 0 < oriP (VNL P (m + 2)) (VNL P 0) (VNL P 1))
    (hleft : ∀ i : Fin (m + 3), (VNL P 0) 0 ≤ (P.v i) 0)
    (hempty : ∀ t : ℕ, 2 ≤ t → t ≤ m + 1 → OutTri (VNL P (m + 2)) (VNL P 0) (VNL P 1) (VNL P t))
    (hQ : InvP (cutLoop P hm hA hempty)) : InvP P := by
  obtain ⟨heq, _⟩ := ear_region_eq P hm hA hleft hempty
  obtain ⟨hu, hv, hw⟩ := mem_closedTri_vertices _ _ _ hA
  have hne : VNL P (m + 2) ≠ VNL P 1 := fun h => by
    have := VNL_inj P hm (m + 2) 1 (by omega) (by omega) h
    omega
  have hchordT : segment ℝ (VNL P (m + 2)) (VNL P 1) ⊆ closedTri (VNL P (m + 2)) (VNL P 0) (VNL P 1) :=
    fun z hz => seg_sub_closedTri _ _ _ _ _ hu hw hz
  have hchordQ : segment ℝ (VNL P (m + 2)) (VNL P 1) ⊆ loopRegion (cutLoop P hm hA hempty) :=
    fun z hz => hQ.2 (chord_edgeQ P hz)
  refine ⟨?_, ?_⟩
  · rw [heq]
    exact goodP_union hQ.1 (goodP_closedTri _ _ _ hA)
      ((segment_infinite hne).mono (fun z hz => ⟨hchordQ hz, hchordT hz⟩))
  · intro z hz
    rw [heq]
    rcases edgeP_sub P hA hz with h | h
    · exact Or.inl (hQ.2 h)
    · exact Or.inr h

theorem invP_diag {m : ℕ} {P : SimpleLoop (m + 3)} {t : ℕ} (H : SplitHyp P t) (r : ℕ) (hr : t + r = m + 3)
    (hlex : ∀ j : ℕ, j < m + 3 → (VNL P 0) 0 < (VNL P j) 0 ∨ ((VNL P 0) 0 = (VNL P j) 0 ∧ (VNL P 0) 1 ≤ (VNL P j) 1))
    (h1 : InvP (P1 H)) (h2 : InvP (P2 H r hr)) : InvP P := by
  obtain ⟨heq, _⟩ := diag_region_eq H r hr hlex
  have ht1 := H.ht1
  have ht2 := H.ht2
  have hne : VNL P 0 ≠ VNL P t := fun h => by
    have := VNL_inj P H.hm 0 t (by omega) (by omega) h
    omega
  refine ⟨?_, ?_⟩
  · rw [heq]
    refine goodP_union h1.1 h2.1 ((segment_infinite hne).mono (fun z hz => ?_))
    exact ⟨h1.2 (dsplit_d1 H r hr z hz).1, h2.2 (dsplit_d1 H r hr z hz).2⟩
  · intro z hz
    rw [heq]
    rcases dsplit_e3 H r hr z hz with h | h
    · exact Or.inl (h1.2 h)
    · exact Or.inr (h2.2 h)

end Erdos634.Laczkovich.L1990NC3

#print axioms Erdos634.Laczkovich.L1990NC3.invP_ear
#print axioms Erdos634.Laczkovich.L1990NC3.invP_diag
