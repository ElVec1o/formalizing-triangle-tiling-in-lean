-- Draft/LaczFormalDCG19Ear71.lean -- STEP E1: `loopRegion` is invariant under rotation (`loopRegion_rot`) and reversal (`loopRegion_rev`) of a SimpleLoop
--   (edge sets agree; windP is invariant under rotation and changes sign under reversal off the polygon).
-- NOTE, UNAUDITED.  Credit: Laczkovich (DCG 19 (1998), Thm 4; DCG 48 (2012), Sect. 6), Beeson-Zhang.
import Erdos634.Draft.LaczFormalDCG19Ear70

open scoped Classical
open Erdos634.Geometry Erdos634.RegionDissection
open Erdos634.Draft.LaczFormal4
open Fin.NatCast
open Erdos634.Draft.LaczFormal.WN (windP wind turnSum angStep edgeSetP edgeSet)
local notation "tC" => Erdos634.Draft.LaczFormal.WN.toC

namespace Erdos634.Draft.LaczFormal4E

theorem edgeSetP_rot {n : ℕ} [NeZero n] (P : SimpleLoop n) (s : Fin n) : edgeSetP (rotLoop P s).v = edgeSetP P.v := by
  ext z
  simp only [edgeSetP, Set.mem_iUnion]
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨i + s, by simpa [rotLoop, add_right_comm] using hi⟩
  · rintro ⟨i, hi⟩
    refine ⟨i - s, ?_⟩
    simpa [rotLoop, add_right_comm] using hi

theorem edgeSetP_rev {n : ℕ} [NeZero n] (P : SimpleLoop n) : edgeSetP (revLoop P).v = edgeSetP P.v := by
  ext z
  simp only [edgeSetP, Set.mem_iUnion]
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨-i - 1, ?_⟩
    have ea : -i - 1 + 1 = -i := by abel
    have ei : -(i + 1) = -i - 1 := by abel
    change z ∈ segment ℝ (P.v (-i)) (P.v (-(i + 1))) at hi
    rw [ei, segment_symm] at hi
    rw [ea]; exact hi
  · rintro ⟨i, hi⟩
    refine ⟨-i - 1, ?_⟩
    have ei : -(-i - 1 + 1) = i := by abel
    have ei2 : -(-i - 1) = i + 1 := by abel
    show z ∈ segment ℝ (P.v (-(-i - 1))) (P.v (-(-i - 1 + 1)))
    rw [ei, ei2, segment_symm]; exact hi

theorem windP_rot {n : ℕ} [NeZero n] (P : SimpleLoop n) (s : Fin n) (z : Plane) : windP (rotLoop P s).v z = windP P.v z := by
  unfold windP wind turnSum angStep
  congr 1
  rw [← Equiv.sum_comp (Equiv.addRight s) (fun i => Complex.arg ((tC (P.v (i + 1)) - tC z) / (tC (P.v i) - tC z)))]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  show Complex.arg ((tC (P.v (i + 1 + s)) - tC z) / (tC (P.v (i + s)) - tC z)) = Complex.arg ((tC (P.v (i + s + 1)) - tC z) / (tC (P.v (i + s)) - tC z))
  rw [add_right_comm]

theorem windP_rev {n : ℕ} [NeZero n] (P : SimpleLoop n) (z : Plane) (hz : z ∉ edgeSetP P.v) : windP (revLoop P).v z = - windP P.v z := by
  unfold windP wind turnSum angStep
  have hzC : tC z ∉ edgeSet (fun i => tC (P.v i)) := fun h => hz ((Erdos634.Draft.LaczFormal.WN.mem_edgeSetP_iff P.v z).mpr h)
  rw [← neg_div]
  congr 1
  let e : Fin n ≃ Fin n := (Equiv.neg _).trans (Equiv.subRight (1 : Fin n))
  rw [← Finset.sum_neg_distrib, ← Equiv.sum_comp e (fun k => - Complex.arg ((tC (P.v (k + 1)) - tC z) / (tC (P.v k) - tC z)))]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have ea : -i - 1 + 1 = -i := by abel
  have ei : -(i + 1) = -i - 1 := by abel
  show Complex.arg ((tC (P.v (-(i + 1))) - tC z) / (tC (P.v (-i)) - tC z)) = - Complex.arg ((tC (P.v (-i - 1 + 1)) - tC z) / (tC (P.v (-i - 1)) - tC z))
  rw [ea, ei]
  have hseg : tC z ∉ segment ℝ (tC (P.v (-i - 1))) (tC (P.v (-i - 1 + 1))) := by
    intro h
    apply hzC
    exact Set.mem_iUnion.mpr ⟨-i - 1, h⟩
  rw [ea] at hseg
  have := arg_cancel (tC (P.v (-i - 1))) (tC (P.v (-i))) (tC z) hseg
  linarith

theorem loopRegion_rot {n : ℕ} [NeZero n] (P : SimpleLoop n) (s : Fin n) : loopRegion (rotLoop P s) = loopRegion P := by
  unfold loopRegion; rw [edgeSetP_rot]; simp only [windP_rot]

theorem loopRegion_rev {n : ℕ} [NeZero n] (P : SimpleLoop n) : loopRegion (revLoop P) = loopRegion P := by
  unfold loopRegion
  congr 1
  ext z
  simp only [Set.mem_setOf_eq, edgeSetP_rev]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, fun h => h2 (by rw [windP_rev P z h1, h]; norm_num)⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, fun h => h2 (by have := windP_rev P z h1; rw [h] at this; linarith)⟩

end Erdos634.Draft.LaczFormal4E

#print axioms Erdos634.Draft.LaczFormal4E.loopRegion_rev
