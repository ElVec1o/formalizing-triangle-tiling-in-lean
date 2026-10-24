-- Draft/LaczFormalDCG19Ear14.lean -- STEP B4b/B5a'': the EAR STEP at the level of vertex loops.  For a loop `f : Fin (m+3) → Plane` with ear (u,v,w) = (f last, f 0, f 1) positively oriented, if v is weakly left of the cut
--   loop Q = (f 1, ..., f last) (chord u-w added), v ∉ ∂Q and the open ear triangle meets no boundary point of Q, then (off the three edge lines)
--   parity(f) = 1  <->  parity(Q) = 1 or x in the open triangle, and the open triangle misses {parity(Q) = 1}.   (This is region(P) = region(P') ∪ T, disjointly.)
--   What remains for `thm4_simple_polygon`: producing the geometric hypotheses (leftmost vertex, empty ear, simplicity of the cut loop) or else a diagonal (B4), and the induction (B5b).
-- NOTE, UNAUDITED.  Credit: Laczkovich (DCG 19 (1998), Thm 4), Beeson-Zhang.
import Erdos634.Draft.LaczFormalDCG19Ear13

open scoped Classical
open Erdos634.Geometry
open Erdos634.Draft.LaczFormal4

namespace Erdos634.Draft.LaczFormal4E

theorem ear_step (m : ℕ) (f : Fin (m + 3) → Plane)
    (hA : 0 < oriP (f (Fin.last _)) (f 0) (f 1))
    (hv : f 0 ∉ bndF (fun j : Fin (m + 2) => f j.succ))
    (hl : ∀ q ∈ bndF (fun j : Fin (m + 2) => f j.succ), f 0 0 ≤ q 0)
    (hdis : ∀ q ∈ bndF (fun j : Fin (m + 2) => f j.succ), q ∉ openTri (f (Fin.last _)) (f 0) (f 1)) :
    (∀ x ∈ openTri (f (Fin.last _)) (f 0) (f 1), parF (fun j : Fin (m + 2) => f j.succ) x = 0) ∧
    ∀ x : Plane, oriP (f (Fin.last _)) (f 0) x ≠ 0 → oriP (f 0) (f 1) x ≠ 0 → oriP (f 1) (f (Fin.last _)) x ≠ 0 →
      (parF f x = 1 ↔ (parF (fun j : Fin (m + 2) => f j.succ) x = 1 ∨ x ∈ openTri (f (Fin.last _)) (f 0) (f 1))) := by
  have hempty := parF_zero_openTri (fun j : Fin (m + 2) => f j.succ) (f (Fin.last _)) (f 0) (f 1) hA hv hl hdis
  refine ⟨hempty, fun x h1 h2 h3 => ?_⟩
  rw [parF_ear m f x]
  by_cases hx : x ∈ openTri (f (Fin.last _)) (f 0) (f 1)
  · rw [tri_par_in _ _ _ x hA hx.1 hx.2.1 hx.2.2, hempty x hx]; simp [hx]
  · have hneg : oriP (f (Fin.last _)) (f 0) x < 0 ∨ oriP (f 0) (f 1) x < 0 ∨ oriP (f 1) (f (Fin.last _)) x < 0 := by
      by_contra hc; push Not at hc
      exact hx ⟨lt_of_le_of_ne hc.1 (Ne.symm h1), lt_of_le_of_ne hc.2.1 (Ne.symm h2), lt_of_le_of_ne hc.2.2 (Ne.symm h3)⟩
    rw [tri_par_out _ _ _ x hA hneg]; simp [hx]

end Erdos634.Draft.LaczFormal4E

#print axioms Erdos634.Draft.LaczFormal4E.ear_step
