-- Draft/LaczDCG19T4N3.lean -- DCG 19 Thm 4, true-vertex form (step 3): a chord splits at an interior point: q in [a,c] => [a,c] = [a,q] ∪ [q,c];
--   Fin index facts for deleting the last vertex of a loop on `j + 4` vertices.
-- NOTE, UNAUDITED.  Credit: Laczkovich (DCG 19 (1998), Thm 4), Beeson-Zhang.
import Erdos634.Draft.LaczDCG19T4N2

open scoped Classical
open Erdos634.Geometry
open Erdos634.Draft.LaczFormal4
open Fin.NatCast

namespace Erdos634.Draft.LaczFormal4E

theorem seg_split {V : Type*} [AddCommGroup V] [Module ℝ V] (a q c : V) (hq : q ∈ segment ℝ a c) :
    segment ℝ a c ⊆ segment ℝ a q ∪ segment ℝ q c := by
  obtain ⟨x, y, hx, hy, hxy, rfl⟩ := hq
  rintro z ⟨u, v, hu, hv, huv, rfl⟩
  have hx' : x = 1 - y := by linarith
  have hu' : u = 1 - v := by linarith
  subst hx' hu'
  rcases le_or_gt v y with h | h
  · left
    rcases eq_or_lt_of_le hy with hy0 | hy0
    · have hv0 : v = 0 := by linarith
      subst hv0; rw [← hy0]
      exact ⟨1, 0, by norm_num, by norm_num, by norm_num, by simp⟩
    · refine ⟨1 - v / y, v / y, ?_, by positivity, by ring, ?_⟩
      · rw [sub_nonneg, div_le_one hy0]; exact h
      · match_scalars <;> field_simp <;> ring
  · right
    have h1 : 0 < 1 - y := by linarith
    refine ⟨(1 - v) / (1 - y), (v - y) / (1 - y), by apply div_nonneg <;> linarith, by apply div_nonneg <;> linarith, ?_, ?_⟩
    · field_simp; ring
    · match_scalars <;> field_simp <;> ring

end Erdos634.Draft.LaczFormal4E
