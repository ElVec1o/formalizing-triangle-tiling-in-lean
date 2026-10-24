import Erdos634.Draft.BeesonL72H
import Erdos634.Draft.BeesonL71H

/-!
# Beeson 1206.1974 v7, Lemma 7.2 (i): two tiles with an edge from `V` along the same ray and on the same side have equal edges (`edge_len_unique`)

NOTE, UNAUDITED.  Credit: Michael Beeson (1206.1974 v7, Lemma 7.2 (i)), Laczkovich (DCG 48 (2012)), Beeson-Rosu, Zhang, Paliy.
Formalization debt, not progress on the /goal outcomes.

For two tiles `x1`, `x2` of a fan `F` at `V`, each with an edge `V W_k` (`W_k = pts j_k'`) positively parallel to `d`, and third vertices `Z_k` on the same side of the line
(`crs d (Z_k - V)` of the same sign), the edge lengths `|V W_1|` and `|V W_2|` are equal: otherwise the two tiles are distinct sectors starting (or ending) on the same ray
(`fan_same_start`/`fan_same_end`).  This is what identifies the far partition's first edge at `Q` with the non-`c` edge `e_o` of the tile `T_o` in Lemma 7.2 (i).
-/

open Erdos634.Geometry Erdos634.Draft.LaczFormal.Graph Erdos634.Draft.BeesonFan Erdos634.Draft.BeesonL72 Erdos634.Draft.BeesonL71

namespace Erdos634.Draft.BeesonL77

variable {N : ℕ}

theorem edge_len_unique (D : Dissection N) {V : Plane} {κ : Type} [Fintype κ] (F : ExtFan D V κ) (x1 x2 : AtV D V)
    (hv1 : ∃ k, (D.tile x1.1).pts k = V) (hv2 : ∃ k, (D.tile x2.1).pts k = V)
    {d : V2} (j1 j1' m1 j2 j2' m2 : Fin 3)
    (hj1 : (D.tile x1.1).pts j1 = V) (hjj1 : j1' ≠ j1) (hmj1 : m1 ≠ j1) (hmj1' : m1 ≠ j1')
    (hd1 : Par (toV2 ((D.tile x1.1).pts j1' - V)) d)
    (hj2 : (D.tile x2.1).pts j2 = V) (hjj2 : j2' ≠ j2) (hmj2 : m2 ≠ j2) (hmj2' : m2 ≠ j2')
    (hd2 : Par (toV2 ((D.tile x2.1).pts j2' - V)) d)
    (hside : (crs d (toV2 ((D.tile x1.1).pts m1 - V)) < 0 ∧ crs d (toV2 ((D.tile x2.1).pts m2 - V)) < 0) ∨
      (0 < crs d (toV2 ((D.tile x1.1).pts m1 - V)) ∧ 0 < crs d (toV2 ((D.tile x2.1).pts m2 - V)))) :
    dist ((D.tile x1.1).pts j1') V = dist ((D.tile x2.1).pts j2') V := by
  have k1 := edge_orient D F x1 hv1 j1 j1' m1 hj1 hjj1 hmj1 hmj1' hd1
  have k2 := edge_orient D F x2 hv2 j2 j2' m2 hj2 hjj2 hmj2 hmj2' hd2
  have hsq : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a ^ 2 = b ^ 2 → a = b := fun a b ha hb h => by
    nlinarith [sq_nonneg (a - b), sq_nonneg (a + b)]
  rcases hside with ⟨s1, s2⟩ | ⟨s1, s2⟩
  · obtain ⟨q1, n1⟩ := k1.1 s1
    obtain ⟨q2, n2⟩ := k2.1 s2
    by_cases hx : x1 = x2
    · subst hx
      exact hsq _ _ dist_nonneg dist_nonneg (by rw [← n1, ← n2])
    · exact absurd (fan_same_end D F hx (q1.trans q2.symm)) id
  · obtain ⟨q1, n1⟩ := k1.2 s1
    obtain ⟨q2, n2⟩ := k2.2 s2
    by_cases hx : x1 = x2
    · subst hx
      exact hsq _ _ dist_nonneg dist_nonneg (by rw [← n1, ← n2])
    · exact absurd (fan_same_start D F hx (q1.trans q2.symm)) id

end Erdos634.Draft.BeesonL77

#print axioms Erdos634.Draft.BeesonL77.edge_len_unique
