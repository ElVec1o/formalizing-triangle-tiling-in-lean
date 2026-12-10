import Erdos634.Draft.BeesonFan8Count
import Erdos634.Draft.BeesonFan7Types

/-!
# SpokeLabels 8, part 6: the neighbour identity of Beeson-Rosu Lemma 31, step 2

NOTE, UNAUDITED.  Credit: Michael Beeson (arXiv 1206.2229 v4, Lemma 8), Beeson-Rosu Lemma 31, Zhang, Laczkovich, Paliy.
Formalization debt, not progress on the /goal outcomes.

* `tile_last_ray_unique`: at most one tile ends on a given virtual ray.
* `neighbor_identity` is NOT in this file: it is `BeesonFan8Identity.neighbor_identity` (BeesonFan8Identity.lean:20), which imports this file.  This file contains `tile_last_ray_unique` only.
  (Earlier wording of this header, kept for orientation; the exact statement is in BeesonFan8Identity.lean: `Q` a non-corner point of side `m`, Tile 1 (`t1`, `beta` at `Q`, edge `QP` on the side) and Tile 3 (`t3`, `gamma` at `Q`, an edge on the side
  ending at `Q`), `alpha/beta` irrational, `gamma > pi/2`, `a < b`, `a < c`, `|QP| = c`.  Then the third tile `z` at `Q` has `alpha` at `Q`, a vertex `W` of
  `z` lies on the ray `QR`, and `R` is in the open edge `QW`.)
-/

open Erdos634.Geometry Erdos634.BeesonMap22a Erdos634.Draft.LaczFormal.Graph

namespace Erdos634.Draft.BeesonFan

variable {N : ℕ}

theorem tile_last_ray_unique {D : Dissection N} {V : Plane} {κ : Type} [Fintype κ] (F : ExtFan D V κ)
    (x y : AtV D V) (j : κ) (hx : Par (F.pe j) (F.q x)) (hy : Par (F.pe j) (F.q y)) : x = y := by
  have hc : 0 < Fintype.card (AtV D V ⊕ κ) := Fintype.card_pos_iff.mpr ⟨Sum.inl x⟩
  have key : ∀ t : AtV D V, Par (F.pe j) (F.q t) → ∃ n, F.e n = Sum.inl t ∧ F.e (n + 1) = Sum.inr j := by
    intro t ht
    obtain ⟨n, -, hn⟩ := F.hsurj (Sum.inl t)
    refine ⟨n, hn, ?_⟩
    have h := F.hP n
    rw [hn] at h
    simp only [Sum.elim_inl] at h
    exact ext_first_ray_unique F _ _ (by simp only [Sum.elim_inr]; exact h.trans ht.symm)
  obtain ⟨n, hn1, hn2⟩ := key x hx
  obtain ⟨m, hm1, hm2⟩ := key y hy
  have hmod : ∀ i, F.e i = F.e (i % Fintype.card (AtV D V ⊕ κ)) := fun i => e_mod F.e F.hper hc i
  have h1 : F.e ((n + 1) % Fintype.card (AtV D V ⊕ κ)) = F.e ((m + 1) % Fintype.card (AtV D V ⊕ κ)) := by
    rw [← hmod, ← hmod, hn2, hm2]
  have h2 := F.hinj (Set.mem_Iio.mpr (Nat.mod_lt _ hc)) (Set.mem_Iio.mpr (Nat.mod_lt _ hc)) h1
  have h3 : F.e n = F.e m := by
    rw [hmod n, hmod m]
    congr 1
    have : (n + 1) ≡ (m + 1) [MOD Fintype.card (AtV D V ⊕ κ)] := h2
    exact Nat.ModEq.add_right_cancel' 1 this
  rw [hn1, hm1] at h3
  exact Sum.inl_injective h3

end Erdos634.Draft.BeesonFan

#print axioms Erdos634.Draft.BeesonFan.tile_last_ray_unique
