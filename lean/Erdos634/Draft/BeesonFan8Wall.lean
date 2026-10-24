import Erdos634.Draft.BeesonFan7Hnob

/-!
# SpokeLabels 8, part 1: at most one sector of the uniform fan starts on a given ray

NOTE, UNAUDITED.  Credit: Beeson-Rosu (Lemma 31), Beeson, Laczkovich, Zhang, Paliy.  Formalization debt, not progress on the /goal outcomes.

`ext_first_ray_unique`: in `ExtFan D V κ`, two sectors (tiles or virtual) whose FIRST rays are parallel are the same sector.  Consequence (wall-ray adjacency):
the tile whose first ray lies along a virtual sector's second ray is unique; so two distinct tiles cannot both start on the same wall ray.
This is the uniqueness half of "which tile has its ray along the side at Q" (start of step 1 of FAN8; the order argument wall | T1 | T4 | T3 | wall is NOT done).
-/

open Erdos634.Geometry Erdos634.Draft.LaczFormal.Graph

namespace Erdos634.Draft.BeesonFan

variable {N : ℕ}

theorem ext_first_ray_unique {D : Dissection N} {V : Plane} {κ : Type} [Fintype κ] (F : ExtFan D V κ)
    (a b : AtV D V ⊕ κ) (hab : Par (Sum.elim F.p F.pe a) (Sum.elim F.p F.pe b)) : a = b := by
  classical
  have hok : AllOK (Sum.elim F.p F.pe) (Sum.elim F.q F.qe) := by
    intro o; rcases o with s | j
    · exact F.hok s
    · exact F.hokE j
  have hdis : Disjoint' (Sum.elim F.p F.pe) (Sum.elim F.q F.qe) := fun o1 o2 h z => F.disj_all h z
  have hk : 0 < Fintype.card (AtV D V ⊕ κ) := by
    obtain ⟨j, hj, -⟩ := F.hsurj (F.e 0)
    exact lt_of_le_of_lt (Nat.zero_le _) hj
  exact p_par_inj (e := F.e) hok hdis F.hP F.hper F.hinj F.hsurj hk hab

theorem tile_first_ray_unique {D : Dissection N} {V : Plane} {κ : Type} [Fintype κ] (F : ExtFan D V κ)
    (x y : AtV D V) (h : Par (F.p x) (F.p y)) : x = y := by
  have := ext_first_ray_unique F (Sum.inl x) (Sum.inl y) h
  exact Sum.inl_injective this

theorem tile_first_ray_not_virtual {D : Dissection N} {V : Plane} {κ : Type} [Fintype κ] (F : ExtFan D V κ)
    (x : AtV D V) (j : κ) (h : Par (F.p x) (F.pe j)) : False := by
  have := ext_first_ray_unique F (Sum.inl x) (Sum.inr j) h
  exact Sum.inl_ne_inr this

end Erdos634.Draft.BeesonFan

#print axioms Erdos634.Draft.BeesonFan.ext_first_ray_unique
