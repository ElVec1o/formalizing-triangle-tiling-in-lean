import Erdos634.Draft.L95CRatBase2

/-!
# L95C RatBase3: `L22_K P` is a `RatSimDiss` for rational data (Lemma 2.2 bridge, 2026-10-26)

NOTE / UNAUDITED.  Credit: Laczkovich (Discrete Math. 140 (1995) 79-94, Lemma 2.2), Beeson, Beeson-Zhang, Zhang, Roșu, Paliy, Herdt, Mihaletzky.
-/

namespace Erdos634.L95C.Strips

open Erdos634.Geometry Erdos634.LaczL22 Erdos634.LaczL21 Erdos634.CertCoord Erdos634.L95C.L22 Erdos634.L95C.Gen Erdos634.L95C Erdos634.LaczL35

theorem RatPar.base {R : RTri} {P : Par} (h : RatPar R P) : RatSimDiss R.Δ (L22_K P) := by
  obtain ⟨hcov, hd⟩ := L22_tiling P
  have d : ∀ i j : Fin 4, i ≠ j → Disjoint (interior (L22_tl P i).carrier) (interior (L22_tl P j).carrier) :=
    fun i j hij => hd hij
  have c2 : (L22_tl P 2).carrier ∪ (L22_tl P 3).carrier = convexHull ℝ {pt (L22_A P), pt (L22_F P), pt (L22_E P), pt (L22_D P)} :=
    (hull_quad_eq (L22_pos P 2) (L22_pos P 3) (D3_Fn_pos P).le (D3_FED_pos P).le).symm
  have e0 : (L22_tl P 0).carrier = (triN (L22_E P) (L22_B P) (L22_C P) (by
      have := L22_sf1 P; simp only [D3, det3] at this ⊢; intro hh; linarith)).carrier := by
    rw [carrier_triN]; show (tri _ _ _ _).carrier = _
    rw [carrier_tri]; congr 1; ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  have e1 : (L22_tl P 1).carrier = (triN (L22_B P) (L22_F P) (L22_E P) (by
      have := L22_sf2 P; simp only [D3, det3] at this ⊢; intro hh; linarith)).carrier := by
    rw [carrier_triN]; show (tri _ _ _ _).carrier = _
    rw [carrier_tri]; congr 1; ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  have t0 : RatSimDiss R.Δ (L22_tl P 0).carrier := by rw [e0]; exact ratSimDiss_single' _ h.tile0
  have t1 : RatSimDiss R.Δ (L22_tl P 1).carrier := by rw [e1]; exact ratSimDiss_single' _ h.tile1
  have t23 : RatSimDiss R.Δ ((L22_tl P 2).carrier ∪ (L22_tl P 3).carrier) := by rw [c2]; exact h.para
  have cl0 : IsClosed (L22_tl P 0).carrier := (L22_tl P 0).isCompact.isClosed
  have cl2 : IsClosed (L22_tl P 2).carrier := (L22_tl P 2).isCompact.isClosed
  have d01 := d 0 1 (by decide)
  have d023 : Disjoint (interior (L22_tl P 0).carrier) (interior ((L22_tl P 2).carrier ∪ (L22_tl P 3).carrier)) :=
    (disjoint_interior_union' cl2 (d 2 0 (by decide)) (d 3 0 (by decide))).symm
  have d123 : Disjoint (interior (L22_tl P 1).carrier) (interior ((L22_tl P 2).carrier ∪ (L22_tl P 3).carrier)) :=
    (disjoint_interior_union' cl2 (d 2 1 (by decide)) (d 3 1 (by decide))).symm
  have s01 := RatSimDiss.union t0 t1 d01
  have s := RatSimDiss.union s01 t23 (disjoint_interior_union' cl0 d023 d123)
  rw [← hcov]
  have : (⋃ i, (L22_tl P i).carrier) = ((L22_tl P 0).carrier ∪ (L22_tl P 1).carrier) ∪ ((L22_tl P 2).carrier ∪ (L22_tl P 3).carrier) := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_union, Fin.exists_fin_succ]
    try simp [Fin.exists_fin_succ]
    try tauto
  rw [this]; exact s

end Erdos634.L95C.Strips
