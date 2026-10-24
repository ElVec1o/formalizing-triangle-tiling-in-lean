import Erdos634.Draft.BeesonL81D

/-!
# Beeson 1206.1974 v7, Lemma 7.5 (i) / BM-L75, STEP 3: the relation `j c = u a + v b` against `NoRelation` on a run (`run_relation_contra`)

NOTE, UNAUDITED.  Credit: Michael Beeson (1206.1974 v7, Lemma 7.2 (i): "R is not a vertex of a tile on the other side of QR, since that would give rise to a relation jc = ua + vb"),
Beeson-Rosu, Zhang, Laczkovich, Paliy.  Formalization debt, not progress on the /goal outcomes.

`run_relation_contra` is `BeesonL77.wall_relation_contra` with its two open inputs replaced by proved statements:
* the `hNS` hypotheses are replaced by `¬ Straddles` for the near chain and the far chain at `X`, `R` (`side_part_one_sided`, so the partitions exist);
* `Hfar` (every far partition contains a non-`c` edge) is replaced by the existence of ONE far-chain edge `e0` that starts at `X` along the ray `X -> R` and is not a `c` edge
  (`first_piece` gives a far-partition piece at `X`, `chain_edges_eq_of_ray` identifies it with `e0`; no fan, no `edge_len_unique`).
The remaining inputs for `LinkOfMismatch` are: `Hnear` from `max_run`; `e0` from the mismatch tile; `¬ Straddles` (the straddle case is the strengthened (iv) of `LinkC'`).
-/

open Erdos634.Geometry Erdos634.BeesonFan5 Erdos634.Draft.BeesonL77 Erdos634.EdgeWordConversion Erdos634.Draft.BeesonFan9

namespace Erdos634.Draft.BeesonL81

variable {N : ℕ}

theorem run_relation_contra (D : CongruentDissection N) (hno : NoRelation D) (f : Plane →ₗ[ℝ] ℝ) (c0 : ℝ) (hf : f ≠ 0)
    {X R : Plane} (hXR : X ≠ R) (hS : segment ℝ X R ⊆ {y | f y = c0})
    (hint : openSegment ℝ X R ⊆ interior D.target.carrier)
    (hwall : ∀ y ∈ openSegment ℝ X R, ∀ i, y ∉ interior (D.tile i).carrier)
    (hns1 : ¬ Straddles D.toDissection f c0 X R) (hns2 : ¬ Straddles D.toDissection (-f) (-c0) X R)
    (Hnear : ∀ e ∈ D.toDissection.lineChain f c0, (D.tile e.1).edge e.2 ⊆ segment ℝ X R → elen D e = sideLen D 2)
    {e0 : Fin N × Fin 3} (he0 : e0 ∈ D.toDissection.lineChain (-f) (-c0)) {s : ℝ} (hs : 0 < s)
    (ha0 : ((D.tile e0.1).pts e0.2 = X ∧ (D.tile e0.1).pts (e0.2 + 1) = X + s • (R - X)) ∨
          ((D.tile e0.1).pts (e0.2 + 1) = X ∧ (D.tile e0.1).pts e0.2 = X + s • (R - X)))
    (hnc : elen D e0 ≠ sideLen D 2) : False := by
  classical
  have hf' : -f ≠ 0 := neg_ne_zero.mpr hf
  have hS' : segment ℝ X R ⊆ {y | (-f) y = -c0} := by
    intro z hz; have := hS hz; simp only [Set.mem_setOf_eq] at this ⊢; simp [this]
  rcases side_part_one_sided D.toDissection f c0 hf hXR hS hint hwall with h1 | ⟨p1, hp1, hin1, -, hsum1, -⟩
  · exact hns1 h1
  rcases side_part_one_sided D.toDissection (-f) (-c0) hf' hXR hS' hint hwall with h2 | ⟨p2, hp2, hin2, hdis2, hsum2, -⟩
  · exact hns2 h2
  have hc1 : ∀ e ∈ p1, elen D e = sideLen D 2 := fun e he => Hnear e (hp1 he) (hin1 e he)
  have hne : ∀ e ∈ p2, (D.tile e.1).pts e.2 ≠ (D.tile e.1).pts (e.2 + 1) := fun e _ h =>
    (by decide : ∀ m : Fin 3, m ≠ m + 1) e.2 ((D.tile e.1).indep.injective h)
  obtain ⟨e1, he1, hend⟩ := first_piece hXR p2 (fun e => (D.tile e.1).pts e.2) (fun e => (D.tile e.1).pts (e.2 + 1))
    (fun e he => hin2 e he (left_mem_segment _ _ _)) (fun e he => hin2 e he (right_mem_segment _ _ _)) hne hdis2 hsum2
  have hv : R - X ≠ 0 := sub_ne_zero.mpr hXR.symm
  -- the other endpoint of `e1` lies on the ray from `X` towards `R`
  have hray : ∃ s1 : ℝ, 0 < s1 ∧
      (((D.tile e1.1).pts e1.2 = X ∧ (D.tile e1.1).pts (e1.2 + 1) = X + s1 • (R - X)) ∨
        ((D.tile e1.1).pts (e1.2 + 1) = X ∧ (D.tile e1.1).pts e1.2 = X + s1 • (R - X))) := by
    have hPm := hin2 e1 he1 (left_mem_segment _ _ _)
    have hQm := hin2 e1 he1 (right_mem_segment _ _ _)
    have hn := hne e1 he1
    rcases hend with h | h
    · refine ⟨par X R ((D.tile e1.1).pts (e1.2 + 1)), ?_, Or.inl ⟨h, ?_⟩⟩
      · have h0 := (par_mem hXR hQm).1
        rcases h0.lt_or_eq with h0 | h0
        · exact h0
        · exfalso; apply hn; rw [h, eq_lineMap_par hXR hQm, ← h0]; simp
      · exact eq_lineMap_par hXR hQm
    · refine ⟨par X R ((D.tile e1.1).pts e1.2), ?_, Or.inr ⟨h, ?_⟩⟩
      · have h0 := (par_mem hXR hPm).1
        rcases h0.lt_or_eq with h0 | h0
        · exact h0
        · exfalso; apply hn; rw [h, eq_lineMap_par hXR hPm, ← h0]; simp
      · exact eq_lineMap_par hXR hPm
  obtain ⟨s1, hs1, ha1⟩ := hray
  have heq : e1 = e0 :=
    chain_edges_eq_of_ray D.toDissection (-f) (-c0) hf' hv (hp2 he1) he0 hs1 hs ha1 ha0
  subst heq
  obtain ⟨j, u, v, hj, hrel⟩ := relation_of_two_partitions D (S1 := p1) (S2 := p2) (L := dist X R) hsum1 hsum2 hc1 ⟨e1, he1, hnc⟩
  exact hno ⟨j, u, v, hj, hrel⟩

end Erdos634.Draft.BeesonL81

#print axioms Erdos634.Draft.BeesonL81.run_relation_contra
