import Erdos634.Draft.BeesonFan8Neighbor

/-!
# SpokeLabels 8, part 7: the neighbour identity (Beeson-Rosu Lemma 31, step 2: Tile 4 is the middle tile; `R` is in its open edge)

NOTE, UNAUDITED.  Credit: Michael Beeson (arXiv 1206.2229 v4, Lemma 8), Beeson-Rosu Lemma 31, Zhang, Laczkovich, Paliy.
Formalization debt, not progress on the /goal outcomes.

`neighbor_identity`: `Q = pts a` of Tile 1 (`t1`) a non-corner point of side `m`; `P = pts (a+1)` on the side with `|QP| = c`; `R = pts (a+2)`; Tile 1 has `beta` at `Q`; Tile 3
(`t3 != t1`) has `gamma > pi/2` at `Q` and a vertex `P3 != Q` on the side; `alpha/beta` irrational; `a < b`, `a < c`.  Then the third tile `z` at `Q` has `alpha` at `Q`,
`z != t1, t3`, and there is a vertex `W` of `z` with `R` in the open edge `QW`.
-/

open Erdos634.Geometry Erdos634.BeesonMap22a Erdos634.Draft.LaczFormal.Graph

namespace Erdos634.Draft.BeesonFan

variable {N : ℕ}

theorem neighbor_identity (D : CongruentDissection N) (m : Fin 3) (t1 t3 : Fin N) (h13 : t1 ≠ t3) (a pa ra : Fin 3)
    (hpr : (pa = a + 1 ∧ ra = a + 2) ∨ (pa = a + 2 ∧ ra = a + 1))
    (h0 : D.target.basis.coord m ((D.tile t1).pts a) = 0)
    (hpos : ∀ j, j ≠ m → 0 < D.target.basis.coord j ((D.tile t1).pts a))
    (hQfr : (D.tile t1).pts a ∈ frontier D.target.carrier) (hv : (D.tile t1).pts a ∉ Set.range D.target.pts)
    (hP : D.target.basis.coord m ((D.tile t1).pts pa) = 0)
    (b3 : Fin 3) (hP3 : D.target.basis.coord m ((D.tile t3).pts b3) = 0) (hP3Q : (D.tile t3).pts b3 ≠ (D.tile t1).pts a)
    (h1 : (D.tile t1).localAngle ((D.tile t1).pts a) = mA D 1)
    (h3 : (D.tile t3).localAngle ((D.tile t1).pts a) = mA D 2)
    (hγ : Real.pi / 2 < mA D 2) (hirr : ¬ ∃ q : ℚ, mA D 0 = (q : ℝ) * mA D 1)
    (hab : dist (D.model.pts 1) (D.model.pts 2) < dist (D.model.pts 0) (D.model.pts 2))
    (hac : dist (D.model.pts 1) (D.model.pts 2) < dist (D.model.pts 0) (D.model.pts 1))
    (hcP : dist ((D.tile t1).pts a) ((D.tile t1).pts pa) = dist (D.model.pts 0) (D.model.pts 1)) :
    ∃ z : Fin N, z ≠ t1 ∧ z ≠ t3 ∧ (D.tile z).localAngle ((D.tile t1).pts a) = mA D 0 ∧
      ∃ k' m' : Fin 3, (D.tile z).pts k' = (D.tile t1).pts a ∧ m' ≠ k' ∧
        (D.tile t1).pts ra ∈ openSegment ℝ ((D.tile z).pts k') ((D.tile z).pts m') := by
  classical
  have hα : 0 < mA D 0 := Erdos634.MarchFlank.cornerAngle_pos D.model 0
  have hβ : 0 < mA D 1 := Erdos634.MarchFlank.cornerAngle_pos D.model 1
  have hsum := mA_sum D
  have hpi := Real.pi_pos
  have hγlt : mA D 2 < Real.pi := Erdos634.RouteOneVertexKill.cornerAngle_lt_pi D.model 2
  have h01 : mA D 0 ≠ mA D 1 := fun h => hirr ⟨1, by simp [h]⟩
  have h02 : mA D 0 ≠ mA D 2 := fun h => by linarith
  have h12 : mA D 1 ≠ mA D 2 := fun h => by linarith
  obtain ⟨z0, hz0a, hz0b, hz0ang, hall⟩ := side_vertex_three_tiles D hQfr hv t1 t3 h13 h1 h3 hγ hirr
  have hmem1 : (D.tile t1).pts a ∈ (D.tile t1).carrier := pts_mem_carrier _ a
  have hmem3 : (D.tile t1).pts a ∈ (D.tile t3).carrier := (hall t3).mpr (Or.inr (Or.inl rfl))
  have hmemz : (D.tile t1).pts a ∈ (D.tile z0).carrier := (hall z0).mpr (Or.inr (Or.inr rfl))
  have hcard : Fintype.card (AtV D.toDissection ((D.tile t1).pts a)) = 3 := by
    unfold AtV
    rw [Fintype.card_subtype]
    have : Finset.univ.filter (fun i => (D.tile t1).pts a ∈ (D.tile i).carrier) = ({t1, t3, z0} : Finset (Fin N)) := by
      ext i; simp [hall i]
    rw [this]
    simp [Finset.card_insert_of_notMem, h13, hz0a.symm, hz0b.symm]
  obtain ⟨F⟩ := extFan_side D.toDissection ((D.tile t1).pts a) m h0 hpos ⟨t1, a, rfl⟩
  set x : AtV D.toDissection ((D.tile t1).pts a) := ⟨t1, hmem1⟩ with hx
  set y : AtV D.toDissection ((D.tile t1).pts a) := ⟨t3, hmem3⟩ with hy
  have hxy : x ≠ y := fun h => h13 (congrArg Subtype.val h)
  have hcarr : ∀ (i : Fin N) (k : Fin 3), (D.tile i).pts k ∈ D.target.carrier := by
    intro i k; rw [← D.covers]; exact Set.mem_iUnion.mpr ⟨i, pts_mem_carrier _ k⟩
  -- Tile 1
  have hspx0 := sectorSpec_vertex_at (F.hspec x)
  have hspx : (F.p x = toV2 ((D.tile t1).pts pa - (D.tile t1).pts a) ∧ F.q x = toV2 ((D.tile t1).pts ra - (D.tile t1).pts a)) ∨
      (F.p x = toV2 ((D.tile t1).pts ra - (D.tile t1).pts a) ∧ F.q x = toV2 ((D.tile t1).pts pa - (D.tile t1).pts a)) := by
    rcases hpr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hspx0
    · exact hspx0.symm
  have hpa : pa ≠ a := by
    rcases hpr with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact fin3_ne_one a
    · exact fin3_ne_two a
  have hPQ : (D.tile t1).pts pa ≠ (D.tile t1).pts a := fun h => hpa ((D.tile t1).indep.injective h)
  have hwx := wall_adjacent F m h0 hpos (hcarr t1 pa) hP hPQ x
  -- Tile 3
  have hy3 : ∃ k'', (D.tile t3).pts k'' = (D.tile t1).pts a ∧
      ((F.p y = toV2 ((D.tile t3).pts (k'' + 1) - (D.tile t1).pts a) ∧ F.q y = toV2 ((D.tile t3).pts (k'' + 2) - (D.tile t1).pts a)) ∨
       (F.p y = toV2 ((D.tile t3).pts (k'' + 2) - (D.tile t1).pts a) ∧ F.q y = toV2 ((D.tile t3).pts (k'' + 1) - (D.tile t1).pts a))) := by
    rcases F.hspec y with ⟨k'', hk'', hh⟩ | ⟨-, m0, h0', hpos', -, -⟩
    · exact ⟨k'', hk'', hh⟩
    · exfalso
      have := localAngle_of_edge_coords (D.tile t3) m0 _ h0' hpos'
      rw [h3] at this; linarith
  obtain ⟨k'', hk'', hhy⟩ := hy3
  have hb3 : b3 ≠ k'' := fun h => hP3Q (by rw [h]; exact hk'')
  have hwy := wall_adjacent F m h0 hpos (hcarr t3 b3) hP3 hP3Q y
  have hyE : Par (F.pe ()) (F.q y) ∨ Par (F.p y) (F.qe ()) := by
    rcases fin3_cases b3 k'' hb3 with hb | hb <;> rcases hhy with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> subst hb
    · exact Or.inr (hwy.2 e1.symm)
    · exact Or.inl (hwy.1 e2.symm)
    · exact Or.inl (hwy.1 e2.symm)
    · exact Or.inr (hwy.2 e1.symm)
  -- the third tile as a fan element
  set zz : AtV D.toDissection ((D.tile t1).pts a) := ⟨z0, hmemz⟩ with hzz
  have hzx : zz ≠ x := fun h => hz0a (congrArg Subtype.val h)
  have hzy : zz ≠ y := fun h => hz0b (congrArg Subtype.val h)
  -- find a ray of `zz` parallel to `R - Q`
  have hRray : ∃ u : V2, (u = F.p zz ∨ u = F.q zz) ∧ Par u (toV2 ((D.tile t1).pts ra - (D.tile t1).pts a)) := by
    rcases hspx with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · -- p x = P direction, q x = R direction: x starts after the virtual sector
      have hxs : Par (F.p x) (F.qe ()) := hwx.2 e1.symm
      rcases hyE with hye | hys
      · obtain ⟨z, -, -, huniq, hz1, -⟩ := side_fan_middle F hcard x y hxy hxs hye
        have : zz = z := huniq zz hzx hzy
        refine ⟨F.p zz, Or.inl rfl, ?_⟩
        rw [← e2, this]; exact hz1
      · exact absurd (tile_first_ray_unique F x y (hxs.trans hys.symm)) hxy
    · have hxe : Par (F.pe ()) (F.q x) := hwx.1 e2.symm
      rcases hyE with hye | hys
      · exact absurd (tile_last_ray_unique F x y () hxe hye) hxy
      · obtain ⟨z, -, -, huniq, -, hz2⟩ := side_fan_middle F hcard y x hxy.symm hys hxe
        have : zz = z := huniq zz hzy hzx
        refine ⟨F.q zz, Or.inr rfl, ?_⟩
        rw [← e1, this]; exact hz2.symm
  obtain ⟨u, hu, hpar⟩ := hRray
  rcases nb_conclusion F zz hu hpar with ⟨k', m', hk', hm', t, ht, hW⟩ | hπ
  swap
  · exfalso
    have : (D.tile z0).localAngle ((D.tile t1).pts a) = Real.pi := hπ
    rw [hz0ang] at this; linarith
  -- |QR| = a
  have hinj : ∀ k, mA D k = mA D 1 → k = 1 := by
    intro k hk
    fin_cases k
    · exact absurd hk h01
    · rfl
    · exact absurd hk.symm h12
  have hed := vertex_edges D t1 a 1 hinj h1
  have e12 : (1 : Fin 3) + 1 = 2 := rfl
  have e10 : (1 : Fin 3) + 2 = 0 := rfl
  rw [e12, e10] at hed
  have hR : dist ((D.tile t1).pts a) ((D.tile t1).pts ra) = dist (D.model.pts 1) (D.model.pts 2) := by
    rcases hpr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases hed with ⟨d1, d2⟩ | ⟨d1, d2⟩
      · exfalso; rw [hcP] at d1; linarith
      · exact d2
    · rcases hed with ⟨d1, d2⟩ | ⟨d1, d2⟩
      · exact d1
      · exfalso; rw [hcP] at d2; linarith
  have hkQ : (D.tile z0).pts k' = (D.tile t1).pts a := hk'
  have hα' : (D.tile z0).localAngle ((D.tile z0).pts k') = mA D 0 := by rw [hkQ]; exact hz0ang
  have hR' : dist ((D.tile z0).pts k') ((D.tile t1).pts ra) = dist (D.model.pts 1) (D.model.pts 2) := by
    rw [hkQ]; exact hR
  have hW' : (D.tile z0).pts m' - (D.tile z0).pts k' = t • ((D.tile t1).pts ra - (D.tile z0).pts k') := by
    rw [hkQ]; exact hW
  exact ⟨z0, hz0a, hz0b, hz0ang, k', m', hkQ, hm',
    neighbor_alpha_R_in_edge D z0 k' m' h01 h02 hα' hm' ht hW' hR' hab hac⟩

end Erdos634.Draft.BeesonFan

#print axioms Erdos634.Draft.BeesonFan.neighbor_identity
