-- Draft/LaczFormal4a.lean -- Laczkovich (Discrete Math 140 (1995) Thm 4.1, 5.1) for pieces that are triangles with the SAME ANGLES (alpha,beta,gamma) but NOT nec. congruent:
--   `SimRD N` : a RegionDissection whose every tile has, up to a permutation of its corners, the angles of the model triangle (no size condition);
--   `scnt`, `sAsum`, `scorner_A`, `svertex_A`, `ssum_cnt_vtx` : the vertex-angle layer of `LaczFormalBZ1/BZ2/RGCondE`, PROOFS COPIED VERBATIM (they never use the congruence field, only `D.model`, `D.tile` and the angle matching `idx`).
--   `stile_identity` : Laczkovich's tile identity (see `LaczFormal51Id.tile_identity`) for such dissections of a triangle.
-- NOTE, UNAUDITED.  Credit: Laczkovich (Discrete Math. 140 (1995) Thm 4.1, 5.1), Beeson, Beeson-Zhang.
import Erdos634.Draft.LaczFormal51Id

open scoped Classical
open Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal.Graph Erdos634.Draft.LaczFormal.Thm21 Erdos634.TilePlacement Erdos634.KConj


namespace Erdos634.Draft.LaczFormal.RG

variable {N M : ℕ}

/-- A dissection of a region into triangles each having the angles of `model` (in some order); sizes arbitrary. -/
structure SimRD (N : ℕ) extends RegionDissection N where
  model : Tri
  angles_match : ∀ i, ∃ σ : Equiv.Perm (Fin 3), ∀ v, model.angleAt (σ v) = (tile i).angleAt v

theorem SimRD.exists_idx (D : SimRD N) :
    ∃ idx : Fin N → Equiv.Perm (Fin 3), ∀ i v, D.model.angleAt (idx i v) = (D.tile i).angleAt v := by
  choose σ hσ using D.angles_match
  exact ⟨σ, hσ⟩

/-- Number of tile corners located at `P` of model type `l`. -/
noncomputable def scnt (D : SimRD N) (idx : Fin N → Equiv.Perm (Fin 3)) (P : Plane) (l : Fin 3) : ℕ :=
  (Finset.univ.filter (fun p : Fin N × Fin 3 => (D.tile p.1).pts p.2 = P ∧ idx p.1 p.2 = l)).card

theorem sfiber_sum_P (D : SimRD N) (idx : Fin N → Equiv.Perm (Fin 3)) (P : Plane)
    (g : Fin 3 → ℝ) :
    ∑ i, ∑ v, (if (D.tile i).pts v = P then g (idx i v) else 0) = ∑ l, (scnt D idx P l : ℝ) * g l := by
  have h1 : ∀ l, (scnt D idx P l : ℝ) * g l = ∑ p : Fin N × Fin 3,
      (if (D.tile p.1).pts p.2 = P ∧ idx p.1 p.2 = l then g l else 0) := by
    intro l
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, scnt]
  calc ∑ i, ∑ v, (if (D.tile i).pts v = P then g (idx i v) else 0)
      = ∑ p : Fin N × Fin 3, (if (D.tile p.1).pts p.2 = P then g (idx p.1 p.2) else 0) :=
        by rw [Fintype.sum_prod_type]
    _ = ∑ p : Fin N × Fin 3, ∑ l, (if (D.tile p.1).pts p.2 = P ∧ idx p.1 p.2 = l then g l else 0) := by
        refine Finset.sum_congr rfl (fun p _ => ?_)
        by_cases hp : (D.tile p.1).pts p.2 = P
        · simp only [hp, true_and, if_true]
          rw [Finset.sum_ite_eq]; simp
        · simp [hp]
    _ = ∑ l, ∑ p : Fin N × Fin 3, (if (D.tile p.1).pts p.2 = P ∧ idx p.1 p.2 = l then g l else 0) :=
        Finset.sum_comm
    _ = ∑ l, (scnt D idx P l : ℝ) * g l := by simp_rw [h1]


theorem ssum_vc_eq (D : SimRD N) (idx : Fin N → Equiv.Perm (Fin 3))
    (hidxA : ∀ i v, D.model.angleAt (idx i v) = (D.tile i).angleAt v) (P : Plane) :
    ∑ l, (scnt D idx P l : ℝ) * D.model.angleAt l = ∑ i, vc (D.tile i) P := by
  rw [← sfiber_sum_P D idx P D.model.angleAt]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  unfold vc
  refine Finset.sum_congr rfl (fun v _ => ?_)
  split_ifs
  · exact hidxA i v
  · rfl

/-- **Angle equation at a vertex (general fan)**: corner angles, `π` per tile having `H` inside a side, and the virtual sectors add up to `2π`. -/
theorem shead_angle_sum_gen (D : SimRD N) (idx : Fin N → Equiv.Perm (Fin 3))
    (hidxA : ∀ i v, D.model.angleAt (idx i v) = (D.tile i).angleAt v) {H : Plane} {κ : Type} [Fintype κ]
    (F : ExtFan D.toRegionDissection H κ) :
    ∑ l, (scnt D idx H l : ℝ) * D.model.angleAt l + Real.pi * (Strn D.toRegionDissection H).card +
      ∑ j, wd (F.pe j) (F.qe j) = 2 * Real.pi := by
  classical
  have hsum := F.hsum
  set g : Fin N → ℝ := fun i => vc (D.tile i) H + if i ∈ Strn D.toRegionDissection H then Real.pi else 0 with hg
  have per : ∀ x : AtV D.toRegionDissection H, wd (F.p x) (F.q x) = g x.1 := by
    intro x
    rcases F.hspec x with ⟨k, hk, -⟩ | ⟨hnv, m, -, -, hq, -⟩
    · have hloc : (D.tile x.1).localAngle H = vc (D.tile x.1) H := by
        have e := vc_of_vertex (D.tile x.1) k
        rw [hk] at e; exact e.symm
      have hnS : x.1 ∉ Strn D.toRegionDissection H := by
        simp only [Strn, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_forall, not_not]
        intro _; exact ⟨k, hk⟩
      rw [F.hwd x, hloc, hg]
      simp [hnS]
    · have hvc : vc (D.tile x.1) H = 0 := vc_of_nonvertex _ _ (fun v h => hnv v h.symm)
      have hS : x.1 ∈ Strn D.toRegionDissection H := by
        simp only [Strn, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨x.2, hnv⟩
      have hw : wd (F.p x) (F.q x) = Real.pi := by rw [hq]; exact wd_straight (F.hok x).ne_p
      rw [hw, hg]
      simp [hvc, hS]
  have h1 : ∑ x : AtV D.toRegionDissection H, wd (F.p x) (F.q x) = ∑ i, g i := by
    calc ∑ x : AtV D.toRegionDissection H, wd (F.p x) (F.q x) = ∑ x : AtV D.toRegionDissection H, g x.1 :=
          Finset.sum_congr rfl (fun x _ => per x)
      _ = ∑ i ∈ Finset.univ.filter (fun i => H ∈ (D.tile i).carrier), g i := by
          symm
          exact Finset.sum_subtype (Finset.univ.filter (fun i => H ∈ (D.tile i).carrier)) (by simp)
            (fun i => g i)
      _ = ∑ i, g i := by
          rw [Finset.sum_filter_of_ne]
          intro i _ hne
          by_contra hnm
          apply hne
          have hvc : vc (D.tile i) H = 0 := vc_of_nonvertex _ _ (fun v h => hnm (vertex_mem h.symm))
          have hS : i ∉ Strn D.toRegionDissection H := fun h => hnm (by simp [Strn] at h; exact h.1)
          simp [hg, hvc, hS]
  have h2 : ∑ i, g i = ∑ i, vc (D.tile i) H + Real.pi * (Strn D.toRegionDissection H).card := by
    rw [hg]; simp only
    rw [Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [ssum_vc_eq D idx hidxA H, ← h2, ← h1]
  exact hsum


/-- **Angle equation at a vertex with a complete fan**: corner angles plus `π` per tile having `H` inside a side give `2π`. -/
theorem shead_angle_sum (D : SimRD N) (idx : Fin N → Equiv.Perm (Fin 3))
    (hidxA : ∀ i v, D.model.angleAt (idx i v) = (D.tile i).angleAt v) {H : Plane} {κ : Type} [Fintype κ]
    (F : ExtFan D.toRegionDissection H κ) (hemp : IsEmpty κ) :
    ∑ l, (scnt D idx H l : ℝ) * D.model.angleAt l + Real.pi * (Strn D.toRegionDissection H).card = 2 * Real.pi := by
  have h := shead_angle_sum_gen D idx hidxA F
  have hv : ∑ j, wd (F.pe j) (F.qe j) = 0 := by haveI := hemp; simp
  rw [hv, add_zero] at h
  exact h


variable [NeZero M]

/-- The total corner angle at `X`. -/
noncomputable def sAsum (D : SimRD N) (idx : Fin N → Equiv.Perm (Fin 3)) (X : Plane) : ℝ :=
  ∑ l, (scnt D idx X l : ℝ) * D.model.angleAt l

theorem sAsum_pos (D : SimRD N) (idx : Fin N → Equiv.Perm (Fin 3)) {X : Plane}
    (hvert : ∃ j k, (D.tile j).pts k = X) : 0 < sAsum D idx X := by
  obtain ⟨j, k, hk⟩ := hvert
  have hc : 1 ≤ scnt D idx X (idx j k) := by
    unfold scnt
    exact Finset.card_pos.mpr ⟨(j, k), by simp [hk]⟩
  unfold sAsum
  refine Finset.sum_pos' (fun l _ => mul_nonneg (Nat.cast_nonneg _) (Erdos634.MarchFlank.cornerAngle_pos D.model l).le) ⟨idx j k, Finset.mem_univ _, ?_⟩
  exact mul_pos (by exact_mod_cast hc) (Erdos634.MarchFlank.cornerAngle_pos D.model _)

/-- **The corner angle sum at a vertex of the polygon is the polygon angle.** -/
theorem scorner_A (D : SimRD N) [HasFansC D.toRegionDissection] (P : ConvPoly M) (hreg : D.region = P.carrier)
    (idx : Fin N → Equiv.Perm (Fin 3)) (hidxA : ∀ i v, D.model.angleAt (idx i v) = (D.tile i).angleAt v) (k : Fin M)
    (hvert : ∃ j k', (D.tile j).pts k' = P.v (k + 1)) : sAsum D idx (P.v (k + 1)) = P.angle (k + 1) := by
  classical
  have hpi := Real.pi_pos
  set V := P.v (k + 1) with hVdef
  obtain ⟨pT, qT, F, hpd, hqd, hcr, h1, h2, h3, h4, h5⟩ := fan_vertex_poly D.toRegionDissection P hreg k hvert
  have hqT : qT ≠ 0 := by intro h; rw [h] at hcr; unfold crs at hcr; simp at hcr
  obtain ⟨i0, k0, hk0⟩ := hvert
  have hmem0 : V ∈ (D.tile i0).carrier := hk0 ▸ subset_convexHull ℝ _ ⟨k0, rfl⟩
  have hsumT := corner_tile_sum D.toRegionDissection F hcr h1 h2 h3 h4
  have hwlt := wd_lt_pi_of_crs_pos hcr
  have hwpos := wd_pos (Or.inl hcr : SecOK pT qT)
  have hnostr : ∀ x : AtV D.toRegionDissection V, ∃ k, (D.tile x.1).pts k = V := by
    intro x
    rcases F.hspec x with ⟨k, hk, -⟩ | ⟨hnv, m', -, -, hq, -⟩
    · exact ⟨k, hk⟩
    · exfalso
      have hw : wd (F.p x) (F.q x) = Real.pi := by rw [hq]; exact wd_straight (F.hok x).ne_p
      have hle : wd (F.p x) (F.q x) ≤ ∑ y : AtV D.toRegionDissection V, wd (F.p y) (F.q y) :=
        Finset.single_le_sum (f := fun y => wd (F.p y) (F.q y)) (fun y _ => (wd_pos (F.hok y)).le) (Finset.mem_univ x)
      linarith
  have hStrn : Strn D.toRegionDissection V = ∅ := by
    ext j
    simp only [Strn, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, not_and, not_forall, not_not]
    intro hj
    exact hnostr ⟨j, hj⟩
  have hang := shead_angle_sum_gen D idx hidxA F
  have hvirt : ∑ j : Bool, wd (F.pe j) (F.qe j) = Real.pi + (Real.pi - wd pT qT) := by
    rw [Fintype.sum_bool, h1, h2, h3, h4, wd_straight hqT, wd_neg_left hcr]; ring
  rw [hStrn, hvirt] at hang
  simp only [Finset.card_empty, Nat.cast_zero, mul_zero, add_zero] at hang
  have hAsum : sAsum D idx V = wd pT qT := by unfold sAsum; linarith
  have hθ : P.angle (k + 1) = wd pT qT := by
    obtain ⟨ρ, hρ, hiff⟩ := P.vertex_local_T P.three_le k
    have hN : 0 < N := Fin.pos i0
    have hT1 : (P.locTri P.three_le k).pts 1 = V := rfl
    have hiffD : ∀ y, dist y ((P.locTri P.three_le k).pts 1) < ρ → (y ∈ D.region ↔ y ∈ (P.locTri P.three_le k).carrier) := by
      intro y hy; rw [hreg]; exact hiff y hy
    have hs := sum_localAngle_tri D.toRegionDissection hN (P.locTri P.three_le k) hρ hiffD
    have hwdt := tiles_angle_sum D.toRegionDissection V F.p F.q F.hwd
    have hwdT : wd pT qT = (P.locTri P.three_le k).localAngle V := by
      rw [← hsumT, hwdt]; exact hs
    have hloc : (P.locTri P.three_le k).localAngle V = P.angle (k + 1) := by
      have := Tri.localAngle_vertex (P.locTri P.three_le k) 1
      rw [hT1] at this
      rw [this]
      unfold ConvPoly.angle cornerAngle
      have e1 : k + 1 - 1 = k := by simp
      have e2 : k + 1 + 1 = k + 2 := (ConvPoly.fin_facts P.three_le k).2.2.2.2.2
      rw [e1, e2, EuclideanGeometry.angle_comm (P.v k)]
      rfl
    rw [← hloc, hwdT]
  rw [hAsum, hθ]

/-- **The total corner angle at a tiling vertex** of a dissection of a convex polygon. -/
theorem svertex_A (D : SimRD N) [HasFansC D.toRegionDissection] (P : ConvPoly M) (hreg : D.region = P.carrier)
    (idx : Fin N → Equiv.Perm (Fin 3)) (hidxA : ∀ i v, D.model.angleAt (idx i v) = (D.tile i).angleAt v) {X : Plane}
    (hvert : ∃ j k, (D.tile j).pts k = X) :
    (X ∈ interior D.region ∧ (sAsum D idx X = 2 * Real.pi ∨ sAsum D idx X = Real.pi)) ∨
    ((X ∉ interior D.region) ∧ (sAsum D idx X = Real.pi ∨ ∃ k : Fin M, X = P.v (k + 1) ∧ sAsum D idx X = P.angle (k + 1))) := by
  classical
  have hpi := Real.pi_pos
  have hA := sAsum_pos D idx hvert
  by_cases hint : X ∈ interior D.region
  · left
    refine ⟨hint, ?_⟩
    obtain ⟨F⟩ := extFan_interior D.toRegionDissection X hvert hint
    have hang := shead_angle_sum D idx hidxA F inferInstance
    have hAe : sAsum D idx X + Real.pi * ((Strn D.toRegionDissection X).card : ℝ) = 2 * Real.pi := hang
    rcases Nat.lt_or_ge (Strn D.toRegionDissection X).card 2 with hlt | hge
    · interval_cases hc : (Strn D.toRegionDissection X).card
      · left; simpa using hAe
      · right; simp at hAe; linarith
    · exfalso
      have : (2 : ℝ) ≤ (Strn D.toRegionDissection X).card := by exact_mod_cast hge
      nlinarith
  · right
    refine ⟨hint, ?_⟩
    rcases point_cases D.toRegionDissection P hreg hvert with h | ⟨i, t, ht0, ht1, hXt⟩ | ⟨k, hXk⟩
    · exact absurd h hint
    · left
      subst hXt
      obtain ⟨pT, F, hpd, hpe, hqe, hTgt⟩ := fan_open_edge D.toRegionDissection P hreg i ht0 ht1 hvert
      have hpT : pT ≠ 0 := hpd.ne_left
      have hang := shead_angle_sum_gen D idx hidxA F
      have hvirt : ∑ j : Unit, wd (F.pe j) (F.qe j) = Real.pi := by
        rw [Fintype.sum_unique]
        show wd (F.pe ()) (F.qe ()) = Real.pi
        rw [hpe, hqe, wd_ext hpT]
      rw [hvirt] at hang
      have hAe : sAsum D idx ((1 - t) • P.v i + t • P.v (i + 1)) +
          Real.pi * ((Strn D.toRegionDissection ((1 - t) • P.v i + t • P.v (i + 1))).card : ℝ) = Real.pi := by
        unfold sAsum; linarith
      rcases Nat.eq_zero_or_pos (Strn D.toRegionDissection ((1 - t) • P.v i + t • P.v (i + 1))).card with h0 | h0
      · rw [h0] at hAe; simpa using hAe
      · exfalso
        have : (1 : ℝ) ≤ (Strn D.toRegionDissection ((1 - t) • P.v i + t • P.v (i + 1))).card := by exact_mod_cast h0
        nlinarith
    · right
      refine ⟨k, hXk, ?_⟩
      subst hXk
      exact scorner_A D P hreg idx hidxA k hvert



theorem ssum_cnt_vtx (D : SimRD N) (idx : Fin N → Equiv.Perm (Fin 3)) (l : Fin 3) :
    ∑ v ∈ vtxSet D.toRegionDissection, scnt D idx v l = N := by
  classical
  set s : Finset (Fin N × Fin 3) := Finset.univ.filter (fun p => idx p.1 p.2 = l) with hs
  have hcard : s.card = N := by
    have : s.card = (Finset.univ : Finset (Fin N)).card := by
      refine Finset.card_bij (fun p _ => p.1) (fun _ _ => Finset.mem_univ _) ?_ ?_
      · intro p hp q hq hpq
        simp only [hs, Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
        have h1 : p.1 = q.1 := hpq
        have h2 : idx p.1 p.2 = idx p.1 q.2 := by rw [hp, h1, hq]
        exact Prod.ext h1 ((idx p.1).injective h2)
      · intro i _
        refine ⟨(i, (idx i).symm l), ?_, rfl⟩
        simp [hs]
    rw [this]; simp
  have hfib := Finset.card_eq_sum_card_fiberwise (f := fun p : Fin N × Fin 3 => (D.tile p.1).pts p.2) (s := s) (t := vtxSet D.toRegionDissection)
    (fun p _ => mem_vtxSet.mpr ⟨p.1, p.2, rfl⟩)
  refine Eq.trans ?_ hcard
  rw [hfib]
  refine Finset.sum_congr rfl fun v _ => ?_
  unfold scnt
  congr 1
  ext p
  simp [hs, and_comm]


/-- **The tile identity (Laczkovich 1995, proof of Thm 4.1).** -/
theorem stile_identity (D : SimRD N) (T : Tri) (hreg : D.region = T.carrier) :
    ∃ (c : Fin 3 → Fin 3 → ℕ) (ρ : Equiv.Perm (Fin 3)),
      (∀ i, T.angleAt (ρ i) = ∑ l, (c i l : ℝ) * D.model.angleAt l) ∧
      (∀ l l' : Fin 3, ∑ i, c i l' < ∑ i, c i l →
        ∃ (x : Fin 3 → ℕ) (v : ℕ), (v = 1 ∨ v = 2) ∧ x l < x l' ∧ ∑ k, (x k : ℝ) * D.model.angleAt k = v * Real.pi) := by
  classical
  obtain ⟨P, hPc, τ, hτ, hτv⟩ := exists_convpoly_of_tri' T
  set Dr := D with hDr
  have hreg : Dr.region = P.carrier := hreg.trans hPc.symm
  haveI : HasFansC Dr.toRegionDissection := hasFansC_poly _ P hreg
  obtain ⟨idx, hidxA⟩ := Dr.exists_idx
  set V := vtxSet Dr.toRegionDissection with hV
  set cor : Fin 3 → Plane := fun k => P.v (k + 1) with hcor
  have hcorV : ∀ k, cor k ∈ V := fun k =>
    mem_vtxSet.mpr (poly_vertex_is_tile_vertex Dr.toRegionDissection P hreg (k + 1))
  set S : Finset Plane := Finset.univ.image cor with hS
  have hSV : S ⊆ V := by
    intro x hx
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hx
    exact hcorV k
  have hinj : Function.Injective cor := convpoly3_inj P
  have hcorA : ∀ k, sAsum Dr idx (cor k) = T.angleAt (τ (k + 1)) := fun k => by
    rw [hcor]; simp only
    rw [scorner_A Dr P hreg idx hidxA k (poly_vertex_is_tile_vertex Dr.toRegionDissection P hreg (k + 1)), hτ]
  refine ⟨fun i l => scnt Dr idx (cor i) l, (Equiv.addRight (1 : Fin 3)).trans τ, ?_, ?_⟩
  · intro i
    have := hcorA i
    unfold sAsum at this
    simpa using this.symm
  · intro l l' hlt
    have hsumS : ∀ m, ∑ v ∈ S, scnt Dr idx v m = ∑ i, scnt Dr idx (cor i) m := fun m => by
      rw [hS, Finset.sum_image (fun a _ b _ h => hinj h)]
    have hsplit : ∀ m, ∑ v ∈ V \ S, scnt Dr idx v m + ∑ i, scnt Dr idx (cor i) m = N := fun m => by
      rw [← hsumS, Finset.sum_sdiff hSV]; exact ssum_cnt_vtx Dr idx m
    have hlt2 : ∑ v ∈ V \ S, scnt Dr idx v l < ∑ v ∈ V \ S, scnt Dr idx v l' := by
      have h1 := hsplit l; have h2 := hsplit l'
      simp only at hlt
      omega
    obtain ⟨v, hvmem, hv⟩ := Finset.exists_lt_of_sum_lt hlt2
    have hvV : v ∈ V := (Finset.mem_sdiff.mp hvmem).1
    have hvS : v ∉ S := (Finset.mem_sdiff.mp hvmem).2
    have hvert : ∃ j k, (Dr.tile j).pts k = v := mem_vtxSet.mp hvV
    refine ⟨fun k => scnt Dr idx v k, ?_⟩
    have hA : ∑ k, (scnt Dr idx v k : ℝ) * D.model.angleAt k = sAsum Dr idx v := rfl
    have hmain : sAsum Dr idx v = Real.pi ∨ sAsum Dr idx v = 2 * Real.pi := by
      rcases svertex_A Dr P hreg idx hidxA hvert with ⟨-, h | h⟩ | ⟨-, h | ⟨k, hk, -⟩⟩
      · exact Or.inr h
      · exact Or.inl h
      · exact Or.inl h
      · exact absurd (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, hk.symm⟩) hvS
    rcases hmain with h | h
    · exact ⟨1, Or.inl rfl, hv, by rw [hA, h]; simp⟩
    · exact ⟨2, Or.inr rfl, hv, by rw [hA, h]; push_cast; ring⟩

end Erdos634.Draft.LaczFormal.RG

#print axioms Erdos634.Draft.LaczFormal.RG.stile_identity
