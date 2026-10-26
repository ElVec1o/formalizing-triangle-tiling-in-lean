import Mathlib
import Erdos634.Draft.BRPFW4A2
import Erdos634.Draft.BRPFW4Mixed1
import Erdos634.Draft.BRPFW4Mixed3

/-!
Credit: Michael Beeson and Rosu (arXiv 2607.23453 v3, Lemma 32, first paragraph), Laczkovich, Bonfioli, Zhang, Paliy, Herdt.
# BRPF W4: Lemma 32 step A WITHOUT the west row clamp  (NOTE/UNAUDITED)
`L32_A_gen2` is `L32_A_gen` with the partition of the north edges started at `x(i0,r)` (the vertex of the tile of hypothesis (ii)), as in the printed proof, instead of at `x(0,r)`:
the clamp west of the start is `no_straddle_at_endpoint` for the `b` edge of that tile.  No `PRow` hypothesis.
-/

open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Erdos634.Draft.BRPFW4

open Erdos634.Geometry Erdos634.CertCoord Erdos634.MarchKillsFan Erdos634.MarchSlots
  Erdos634.MarchInduction Erdos634.RunPartition Erdos634.Draft.SideRun Set Erdos634.Draft.SideRunG
  Erdos634.Draft.ThmDRun

variable {N : ℕ} {D : CongruentDissection N} {e f : ℕ} {α β γ L ax ay ε x : ℝ}


/-- printed (ii) of Lemma 32 in lattice coordinates: a tile north of the row `η` with a vertex at `x(ξ,η)` and its `b` edge on the row running east (no angle stated) -/
def BEastG0 (D : CongruentDissection N) (e f ε x ξ η : ℝ) : Prop :=
  ∃ (t : Fin N) (k m : Fin 3), k ≠ m ∧ (D.tile t).pts k = lpG e f ε x ξ η ∧
    (D.tile t).pts m = lpG e f ε x (ξ + nuG e f) η ∧
    (∀ i, GHG f ((D.tile t).pts i) ≤ -(f ^ 2 * hhG e f * η))

theorem BEastG.to0 {e f ε x α ξ η : ℝ} (h : BEastG D e f ε x α ξ η) : BEastG0 D e f ε x ξ η := by
  obtain ⟨t, k, m, a, b, c, d, -⟩ := h
  exact ⟨t, k, m, a, b, c, d⟩

def L32HypG0 (D : CongruentDissection N) (e f ε x : ℝ) (n : ℕ) : Prop :=
  ∀ s r i0 : ℕ, 1 ≤ r → r < s → s ≤ n → i0 + r < s → TrapG D e f ε x s r →
    BEastG0 D e f ε x (i0 : ℝ) (r : ℝ) → False

set_option maxHeartbeats 1600000 in
theorem L32_A_gen3 (C : CtxBase D e f α β γ L ax ay ε x) {n s r i0 : ℕ} (hnv : n < f) (h1r : 1 ≤ r) (hrs : r < s)
    (hsn : s ≤ n) (hi0 : i0 + r < s) (Tt : TrapG D (e : ℝ) (f : ℝ) ε x s r)
    (hB : BEastG0 D (e : ℝ) (f : ℝ) ε x (i0 : ℝ) (r : ℝ)) :
    ∃ (tN : Fin N) (k m : Fin 3), k ≠ m ∧
      GHG (f : ℝ) ((D.tile tN).pts k) = -((f : ℝ) ^ 2 * hhG (e : ℝ) (f : ℝ) * (r : ℝ)) ∧
      GHG (f : ℝ) ((D.tile tN).pts m) = -((f : ℝ) ^ 2 * hhG (e : ℝ) (f : ℝ) * (r : ℝ)) ∧
      (∀ i, GHG (f : ℝ) ((D.tile tN).pts i) ≤ -((f : ℝ) ^ 2 * hhG (e : ℝ) (f : ℝ) * (r : ℝ))) ∧
      lpG (e : ℝ) (f : ℝ) ε x (((s - r : ℕ) : ℝ)) (r : ℝ) ∈
        openSegment ℝ ((D.tile tN).pts k) ((D.tile tN).pts m) := by
  by_contra hno
  push_neg at hno
  have S := C.S
  have hε := C.e2
  have hu := S.e0
  have huv := S.hef'
  have hh := hhG_pos hu huv
  have hc : (0 : ℝ) < (f : ℝ) ^ 2 := pow_pos (hu.trans huv) 2
  set η : ℝ := (r : ℝ) with hη
  have hη0 : 0 < η := by rw [hη]; exact_mod_cast (by omega : 0 < r)
  set m0 : ℕ := s - r with hm0def
  have hm0 : 1 ≤ m0 := by omega
  have hm0v : m0 < f := by omega
  have hm0R : (1 : ℝ) ≤ (m0 : ℝ) := by exact_mod_cast hm0
  set c0 : ℝ := -((f : ℝ) ^ 2 * hhG (e : ℝ) (f : ℝ) * η) with hc0
  set P := lpG (e : ℝ) (f : ℝ) ε x (i0 : ℝ) η with hPdef
  set R := lpG (e : ℝ) (f : ℝ) ε x (m0 : ℝ) η with hRdef
  have hF : GHG (f : ℝ) ≠ 0 := GHG_ne hu huv
  have hi0R : (i0 : ℝ) + 1 ≤ m0 := by
    have : i0 + 1 ≤ m0 := by omega
    exact_mod_cast this
  have hi0nn : (0 : ℝ) ≤ i0 := Nat.cast_nonneg i0
  have hcs : ((m0 - i0 : ℕ) : ℝ) = (m0 : ℝ) - i0 := Nat.cast_sub (by omega)
  have hPR : P ≠ R := lpG_ne_xi hu huv hε (by linarith)
  have hfP : GHG (f : ℝ) P = c0 := GHG_lp _ _ _ _ _ _
  have hfR : GHG (f : ℝ) R = c0 := GHG_lp _ _ _ _ _ _
  have hS : segment ℝ P R ⊆ {y | GHG (f : ℝ) y = c0} :=
    Erdos634.RunPartition.CSlot.segment_subset_level _ _ hfP hfR
  -- the nabla tiles below the row
  have hnab : ∀ i : ℕ, i < m0 → ∃ t, HasV D t (lpG (e : ℝ) (f : ℝ) ε x ((i : ℝ) + 1) (η - 1))
      (lpG (e : ℝ) (f : ℝ) ε x (i : ℝ) η) (lpG (e : ℝ) (f : ℝ) ε x ((i : ℝ) + 1) η) :=
    fun i hi => trap_nablaG Tt h1r (by omega)
  obtain ⟨tb, kb, mb, hkmb, hkb, hmb, hleb⟩ := hB
  have hPmem : P ∈ D.target.carrier := by
    rw [hPdef, ← hkb]; exact pts_mem_target D.toDissection _ _
  have hRmem : R ∈ D.target.carrier := by
    obtain ⟨t, ht⟩ := hnab (m0 - 1) (by omega)
    have ed : ((m0 - 1 : ℕ) : ℝ) + 1 = (m0 : ℝ) := by rw [Nat.cast_sub hm0]; simp
    have := ht.mem₃
    rwa [ed] at this
  have h1mem : lpG (e : ℝ) (f : ℝ) ε x ((i0 : ℝ) + 1) η ∈ D.target.carrier := by
    obtain ⟨t, ht⟩ := hnab i0 (by omega)
    exact ht.mem₃
  have hm1mem : lpG (e : ℝ) (f : ℝ) ε x ((m0 : ℝ) - 1) η ∈ D.target.carrier := by
    obtain ⟨t, ht⟩ := hnab (m0 - 1) (by omega)
    have ed : ((m0 - 1 : ℕ) : ℝ) = (m0 : ℝ) - 1 := by rw [Nat.cast_sub hm0]; simp
    have := ht.mem₂
    rwa [ed] at this
  have hint : openSegment ℝ P R ⊆ interior D.target.carrier :=
    C.seg_intG hPmem hRmem (Or.inl hη0) (Or.inl ⟨1, one_pos, h1mem⟩) (Or.inr ⟨1, one_pos, hm1mem⟩)
  have hwall : ∀ y ∈ openSegment ℝ P R, ∀ j, y ∉ interior (D.tile j).carrier := by
    intro y hy j
    have hys : y ∈ segment ℝ P R := openSegment_subset_segment ℝ P R hy
    have hRe : R = lpG (e : ℝ) (f : ℝ) ε x ((i0 : ℝ) + ((m0 - i0 : ℕ) : ℝ) * 1) (η + ((m0 - i0 : ℕ) : ℝ) * 0) :=
      lpG_congr (by rw [hcs]; ring) (by ring)
    rw [hRe] at hys
    obtain ⟨i, hi, hyi⟩ := seg_split_lpG (e := (e : ℝ)) (f := (f : ℝ)) (ε := ε) (x := x) (ξ := (i0 : ℝ)) (η := η)
      (dξ := 1) (dη := 0) (q := m0 - i0) (by omega) hys
    obtain ⟨t, ht⟩ := hnab (i0 + i) (by omega)
    obtain ⟨k, m, j', hkm, hkj, hmj, hk, hm, hj⟩ := ht
    have hseg : y ∈ segment ℝ ((D.tile t).pts m) ((D.tile t).pts j') := by
      rw [hm, hj]
      have ed1 : lpG (e : ℝ) (f : ℝ) ε x ((i0 : ℝ) + (i : ℝ) * 1) (η + (i : ℝ) * 0) = lpG (e : ℝ) (f : ℝ) ε x (((i0 + i : ℕ) : ℝ)) η :=
        lpG_congr (by push_cast; ring) (by ring)
      have ed2 : lpG (e : ℝ) (f : ℝ) ε x ((i0 : ℝ) + ((i : ℝ) + 1) * 1) (η + ((i : ℝ) + 1) * 0)
          = lpG (e : ℝ) (f : ℝ) ε x (((i0 + i : ℕ) : ℝ) + 1) η := lpG_congr (by push_cast; ring) (by ring)
      rw [ed1, ed2] at hyi
      exact hyi
    exact seg_wall D.toDissection hmj hseg j
  -- the end `R` lies on a chain edge
  obtain ⟨ER, hER, hRER⟩ := endpoint_in_chain D.toDissection (GHG (f : ℝ)) hF c0 hPR hS hint hwall
  obtain ⟨a, b, hab, hpa, hqb, hedge⟩ := chain_edge_coords C hER
  obtain ⟨hER1, hER2, hERle⟩ := Dissection.mem_lineChain.mp hER
  have hRER' := hRER
  rw [hedge] at hRER'
  obtain ⟨tR, htR1, htR2, htR⟩ := row_seg_param hRER'
  have htRm : tR = (m0 : ℝ) := lpG_xi_eq hu huv hε htR.symm
  rw [htRm] at htR1 htR2
  by_cases hend : (m0 : ℝ) = a ∨ (m0 : ℝ) = b
  · -- `R` is an endpoint of the chain edge `ER`: contradiction with the window `RC`
    exfalso
    have hendER : (D.tile ER.1).pts ER.2 = R ∨ (D.tile ER.1).pts (ER.2 + 1) = R := by
      rcases hend with h | h
      · left; rw [hpa, ← h]
      · right; rw [hqb, ← h]
    -- the `b`-edge running east
    have hν0 : 0 < nuG (e : ℝ) (f : ℝ) := nuG_pos hu huv
    obtain ⟨e0, he0, hedge0, hdist0, hendP⟩ : ∃ e0 ∈ D.toDissection.lineChain (GHG (f : ℝ)) c0,
        (D.tile e0.1).edge e0.2 = segment ℝ (lpG (e : ℝ) (f : ℝ) ε x (i0 : ℝ) η)
          (lpG (e : ℝ) (f : ℝ) ε x ((i0 : ℝ) + nuG (e : ℝ) (f : ℝ)) η) ∧
        dist ((D.tile e0.1).pts e0.2) ((D.tile e0.1).pts (e0.2 + 1)) = (f : ℝ) ^ 2 - (e : ℝ) ^ 2 ∧
        ((D.tile e0.1).pts e0.2 = lpG (e : ℝ) (f : ℝ) ε x (i0 : ℝ) η ∨
          (D.tile e0.1).pts (e0.2 + 1) = lpG (e : ℝ) (f : ℝ) ε x (i0 : ℝ) η) := by
      have hdb : dist (lpG (e : ℝ) (f : ℝ) ε x (i0 : ℝ) η)
          (lpG (e : ℝ) (f : ℝ) ε x ((i0 : ℝ) + nuG (e : ℝ) (f : ℝ)) η) = (f : ℝ) ^ 2 - (e : ℝ) ^ 2 := by
        rw [dist_rowG (a := (i0 : ℝ)) (b := (i0 : ℝ) + nuG (e : ℝ) (f : ℝ)) hu huv hε (by linarith)]
        have := nuG_spec hu huv
        linarith
      have hg1 : GHG (f : ℝ) (lpG (e : ℝ) (f : ℝ) ε x (i0 : ℝ) η) = c0 := GHG_lp _ _ _ _ _ _
      have hg2 : GHG (f : ℝ) (lpG (e : ℝ) (f : ℝ) ε x ((i0 : ℝ) + nuG (e : ℝ) (f : ℝ)) η) = c0 :=
        GHG_lp _ _ _ _ _ _
      rcases pair_index kb mb hkmb with h | h
      · refine ⟨(tb, kb), Dissection.mem_lineChain.mpr ⟨?_, ?_, hleb⟩, ?_, ?_⟩
        · show GHG (f : ℝ) ((D.tile tb).pts kb) = c0
          rw [hkb]; exact hg1
        · show GHG (f : ℝ) ((D.tile tb).pts (kb + 1)) = c0
          rw [← h, hmb]; exact hg2
        · show segment ℝ ((D.tile tb).pts kb) ((D.tile tb).pts (kb + 1)) = _
          rw [← h, hkb, hmb]
        · refine ⟨?_, Or.inl hkb⟩
          show dist ((D.tile tb).pts kb) ((D.tile tb).pts (kb + 1)) = _
          rw [← h, hkb, hmb]; exact hdb
      · refine ⟨(tb, mb), Dissection.mem_lineChain.mpr ⟨?_, ?_, hleb⟩, ?_, ?_⟩
        · show GHG (f : ℝ) ((D.tile tb).pts mb) = c0
          rw [hmb]; exact hg2
        · show GHG (f : ℝ) ((D.tile tb).pts (mb + 1)) = c0
          rw [← h, hkb]; exact hg1
        · show segment ℝ ((D.tile tb).pts mb) ((D.tile tb).pts (mb + 1)) = _
          rw [← h, hkb, hmb, segment_symm]
        · refine ⟨?_, Or.inr ?_⟩
          · show dist ((D.tile tb).pts mb) ((D.tile tb).pts (mb + 1)) = _
            rw [← h, hkb, hmb, dist_comm]; exact hdb
          · show (D.tile tb).pts (mb + 1) = _
            rw [← h]; exact hkb
    set R' := lpG (e : ℝ) (f : ℝ) ε x ((m0 : ℝ) + 1) η with hR'def
    set P' := lpG (e : ℝ) (f : ℝ) ε x ((i0 : ℝ) - 1) η with hP'def
    have hstrR : ∀ ed ∈ D.toDissection.lineChain (GHG (f : ℝ)) c0,
        ¬ Straddles ((D.tile ed.1).edge ed.2) R' R P := by
      intro ed he
      rw [straddles_symm]
      exact no_straddle_at_endpoint C (by linarith : (i0 : ℝ) < m0) (by linarith : (m0 : ℝ) < m0 + 1) hER hendER he
    have hstrP : ∀ ed ∈ D.toDissection.lineChain (GHG (f : ℝ)) c0,
        ¬ Straddles ((D.tile ed.1).edge ed.2) P' P R := fun ed he =>
      no_straddle_at_endpoint C (by linarith : (i0 : ℝ) - 1 < i0) (by linarith : (i0 : ℝ) < m0) he0 hendP he
    have hfP' : GHG (f : ℝ) P' = c0 := GHG_lp _ _ _ _ _ _
    have hfR' : GHG (f : ℝ) R' = c0 := GHG_lp _ _ _ _ _ _
    have hm0p : (0 : ℝ) < (m0 : ℝ) + 1 := by linarith
    have hP'm : P ∈ openSegment ℝ P' R := by
      rw [openSegment_eq_image_lineMap]
      have hpos : 0 < (m0 : ℝ) - i0 + 1 := by linarith
      refine ⟨1 / ((m0 : ℝ) - i0 + 1), ⟨div_pos one_pos hpos, ?_⟩, ?_⟩
      · rw [div_lt_one hpos]; linarith
      · rw [hP'def, hRdef, lineMap_lpG, hPdef]
        refine lpG_congr ?_ (by ring)
        field_simp; ring
    have hR'm : R ∈ openSegment ℝ P R' := by
      rw [openSegment_eq_image_lineMap]
      have hpos2 : 0 < (m0 : ℝ) - i0 + 1 := by linarith
      refine ⟨((m0 : ℝ) - i0) / ((m0 : ℝ) - i0 + 1), ⟨div_pos (by linarith) hpos2, ?_⟩, ?_⟩
      · rw [div_lt_one hpos2]; linarith
      · rw [hR'def, hPdef, hRdef, lineMap_lpG]
        refine lpG_congr ?_ (by ring)
        field_simp; ring
    have hrun := run_partition D.toDissection (GHG (f : ℝ)) hF c0 hPR hfP' hfR' hP'm hR'm hS hint hwall
      hstrP hstrR
    -- the edge `e0` stays west of `R`
    have hνle : (i0 : ℝ) + nuG (e : ℝ) (f : ℝ) ≤ m0 := by
      by_contra hlt
      push_neg at hlt
      apply hstrR e0 he0
      rw [hedge0]
      set δ : ℝ := min 1 ((i0 : ℝ) + nuG (e : ℝ) (f : ℝ) - m0) / 2 with hδ
      have hδpos : 0 < min 1 ((i0 : ℝ) + nuG (e : ℝ) (f : ℝ) - m0) := lt_min one_pos (by linarith)
      have hδ1 : min 1 ((i0 : ℝ) + nuG (e : ℝ) (f : ℝ) - m0) ≤ 1 := min_le_left _ _
      have hδ2 : min 1 ((i0 : ℝ) + nuG (e : ℝ) (f : ℝ) - m0) ≤ (i0 : ℝ) + nuG (e : ℝ) (f : ℝ) - m0 := min_le_right _ _
      have hi0lt : (i0 : ℝ) < (i0 : ℝ) + nuG (e : ℝ) (f : ℝ) := by linarith
      refine ⟨⟨lpG (e : ℝ) (f : ℝ) ε x ((m0 : ℝ) + δ) η, ?_, ?_⟩,
        ⟨lpG (e : ℝ) (f : ℝ) ε x (((i0 : ℝ) + m0) / 2) η, ?_, ?_⟩⟩
      · exact row_seg_mem (ne_of_lt hi0lt) (by rw [min_eq_left hi0lt.le]; linarith)
          (by rw [max_eq_right hi0lt.le]; linarith)
      · refine mem_openSegment_of_ne_left_right ?_ ?_ ?_
        · exact lpG_ne_xi hu huv hε (by linarith)
        · exact lpG_ne_xi hu huv hε (by linarith)
        · exact row_seg_mem (by linarith) (by rw [min_eq_right (by linarith)]; linarith)
            (by rw [max_eq_left (by linarith)]; linarith)
      · exact row_seg_mem (ne_of_lt hi0lt) (by rw [min_eq_left hi0lt.le]; linarith)
          (by rw [max_eq_right hi0lt.le]; linarith)
      · refine mem_openSegment_of_ne_left_right ?_ ?_ ?_
        · exact lpG_ne_xi hu huv hε (by linarith)
        · exact lpG_ne_xi hu huv hε (by linarith)
        · exact row_seg_mem (by linarith) (by rw [min_eq_right (by linarith)]; linarith)
            (by rw [max_eq_left (by linarith)]; linarith)
    have hsub0 : (D.tile e0.1).edge e0.2 ⊆ segment ℝ P R := by
      rw [hedge0]
      refine (convex_segment P R).segment_subset ?_ ?_
      · exact left_mem_segment ℝ P R
      · exact row_seg_mem (by linarith) (by rw [min_eq_left (by linarith)]; linarith)
          (by rw [max_eq_right (by linarith)]; linarith)
    obtain ⟨x', y', z', hxyz⟩ := Erdos634.Draft.W2E1.sum_split_semigroup _
      (fun ed : Fin N × Fin 3 => dist ((D.tile ed.1).pts ed.2) ((D.tile ed.1).pts (ed.2 + 1)))
      ((e : ℝ) * f) ((f : ℝ) ^ 2 - (e : ℝ) ^ 2) ((f : ℝ) ^ 2)
      (dist P R) (fun ed _ => edge_length_casesG D S.hM ed.1 ed.2)
      (Finset.mem_filter.mpr ⟨he0, hsub0⟩) hrun
    have hdPR : dist P R = (((m0 - i0 : ℕ) : ℝ)) * ((f : ℝ) ^ 2) := by
      rw [hPdef, hRdef, dist_rowG (a := (i0 : ℝ)) (b := (m0 : ℝ)) hu huv hε (by linarith), hcs]
    rw [hdist0, hdPR] at hxyz
    have hreal : (x' : ℝ) * ((f : ℝ) * e) + (((y' + 1 : ℕ) : ℝ)) * ((f : ℝ) ^ 2 - (e : ℝ) ^ 2) + (z' : ℝ) * (f : ℝ) ^ 2
        = (((m0 - i0 : ℕ) : ℝ)) * (f : ℝ) ^ 2 := by
      push_cast; linarith
    have := window_C S.he S.hef S.hco (by omega : 1 ≤ m0 - i0) (by omega : m0 - i0 < f) (P := x') (Q := y' + 1) (R := z') hreal
    omega
  · -- `R` is in the relative interior of the chain edge
    push_neg at hend
    apply hno ER.1 ER.2 (ER.2 + 1) ((fin3_succ_ne ER.2).2.1.symm) hER1 hER2 hERle
    rw [hpa, hqb]
    refine mem_openSegment_of_ne_left_right ?_ ?_ ?_
    · exact lpG_ne_xi hu huv hε (Ne.symm hend.1)
    · exact lpG_ne_xi hu huv hε (Ne.symm hend.2)
    · rw [← hedge]; exact hRER


theorem lemma32_gen3 (C : CtxBase D e f α β γ L ax ay ε x) {n : ℕ} (hn1 : 1 ≤ n) (hnv : n < f)
    (hcr : ∀ i : ℕ, i < n → ∃ (t : Fin N) (k m : Fin 3), k ≠ m ∧ (D.tile t).pts k = lpG (e : ℝ) (f : ℝ) ε x (i : ℝ) 0 ∧
      (D.tile t).pts m = lpG (e : ℝ) (f : ℝ) ε x ((i : ℝ) + 1) 0)
    (hQfr : ∀ w : ℕ, 1 ≤ w → w ≤ n → lpG (e : ℝ) (f : ℝ) ε x (w : ℝ) 0 ∈ frontier D.target.carrier)
    (hQnv : ∀ w : ℕ, 1 ≤ w → w < n → lpG (e : ℝ) (f : ℝ) ε x (w : ℝ) 0 ∉ Set.range D.target.pts)
    (hVf : lpG (e : ℝ) (f : ℝ) ε x (n : ℝ) 0 ∈ frontier D.target.carrier)
    (hVnv : (∃ (t' : Fin N) (k m : Fin 3), k ≠ m ∧ (D.tile t').pts k = lpG (e : ℝ) (f : ℝ) ε x (n : ℝ) 0 ∧
        (D.tile t').pts m 1 = 0 ∧ (D.tile t').pts m ≠ lpG (e : ℝ) (f : ℝ) ε x (n : ℝ) 0 ∧
        (D.tile t').localAngle (lpG (e : ℝ) (f : ℝ) ε x (n : ℝ) 0) = γ) →
      lpG (e : ℝ) (f : ℝ) ε x (n : ℝ) 0 ∉ Set.range D.target.pts)
    (hnoγ : ∀ (t : Fin N) (k : Fin 3), (D.tile t).pts k ∈ Set.range D.target.pts →
      (D.tile t).localAngle ((D.tile t).pts k) ≠ γ)
    (hstop : lpG (e : ℝ) (f : ℝ) ε x (n : ℝ) 0 ∈ Set.range D.target.pts ∨
      ∃ (t' : Fin N) (k m : Fin 3), k ≠ m ∧ (D.tile t').pts k = lpG (e : ℝ) (f : ℝ) ε x (n : ℝ) 0 ∧
        (D.tile t').pts m 1 = 0 ∧ (D.tile t').pts m ≠ lpG (e : ℝ) (f : ℝ) ε x (n : ℝ) 0 ∧
        (D.tile t').localAngle (lpG (e : ℝ) (f : ℝ) ε x (n : ℝ) 0) = γ) :
    L32HypG0 D (e : ℝ) (f : ℝ) ε x n := by
  have S := C.S
  have hε := C.e2
  have hu := S.e0
  have huv := S.hef'
  intro s0 r0 i00
  have key : ∀ k : ℕ, ∀ s r i0 : ℕ, n - s = k → 1 ≤ r → r < s → s ≤ n → i0 + r < s →
      TrapG D (e : ℝ) (f : ℝ) ε x s r → BEastG0 D (e : ℝ) (f : ℝ) ε x (i0 : ℝ) (r : ℝ) → False := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro s r i0 hk h1r hrs hsn hi0 Tt hB
      obtain ⟨tN, kN, mN, hkm, hk', hm', hle', hR'⟩ :=
        L32_A_gen3 C hnv h1r hrs hsn hi0 Tt hB
      obtain ⟨hcol, hintσ⟩ := L32_BG C hnv h1r hrs hsn Tt ⟨tN, kN, mN, hkm, hk', hm', hle', hR'⟩
      -- the run does not stop at `q_0`
      have hsn' : s < n := by
        by_contra hge
        have hs : s = n := by omega
        subst hs
        refine stop_contra C hn1 ?_ hVf hVnv hnoγ hstop
        have := hcol 0 (by omega)
        simpa using this
      have hrunS : UTG D (e : ℝ) (f : ℝ) ε x (s : ℝ) 0 := by
        obtain ⟨t, k', m', hkm', hk', hm'⟩ := hcr s hsn'
        have hs1 : 1 ≤ s := by omega
        have hU : UTG D (e : ℝ) (f : ℝ) ε x ((s : ℝ) - 1) 0 := by
          have := Tt.1 (s - 1) 0 (by omega) (by omega)
          exact UTG_congr this (by rw [Nat.cast_sub hs1]; simp) (by simp)
        have hN : DTG D (e : ℝ) (f : ℝ) ε x ((s : ℝ) - 1) 0 := by
          have := hcol 0 (by omega)
          exact DTG_congr this (by rw [Nat.sub_zero, Nat.cast_sub hs1]; simp) (by simp)
        exact orient_stepG C hs1 (hQfr s hs1 hsn) (hQnv s hs1 hsn') hU hN hkm' hk' hm'
      -- the `α`-tiles at the interior diagonal vertices
      have hG : ∀ j : ℕ, j < r → UTG D (e : ℝ) (f : ℝ) ε x ((s - j : ℕ) : ℝ) (j : ℝ) ∨
          BEastG D (e : ℝ) (f : ℝ) ε x α ((s - j : ℕ) : ℝ) (j : ℝ) := by
        intro j hj
        rcases Nat.eq_zero_or_pos j with rfl | hj0
        · left
          simpa using hrunS
        · have hξ : ((s - j : ℕ) : ℝ) = (s : ℝ) - j := Nat.cast_sub (by omega)
          have hjR : (0 : ℝ) < j := by exact_mod_cast hj0
          have hjr : (j : ℝ) < r := by exact_mod_cast hj
          have haR : ((s - r : ℕ) : ℝ) + (r : ℝ) = (s : ℝ) := by rw [Nat.cast_sub hrs.le]; ring
          have hrpos : (0 : ℝ) < r := by linarith
          have hx : lpG (e : ℝ) (f : ℝ) ε x ((s - j : ℕ) : ℝ) (j : ℝ) ∈ interior D.target.carrier := by
            apply hintσ
            rw [openSegment_eq_image_lineMap]
            refine ⟨((r : ℝ) - j) / r, ⟨by apply div_pos <;> linarith, ?_⟩, ?_⟩
            · rw [div_lt_one hrpos]; linarith
            · rw [lineMap_lpG, hξ]
              refine lpG_congr ?_ ?_
              · rw [← haR]; field_simp; ring
              · field_simp; ring
          have ed1 : ((s - j - 1 : ℕ) : ℝ) = ((s - j : ℕ) : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega), hξ]; simp
          have ej : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by rw [Nat.cast_sub hj0]; simp
          have u1 : UTG D (e : ℝ) (f : ℝ) ε x (((s - j : ℕ) : ℝ) - 1) (j : ℝ) :=
            UTG_congr (Tt.1 (s - j - 1) j (by omega) (by omega)) ed1 rfl
          have u2 : UTG D (e : ℝ) (f : ℝ) ε x ((s - j : ℕ) : ℝ) ((j : ℝ) - 1) :=
            UTG_congr (Tt.1 (s - j) (j - 1) (by omega) (by omega)) rfl ej
          have d3 : DTG D (e : ℝ) (f : ℝ) ε x (((s - j : ℕ) : ℝ) - 1) ((j : ℝ) - 1) :=
            DTG_congr (Tt.2 (s - j - 1) (j - 1) (by omega) (by omega)) ed1 ej
          have d4 : DTG D (e : ℝ) (f : ℝ) ε x (((s - j : ℕ) : ℝ) - 1) (j : ℝ) := by
            have := hcol j hj
            have ed2 : ((s - 1 - j : ℕ) : ℝ) = ((s - j : ℕ) : ℝ) - 1 := by
              rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), hξ]; simp; ring
            exact DTG_congr this ed2 rfl
          have d5 : DTG D (e : ℝ) (f : ℝ) ε x ((s - j : ℕ) : ℝ) ((j : ℝ) - 1) := by
            have := hcol (j - 1) (by omega)
            have ed2 : ((s - 1 - (j - 1) : ℕ) : ℝ) = ((s - j : ℕ) : ℝ) := by
              congr 1; omega
            exact DTG_congr this ed2 ej
          exact sector_dichotomy_UDG C hx u1 u2 d3 d4 d5
      -- conclusion
      by_cases hall : ∀ j : ℕ, j < r → UTG D (e : ℝ) (f : ℝ) ε x ((s - j : ℕ) : ℝ) (j : ℝ)
      · have hT : TrapG D (e : ℝ) (f : ℝ) ε x (s + 1) r := by
          refine ⟨fun i j hj hij => ?_, fun i j hj hij => ?_⟩
          · by_cases hlt : i + j + 1 ≤ s
            · exact Tt.1 i j hj hlt
            · have hij' : i = s - j := by omega
              have := hall j hj
              rw [← hij'] at this
              exact this
          · by_cases hlt : i + j + 2 ≤ s
            · exact Tt.2 i j hj hlt
            · have hij' : i = s - 1 - j := by omega
              have := hcol j hj
              rw [← hij'] at this
              exact this
        exact ih (n - (s + 1)) (by omega) (s + 1) r i0 rfl h1r (by omega) (by omega) (by omega) hT hB
      · push_neg at hall
        have hex : ∃ j : ℕ, j < r ∧ ¬ UTG D (e : ℝ) (f : ℝ) ε x ((s - j : ℕ) : ℝ) (j : ℝ) := hall
        obtain ⟨js, hjsr, hjsU, hmin⟩ : ∃ js : ℕ, js < r ∧ ¬ UTG D (e : ℝ) (f : ℝ) ε x ((s - js : ℕ) : ℝ) (js : ℝ) ∧
            ∀ j : ℕ, j < js → UTG D (e : ℝ) (f : ℝ) ε x ((s - j : ℕ) : ℝ) (j : ℝ) := by
          refine ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2, fun j hj => ?_⟩
          by_contra hn
          exact Nat.find_min hex hj ⟨by have := (Nat.find_spec hex).1; omega, hn⟩
        have hjs1 : 1 ≤ js := by
          rcases Nat.eq_zero_or_pos js with h0 | h0
          · exfalso; apply hjsU; rw [h0]; simpa using hrunS
          · exact h0
        have hBE := (hG js hjsr).resolve_left hjsU
        have hT : TrapG D (e : ℝ) (f : ℝ) ε x (s + 1) js := by
          refine ⟨fun i j hj hij => ?_, fun i j hj hij => ?_⟩
          · by_cases hlt : i + j + 1 ≤ s
            · exact Tt.1 i j (by omega) hlt
            · have hij' : i = s - j := by omega
              have := hmin j hj
              rw [← hij'] at this
              exact this
          · by_cases hlt : i + j + 2 ≤ s
            · exact Tt.2 i j (by omega) hlt
            · have hij' : i = s - 1 - j := by omega
              have := hcol j (by omega)
              rw [← hij'] at this
              exact this
        exact ih (n - (s + 1)) (by omega) (s + 1) js (s - js) rfl hjs1 (by omega) (by omega) (by omega) hT (BEastG.to0 hBE)
  intro hr0 hrs0 hsn0 hi0 Tt hB
  exact key (n - s0) s0 r0 i00 rfl hr0 hrs0 hsn0 hi0 Tt hB



end Erdos634.Draft.BRPFW4
