import Mathlib
import Erdos634.Draft.L1990LocI

/-!
# Laczkovich, Combinatorica 10 (1990), Lemma 3, printed non-convex form: a witness with a REFLEX vertex

NOTE, UNAUDITED.  Credit: Miklos Laczkovich (Combinatorica 10 (1990), Lemma 3), Beeson-Zhang.

The existing witness `L1990Loc.witness_triangle_balance` is a convex triangle.  Here the hypotheses of `lemma3_nc_print`
are exhibited for a NON-convex polygon, the dart (concave quadrilateral)
`A = (0,0), B = (1,3), C = (3,0), R = (2,1)` (edges `AB, BC, CR, RA`), whose vertex `R` is reflex (interior angle `> pi`):
the notch is the triangle `A R C` removed from the triangle `A B C`.  It is dissected into the two triangles
`A R B` and `B R C`, `N = 2` tiles, and the line is `x = 1`, through the convex PEAK vertex `B` (the only polygon vertex on the line).
Proved:
* `edgeData_Zd`: `EdgeData` for the four edges (frontier = union of the edges, pairwise meeting only at endpoints);
* `vertOK_Zd`: `VertOK` at all eight edge endpoints for `x1 = 1` (the vertices `A, C, R` are off the line; at `B` the clauses (CV), (VS) are the real ones);
* `witness_dart_balance`: `Balance ⊤ (absc Dd) 1`, from `lemma3_nc_print`, for the dissection `Dd` of the dart (tiles with `SlopeIn ⊤`, trivially);
* `R_not_convex`, `vertOK_R_fails`: the dart really is non-convex at `R`: (CV) fails at `R` for every radius, so `VertOK Zd 2 R` is false
  (the print would exclude the line `x = 2`).  `witness_reflex` bundles this with the balance statement.
Honest scope: the reflex vertex `R` is NOT on the line (it could not be: (CV) fails there); the witness shows the theorem applies to a polygon with a reflex vertex
when the line avoids it, with every hypothesis exhibited.  The subfield is `⊤` (as in LocJ): `SlopeIn ⊤` carries no information.
-/

namespace Erdos634.Draft.Wk23Lemma3NCWit

open Erdos634.Geometry Erdos634.CertCoord Erdos634.RegionDissection Erdos634.Laczkovich.L1990F3
open Erdos634.Laczkovich.L1990A (Balance)
open Erdos634.Laczkovich.L1990NC2 (seg_coords not_interior_of_dir)
open Erdos634.Laczkovich.L1990F4b (mkPt_apply_eq)
open Erdos634.Laczkovich.L1990Loc

def Z1 : Set Plane := {q | 0 ≤ 3 * q 0 - q 1 ∧ 0 ≤ 5 - 2 * q 0 - q 1 ∧ 0 ≤ 2 * q 1 - q 0}
def Z2 : Set Plane := {q | 0 ≤ 9 - 3 * q 0 - 2 * q 1 ∧ 0 ≤ 2 * q 0 + q 1 - 5 ∧ 0 ≤ q 0 + q 1 - 3}
/-- the dart. -/
def Zd : Set Plane := Z1 ∪ Z2
def O1 : Set Plane := {q | 0 < 3 * q 0 - q 1 ∧ 0 < 5 - 2 * q 0 - q 1 ∧ 0 < 2 * q 1 - q 0}
def O2 : Set Plane := {q | 0 < 9 - 3 * q 0 - 2 * q 1 ∧ 0 < 2 * q 0 + q 1 - 5 ∧ 0 < q 0 + q 1 - 3}
def OW : Set Plane := {q | 0 < 3 * q 0 - q 1 ∧ 0 < 2 * q 1 - q 0 ∧ 0 < q 0 + q 1 - 3 ∧ 0 < 9 - 3 * q 0 - 2 * q 1}
/-- the triangle `A B C` (two half-planes suffice near `B`). -/
def Dtri : Set Plane := {q | 0 ≤ 3 * q 0 - q 1 ∧ 0 ≤ 9 - 3 * q 0 - 2 * q 1}

theorem isClosed_Z1 : IsClosed Z1 := by
  have : Z1 = {q : Plane | 0 ≤ 3 * q 0 - q 1} ∩ ({q : Plane | 0 ≤ 5 - 2 * q 0 - q 1} ∩ {q : Plane | 0 ≤ 2 * q 1 - q 0}) := rfl
  rw [this]
  exact (isClosed_le continuous_const (by fun_prop)).inter
    ((isClosed_le continuous_const (by fun_prop)).inter (isClosed_le continuous_const (by fun_prop)))

theorem isClosed_Z2 : IsClosed Z2 := by
  have : Z2 = {q : Plane | 0 ≤ 9 - 3 * q 0 - 2 * q 1} ∩ ({q : Plane | 0 ≤ 2 * q 0 + q 1 - 5} ∩ {q : Plane | 0 ≤ q 0 + q 1 - 3}) := rfl
  rw [this]
  exact (isClosed_le continuous_const (by fun_prop)).inter
    ((isClosed_le continuous_const (by fun_prop)).inter (isClosed_le continuous_const (by fun_prop)))

theorem isClosed_Zd : IsClosed Zd := isClosed_Z1.union isClosed_Z2

theorem isOpen_O1 : IsOpen O1 := by
  have : O1 = {q : Plane | 0 < 3 * q 0 - q 1} ∩ ({q : Plane | 0 < 5 - 2 * q 0 - q 1} ∩ {q : Plane | 0 < 2 * q 1 - q 0}) := rfl
  rw [this]
  exact (isOpen_lt continuous_const (by fun_prop)).inter
    ((isOpen_lt continuous_const (by fun_prop)).inter (isOpen_lt continuous_const (by fun_prop)))

theorem isOpen_O2 : IsOpen O2 := by
  have : O2 = {q : Plane | 0 < 9 - 3 * q 0 - 2 * q 1} ∩ ({q : Plane | 0 < 2 * q 0 + q 1 - 5} ∩ {q : Plane | 0 < q 0 + q 1 - 3}) := rfl
  rw [this]
  exact (isOpen_lt continuous_const (by fun_prop)).inter
    ((isOpen_lt continuous_const (by fun_prop)).inter (isOpen_lt continuous_const (by fun_prop)))

theorem isOpen_OW : IsOpen OW := by
  have : OW = {q : Plane | 0 < 3 * q 0 - q 1} ∩ ({q : Plane | 0 < 2 * q 1 - q 0} ∩
      ({q : Plane | 0 < q 0 + q 1 - 3} ∩ {q : Plane | 0 < 9 - 3 * q 0 - 2 * q 1})) := rfl
  rw [this]
  exact (isOpen_lt continuous_const (by fun_prop)).inter ((isOpen_lt continuous_const (by fun_prop)).inter
    ((isOpen_lt continuous_const (by fun_prop)).inter (isOpen_lt continuous_const (by fun_prop))))

theorem convex_Z1 : Convex ℝ Z1 := by
  intro a ha b hb s t hs ht hst
  obtain ⟨a1, a2, a3⟩ := ha
  obtain ⟨b1, b2, b3⟩ := hb
  have ht' : t = 1 - s := by linarith
  subst ht'
  simp only [Z1, Set.mem_setOf_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  refine ⟨by nlinarith [mul_nonneg hs a1, mul_nonneg ht b1], by nlinarith [mul_nonneg hs a2, mul_nonneg ht b2],
    by nlinarith [mul_nonneg hs a3, mul_nonneg ht b3]⟩

theorem convex_Z2 : Convex ℝ Z2 := by
  intro a ha b hb s t hs ht hst
  obtain ⟨a1, a2, a3⟩ := ha
  obtain ⟨b1, b2, b3⟩ := hb
  have ht' : t = 1 - s := by linarith
  subst ht'
  simp only [Z2, Set.mem_setOf_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  refine ⟨by nlinarith [mul_nonneg hs a1, mul_nonneg ht b1], by nlinarith [mul_nonneg hs a2, mul_nonneg ht b2],
    by nlinarith [mul_nonneg hs a3, mul_nonneg ht b3]⟩

theorem convex_Dtri : Convex ℝ Dtri := by
  intro a ha b hb s t hs ht hst
  obtain ⟨a1, a2⟩ := ha
  obtain ⟨b1, b2⟩ := hb
  have ht' : t = 1 - s := by linarith
  subst ht'
  simp only [Dtri, Set.mem_setOf_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  refine ⟨by nlinarith [mul_nonneg hs a1, mul_nonneg ht b1], by nlinarith [mul_nonneg hs a2, mul_nonneg ht b2]⟩

theorem interior_of_open {O : Set Plane} (ho : IsOpen O) (h : O ⊆ Zd) {q : Plane} (hq : q ∈ O) : q ∈ interior Zd :=
  interior_maximal h ho hq

theorem O1_sub : O1 ⊆ Zd := fun _ hq => Or.inl ⟨hq.1.le, hq.2.1.le, hq.2.2.le⟩
theorem O2_sub : O2 ⊆ Zd := fun _ hq => Or.inr ⟨hq.1.le, hq.2.1.le, hq.2.2.le⟩
theorem OW_sub : OW ⊆ Zd := by
  intro q hq
  obtain ⟨h1, h2, h3, h4⟩ := hq
  by_cases hb : 2 * q 0 + q 1 ≤ 5
  · exact Or.inl ⟨h1.le, by linarith, h2.le⟩
  · push_neg at hb
    exact Or.inr ⟨h4.le, by linarith, h3.le⟩

/-- the two tiles. -/
noncomputable def T1 : Tri := mkTri 0 0 2 1 1 3 (by norm_num [det3])
noncomputable def T2 : Tri := mkTri 1 3 2 1 3 0 (by norm_num [det3])

theorem carrier_T1 : T1.carrier = Z1 := by
  apply Set.Subset.antisymm
  · apply convexHull_min _ convex_Z1
    rintro _ ⟨k, rfl⟩
    fin_cases k <;> simp [T1, mkTri_pts, Z1, mkPt_zero, mkPt_one] <;> norm_num
  · intro q hq
    have hD : 0 < det3 0 0 2 1 1 3 := by norm_num [det3]
    have := mem_carrier_of_dets hD (a := q 0) (b := q 1) (by simp [det3]; linarith [hq.1, hq.2.1, hq.2.2])
      (by simp [det3]; linarith [hq.1, hq.2.1, hq.2.2]) (by simp [det3]; linarith [hq.1, hq.2.1, hq.2.2])
    rw [mkPt_apply_eq q] at this
    exact this

theorem carrier_T2 : T2.carrier = Z2 := by
  apply Set.Subset.antisymm
  · apply convexHull_min _ convex_Z2
    rintro _ ⟨k, rfl⟩
    fin_cases k <;> simp [T2, mkTri_pts, Z2, mkPt_zero, mkPt_one] <;> norm_num
  · intro q hq
    have hD : 0 < det3 1 3 2 1 3 0 := by norm_num [det3]
    have := mem_carrier_of_dets hD (a := q 0) (b := q 1) (by simp [det3]; linarith [hq.1, hq.2.1, hq.2.2])
      (by simp [det3]; linarith [hq.1, hq.2.1, hq.2.2]) (by simp [det3]; linarith [hq.1, hq.2.1, hq.2.2])
    rw [mkPt_apply_eq q] at this
    exact this

theorem disjoint_Z12 : Disjoint (interior Z1) (interior Z2) := by
  rw [Set.disjoint_left]
  intro q h1 h2
  have q1 := interior_subset h1
  have q2 := interior_subset h2
  have hb : 5 - 2 * q 0 - q 1 = 0 := by linarith [q1.2.1, q2.2.1]
  apply not_interior_of_dir (mkPt 2 1) _ h1
  intro t ht hmem
  simp only [Z1, Set.mem_setOf_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkPt_zero, mkPt_one] at hmem
  linarith [hmem.2.1]

/-- the dissection of the dart into two triangles. -/
noncomputable def Dd : RegionDissection 2 where
  region := Zd
  tile := ![T1, T2]
  covers := by
    ext q
    simp [Fin.exists_fin_two, carrier_T1, carrier_T2, Zd]
  interiors_disjoint := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · show Disjoint (interior T1.carrier) (interior T2.carrier)
      rw [carrier_T1, carrier_T2]; exact disjoint_Z12
    · show Disjoint (interior T2.carrier) (interior T1.carrier)
      rw [carrier_T1, carrier_T2]; exact disjoint_Z12.symm
    · exact absurd rfl hij

noncomputable def Pd : Fin 4 → Plane := ![mkPt 0 0, mkPt 1 3, mkPt 3 0, mkPt 2 1]
noncomputable def Qd : Fin 4 → Plane := ![mkPt 1 3, mkPt 3 0, mkPt 2 1, mkPt 0 0]

theorem segment_sub_Zd (i : Fin 4) : segment ℝ (Pd i) (Qd i) ⊆ Zd := by
  have hZ1 : ∀ p q : Plane, p ∈ Z1 → q ∈ Z1 → segment ℝ p q ⊆ Zd :=
    fun p q hp hq => (convex_Z1.segment_subset hp hq).trans Set.subset_union_left
  have hZ2 : ∀ p q : Plane, p ∈ Z2 → q ∈ Z2 → segment ℝ p q ⊆ Zd :=
    fun p q hp hq => (convex_Z2.segment_subset hp hq).trans Set.subset_union_right
  fin_cases i
  · exact hZ1 _ _ (by simp [Pd, Z1, mkPt_zero, mkPt_one] <;> norm_num) (by simp [Qd, Z1, mkPt_zero, mkPt_one] <;> norm_num)
  · exact hZ2 _ _ (by simp [Pd, Z2, mkPt_zero, mkPt_one] <;> norm_num) (by simp [Qd, Z2, mkPt_zero, mkPt_one] <;> norm_num)
  · exact hZ2 _ _ (by simp [Pd, Z2, mkPt_zero, mkPt_one] <;> norm_num) (by simp [Qd, Z2, mkPt_zero, mkPt_one] <;> norm_num)
  · exact hZ1 _ _ (by simp [Pd, Z1, mkPt_zero, mkPt_one] <;> norm_num) (by simp [Qd, Z1, mkPt_zero, mkPt_one] <;> norm_num)

theorem edgeData_Zd : EdgeData Zd Pd Qd := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i h
    have h0 := congrArg (fun q : Plane => q 0) h
    have h1 := congrArg (fun q : Plane => q 1) h
    fin_cases i <;> simp [Pd, Qd, mkPt_zero, mkPt_one] at h0 h1 <;> norm_num at h0 h1
  · intro i q hq
    obtain ⟨s, hs0, hs1, e0, e1⟩ := seg_coords hq
    have hqZ : q ∈ Zd := segment_sub_Zd i hq
    refine ⟨subset_closure hqZ, ?_⟩
    fin_cases i <;> simp [Pd, Qd, mkPt_zero, mkPt_one] at e0 e1
    · apply not_interior_of_dir (mkPt (-1) 1)
      intro t ht hmem
      simp only [Zd, Z1, Z2, Set.mem_union, Set.mem_setOf_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        mkPt_zero, mkPt_one] at hmem
      rcases hmem with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> linarith
    · apply not_interior_of_dir (mkPt 3 2)
      intro t ht hmem
      simp only [Zd, Z1, Z2, Set.mem_union, Set.mem_setOf_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        mkPt_zero, mkPt_one] at hmem
      rcases hmem with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> linarith
    · apply not_interior_of_dir (mkPt (-1) (-1))
      intro t ht hmem
      simp only [Zd, Z1, Z2, Set.mem_union, Set.mem_setOf_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        mkPt_zero, mkPt_one] at hmem
      rcases hmem with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> linarith
    · apply not_interior_of_dir (mkPt 0 (-1))
      intro t ht hmem
      simp only [Zd, Z1, Z2, Set.mem_union, Set.mem_setOf_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        mkPt_zero, mkPt_one] at hmem
      rcases hmem with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> linarith
  · intro q hq
    have hqZ : q ∈ Zd := by
      have := hq.1
      rwa [isClosed_Zd.closure_eq] at this
    have hnot : q ∉ interior Zd := hq.2
    rcases hqZ with h | h
    · obtain ⟨ha, hb, hc⟩ := h
      by_cases ha0 : 3 * q 0 - q 1 = 0
      · refine Set.mem_iUnion.2 ⟨0, mem_segment_of_param (s := q 0) ?_ ?_ ?_ ?_⟩ <;>
          simp [Pd, Qd, mkPt_zero, mkPt_one] <;> linarith
      by_cases hc0 : 2 * q 1 - q 0 = 0
      · refine Set.mem_iUnion.2 ⟨3, mem_segment_of_param (s := 1 - q 1) ?_ ?_ ?_ ?_⟩ <;>
          simp [Pd, Qd, mkPt_zero, mkPt_one] <;> linarith
      have ha' : 0 < 3 * q 0 - q 1 := lt_of_le_of_ne ha (Ne.symm ha0)
      have hc' : 0 < 2 * q 1 - q 0 := lt_of_le_of_ne hc (Ne.symm hc0)
      by_cases hb0 : 5 - 2 * q 0 - q 1 = 0
      · exact absurd (interior_of_open isOpen_OW OW_sub ⟨ha', hc', by linarith, by linarith⟩) hnot
      · have hb' : 0 < 5 - 2 * q 0 - q 1 := lt_of_le_of_ne hb (Ne.symm hb0)
        exact absurd (interior_of_open isOpen_O1 O1_sub ⟨ha', hb', hc'⟩) hnot
    · obtain ⟨ha, hb, hc⟩ := h
      by_cases ha0 : 9 - 3 * q 0 - 2 * q 1 = 0
      · refine Set.mem_iUnion.2 ⟨1, mem_segment_of_param (s := (q 0 - 1) / 2) ?_ ?_ ?_ ?_⟩ <;>
          simp [Pd, Qd, mkPt_zero, mkPt_one] <;> linarith
      by_cases hc0 : q 0 + q 1 - 3 = 0
      · refine Set.mem_iUnion.2 ⟨2, mem_segment_of_param (s := q 1) ?_ ?_ ?_ ?_⟩ <;>
          simp [Pd, Qd, mkPt_zero, mkPt_one] <;> linarith
      have ha' : 0 < 9 - 3 * q 0 - 2 * q 1 := lt_of_le_of_ne ha (Ne.symm ha0)
      have hc' : 0 < q 0 + q 1 - 3 := lt_of_le_of_ne hc (Ne.symm hc0)
      by_cases hb0 : 2 * q 0 + q 1 - 5 = 0
      · exact absurd (interior_of_open isOpen_OW OW_sub ⟨by linarith, by linarith, hc', ha'⟩) hnot
      · have hb' : 0 < 2 * q 0 + q 1 - 5 := lt_of_le_of_ne hb (Ne.symm hb0)
        exact absurd (interior_of_open isOpen_O2 O2_sub ⟨ha', hb', hc'⟩) hnot
  · intro i j z hij hi hj
    obtain ⟨s, hs0, hs1, e0, e1⟩ := seg_coords hi
    obtain ⟨u, hu0, hu1, f0, f1⟩ := seg_coords hj
    fin_cases i <;> fin_cases j <;> simp [Pd, Qd, mkPt_zero, mkPt_one] at e0 e1 f0 f1 hij <;>
      first
      | exact Or.inl (plane_ext (by simp [Pd]; linarith) (by simp [Pd]; linarith))
      | exact Or.inr (plane_ext (by simp [Qd]; linarith) (by simp [Qd]; linarith))
      | (exfalso; linarith)

theorem coord_lt {V q : Plane} {ε : ℝ} (h : q ∈ Metric.ball V ε) : |q 0 - V 0| < ε ∧ |q 1 - V 1| < ε := by
  rw [Metric.mem_ball, dist_eq_norm] at h
  have h0 := PiLp.norm_apply_le (q - V) 0
  have h1 := PiLp.norm_apply_le (q - V) 1
  simp only [PiLp.sub_apply, Real.norm_eq_abs] at h0 h1
  exact ⟨lt_of_le_of_lt h0 h, lt_of_le_of_lt h1 h⟩

theorem vertOK_far' {Z : Set Plane} {V : Plane} (h : V 0 ≠ 1) : VertOK Z 1 V := fun h' => absurd h' h

/-- the peak vertex `B = (1,3)` on the line `x = 1`: (CV) and (VS) are the real clauses. -/
theorem vertOK_peak : VertOK Zd 1 (mkPt 1 3) := by
  intro _
  refine ⟨⟨1 / 2, by norm_num, ?_⟩, ?_⟩
  · have heq : Zd ∩ Metric.ball (mkPt 1 3) (1 / 2) = Dtri ∩ Metric.ball (mkPt 1 3) (1 / 2) := by
      ext q
      constructor
      · rintro ⟨hz, hb⟩
        refine ⟨?_, hb⟩
        rcases hz with ⟨a, b, c⟩ | ⟨a, b, c⟩ <;> exact ⟨by linarith, by linarith⟩
      · rintro ⟨⟨a, b⟩, hb⟩
        refine ⟨?_, hb⟩
        obtain ⟨c0, c1⟩ := coord_lt hb
        simp only [mkPt_zero, mkPt_one] at c0 c1
        obtain ⟨c00, c01⟩ := abs_lt.1 c0
        obtain ⟨c10, c11⟩ := abs_lt.1 c1
        by_cases h : 2 * q 0 + q 1 ≤ 5
        · exact Or.inl ⟨a, by linarith, by linarith⟩
        · push_neg at h
          exact Or.inr ⟨b, by linarith, by linarith⟩
    rw [heq]
    exact convex_Dtri.inter (convex_ball _ _)
  · intro y1 y2 h1 h2
    simp only [mkPt_one] at h1 h2
    have hm : max y1 2 < 3 := max_lt h1 (by norm_num)
    have hm1 : y1 ≤ max y1 2 := le_max_left _ _
    have hm2 : 2 ≤ max y1 2 := le_max_right _ _
    refine ⟨(max y1 2 + 3) / 2, by linarith, by linarith, interior_of_open isOpen_OW OW_sub ?_⟩
    simp only [OW, Set.mem_setOf_eq, mkPt_zero, mkPt_one]
    refine ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem vertOK_Zd : ∀ i : Fin 4, VertOK Zd 1 (Pd i) ∧ VertOK Zd 1 (Qd i) := by
  intro i
  fin_cases i
  · exact ⟨vertOK_far' (by simp [Pd, mkPt_zero]), vertOK_peak⟩
  · exact ⟨vertOK_peak, vertOK_far' (by simp [Qd, mkPt_zero])⟩
  · exact ⟨vertOK_far' (by simp [Pd, mkPt_zero]), vertOK_far' (by simp [Qd, mkPt_zero])⟩
  · exact ⟨vertOK_far' (by simp [Pd, mkPt_zero]), vertOK_far' (by simp [Qd, mkPt_zero])⟩

/-- **Witness.** All hypotheses of `lemma3_nc_print` hold for the dissection `Dd` of the non-convex dart (reflex vertex `R = (2,1)`) and `x1 = 1`;
the conclusion is obtained from the theorem. -/
theorem witness_dart_balance : Balance ⊤ (absc Dd) 1 := by
  have hx1 : (1 : ℝ) ∈ absc Dd := by
    have := mem_absc Dd 0 2
    simpa [Dd, T1, mkTri_pts, mkPt_zero] using this
  have hlo : ∃ y ∈ absc Dd, y < 1 := by
    refine ⟨0, ?_, one_pos⟩
    have := mem_absc Dd 0 0
    simpa [Dd, T1, mkTri_pts, mkPt_zero] using this
  have hhi : ∃ z ∈ absc Dd, 1 < z := by
    refine ⟨2, ?_, by norm_num⟩
    have := mem_absc Dd 0 1
    simpa [Dd, T1, mkTri_pts, mkPt_zero] using this
  exact lemma3_nc_print Dd (P := Pd) (Q := Qd) edgeData_Zd ⊤ (fun _ _ _ _ => Subfield.mem_top _) vertOK_Zd hx1 hlo hhi

/-- the dart is genuinely non-convex at `R = (2,1)`: (CV) fails there for every radius. -/
theorem R_not_convex (ε : ℝ) (hε : 0 < ε) : ¬ Convex ℝ (Zd ∩ Metric.ball (mkPt 2 1) ε) := by
  intro hc
  set δ : ℝ := min (ε / 4) (1 / 2) with hδ
  have hδ0 : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδe : δ ≤ ε / 4 := min_le_left _ _
  have hδ1 : δ ≤ 1 / 2 := min_le_right _ _
  have h1 : mkPt (2 - 2 * δ) (1 - δ) ∈ Zd ∩ Metric.ball (mkPt 2 1) ε := by
    refine ⟨Or.inl ?_, ?_⟩
    · simp only [Z1, Set.mem_setOf_eq, mkPt_zero, mkPt_one]
      refine ⟨by linarith, by linarith, by linarith⟩
    · rw [Metric.mem_ball]
      have := dist_mkPt_le (2 - 2 * δ) (1 - δ) 2 1
      have e1 : |2 - 2 * δ - 2| ≤ 2 * δ := abs_le.2 ⟨by linarith, by linarith⟩
      have e2 : |1 - δ - 1| ≤ δ := abs_le.2 ⟨by linarith, by linarith⟩
      linarith
  have h2 : mkPt (2 + δ) (1 - δ) ∈ Zd ∩ Metric.ball (mkPt 2 1) ε := by
    refine ⟨Or.inr ?_, ?_⟩
    · simp only [Z2, Set.mem_setOf_eq, mkPt_zero, mkPt_one]
      refine ⟨by linarith, by linarith, by linarith⟩
    · rw [Metric.mem_ball]
      have := dist_mkPt_le (2 + δ) (1 - δ) 2 1
      have e1 : |2 + δ - 2| ≤ δ := abs_le.2 ⟨by linarith, by linarith⟩
      have e2 : |1 - δ - 1| ≤ δ := abs_le.2 ⟨by linarith, by linarith⟩
      linarith
  have hm := hc h1 h2 (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hmem := hm.1
  simp only [Zd, Z1, Z2, Set.mem_union, Set.mem_setOf_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    mkPt_zero, mkPt_one] at hmem
  rcases hmem with ⟨_, _, h3⟩ | ⟨_, _, h3⟩ <;> linarith

theorem vertOK_R_fails : ¬ VertOK Zd 2 (mkPt 2 1) := by
  intro h
  obtain ⟨⟨ε, hε, hc⟩, _⟩ := h (by simp)
  exact R_not_convex ε hε hc

/-- Bundle: the dart is non-convex at `R` (so the print excludes the line `x = 2`), and the printed Lemma 3 applies to it on the line `x = 1`. -/
theorem witness_reflex : (∀ ε : ℝ, 0 < ε → ¬ Convex ℝ (Zd ∩ Metric.ball (mkPt 2 1) ε)) ∧ ¬ VertOK Zd 2 (mkPt 2 1) ∧
    Balance ⊤ (absc Dd) 1 :=
  ⟨R_not_convex, vertOK_R_fails, witness_dart_balance⟩

end Erdos634.Draft.Wk23Lemma3NCWit

#print axioms Erdos634.Draft.Wk23Lemma3NCWit.edgeData_Zd
#print axioms Erdos634.Draft.Wk23Lemma3NCWit.vertOK_Zd
#print axioms Erdos634.Draft.Wk23Lemma3NCWit.witness_dart_balance
#print axioms Erdos634.Draft.Wk23Lemma3NCWit.R_not_convex
#print axioms Erdos634.Draft.Wk23Lemma3NCWit.witness_reflex
