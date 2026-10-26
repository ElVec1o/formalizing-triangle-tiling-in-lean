import Erdos634.CertCoord
import Erdos634.CertGeom
import Erdos634.ConvexCover
import Erdos634.AreaDet

/-!
# L95C GenKit: a coordinate certificate kit over the REAL plane (Stage C, 2026-10-26)

NOTE / UNAUDITED.  Credit: Laczkovich (Discrete Math. 140 (1995) 79-94), Beeson (arXiv 1206.2229), Beeson-Zhang, Zhang, Roșu,
Paliy, Herdt, Mihaletzky.  Formalization debt (Beeson's request 2026-10-26: the lines of the printed figures meet where the
diagrams show, for ALL angles), not progress on the /goal outcomes.

The kit packages the project's existing certificate layer (`CertCoord.mkTri`, `CertGeom`, `AreaDet`, `ConvexCover`) for points given
by REAL coordinates `P2 = R x R`:
* `D3 p q r` = twice the signed area (`det3`); `tri p q r h` is the `Tri` with vertices `p q r` when `0 < D3 p q r`;
* `InTri p q r x` : the three vertex determinants of `x` are `>= 0` (the point is in the closed triangle);
* `tri_subset` : a triangle whose three vertices are in a positively oriented triangle lies in it;
* `disj_of_sep` : an edge line `p q` with the three vertices of one triangle on one closed side and the three of another on the other
  closed side makes the INTERIORS (Mathlib `interior` of the carrier = convex hull) disjoint;
* `cover_union` : containment in a convex set `K = union of triangles with disjoint interiors`, pairwise disjoint interiors and the
  determinant identity `sum |det pieces| = sum |det target triangles|` give `union of pieces = K`.  (With one target triangle this is
  `ConvexCover.covers_of_volume`; the general form is the same measure argument.)

The notion of "interior" is Mathlib's `interior (convexHull R (range pts))`, the notion `Dissection`/`CongruentDissection` use.
-/

namespace Erdos634.L95C.Gen

open Erdos634.Geometry Erdos634.CertCoord Erdos634.CertGeom Erdos634.AreaDet MeasureTheory

abbrev P2 := ℝ × ℝ

/-- Twice the signed area of the triangle `p q r`. -/
def D3 (p q r : P2) : ℝ := det3 p.1 p.2 q.1 q.2 r.1 r.2

/-- The plane point of a coordinate pair. -/
noncomputable def pt (p : P2) : Plane := mkPt p.1 p.2

/-- The `Tri` with vertices `p q r` (positively oriented). -/
noncomputable def tri (p q r : P2) (h : 0 < D3 p q r) : Tri := mkTri p.1 p.2 q.1 q.2 r.1 r.2 h.ne'

/-- `x` is in the closed triangle `p q r` (all three vertex determinants `>= 0`). -/
def InTri (p q r x : P2) : Prop := 0 ≤ D3 x q r ∧ 0 ≤ D3 p x r ∧ 0 ≤ D3 p q x

theorem pt_mem_tri {p q r x : P2} (h : 0 < D3 p q r) (hx : InTri p q r x) :
    pt x ∈ (tri p q r h).carrier :=
  mem_carrier_of_dets h hx.1 hx.2.1 hx.2.2

theorem tri_pts0 (p q r : P2) (h : 0 < D3 p q r) : (tri p q r h).pts 0 = pt p := rfl
theorem tri_pts1 (p q r : P2) (h : 0 < D3 p q r) : (tri p q r h).pts 1 = pt q := rfl
theorem tri_pts2 (p q r : P2) (h : 0 < D3 p q r) : (tri p q r h).pts 2 = pt r := rfl

theorem detTri_tri (p q r : P2) (h : 0 < D3 p q r) : detTri (tri p q r h) = D3 p q r :=
  detTri_mkTri _ _ _ _ _ _ h.ne'

/-- A triangle with its three vertices in the closed triangle `p q r` lies in it. -/
theorem tri_subset {a b c p q r : P2} (ha : 0 < D3 a b c) (hT : 0 < D3 p q r)
    (h1 : InTri p q r a) (h2 : InTri p q r b) (h3 : InTri p q r c) :
    (tri a b c ha).carrier ⊆ (tri p q r hT).carrier := by
  apply carrier_subset_of_pts_mem
  intro k
  fin_cases k
  · exact pt_mem_tri hT h1
  · exact pt_mem_tri hT h2
  · exact pt_mem_tri hT h3

/-- A triangle with its three vertices in a convex set lies in it. -/
theorem tri_subset_convex {a b c : P2} (ha : 0 < D3 a b c) {K : Set Plane} (hK : Convex ℝ K)
    (h1 : pt a ∈ K) (h2 : pt b ∈ K) (h3 : pt c ∈ K) : (tri a b c ha).carrier ⊆ K := by
  apply convexHull_min _ hK
  rintro _ ⟨k, rfl⟩
  fin_cases k
  · exact h1
  · exact h2
  · exact h3

/-- **Separation by an edge line.**  `D3 p q v <= 0` at the three vertices of one triangle and `>= 0` at the three of the other
(`D3 p q r != 0` for some `r` says `p != q`) make the interiors disjoint. -/
theorem disj_of_sep {a b c a' b' c' p q r : P2} (ha : 0 < D3 a b c) (ha' : 0 < D3 a' b' c')
    (hpq : D3 p q r ≠ 0)
    (h1 : D3 p q a ≤ 0) (h2 : D3 p q b ≤ 0) (h3 : D3 p q c ≤ 0)
    (g1 : 0 ≤ D3 p q a') (g2 : 0 ≤ D3 p q b') (g3 : 0 ≤ D3 p q c') :
    Disjoint (interior (tri a b c ha).carrier) (interior (tri a' b' c' ha').carrier) := by
  have hne : p.1 ≠ q.1 ∨ p.2 ≠ q.2 := by
    by_contra hcon
    rw [not_or, not_not, not_not] at hcon
    apply hpq
    simp only [D3, det3, hcon.1, hcon.2]
    ring
  have hf : ∀ v : P2, lineFun p.1 p.2 q.1 q.2 (pt v) = D3 p q v := by
    intro v
    simp only [lineFun_apply, pt, D3, det3, mkPt_zero, mkPt_one]
  refine interiors_disjoint_of_separating (lineFun p.1 p.2 q.1 q.2) (lineFun_linear_ne_zero hne) 0 ?_ ?_
  · apply le_of_forall_pts_le
    intro k
    fin_cases k
    · show lineFun _ _ _ _ (pt a) ≤ 0
      rw [hf]; exact h1
    · show lineFun _ _ _ _ (pt b) ≤ 0
      rw [hf]; exact h2
    · show lineFun _ _ _ _ (pt c) ≤ 0
      rw [hf]; exact h3
  · intro x hx
    have key : ∀ k, 0 ≤ lineFun p.1 p.2 q.1 q.2 ((tri a' b' c' ha').pts k) := by
      intro k
      fin_cases k
      · show 0 ≤ lineFun _ _ _ _ (pt a')
        rw [hf]; exact g1
      · show 0 ≤ lineFun _ _ _ _ (pt b')
        rw [hf]; exact g2
      · show 0 ≤ lineFun _ _ _ _ (pt c')
        rw [hf]; exact g3
    -- negate the functional to reuse `le_of_forall_pts_le`
    have hn : ∀ y, (-(lineFun p.1 p.2 q.1 q.2)) y = -(lineFun p.1 p.2 q.1 q.2 y) := fun y => rfl
    have hneg := le_of_forall_pts_le (t := tri a' b' c' ha') (-(lineFun p.1 p.2 q.1 q.2)) (c := 0) (by
      intro k
      have := key k
      rw [hn]
      linarith) x hx
    rw [hn] at hneg
    linarith

/-- **Covering by a union of triangles with disjoint interiors, from containment, disjointness and the determinant identity.** -/
theorem cover_union {M N : ℕ} (K : Set Plane) (T : Fin M → Tri) (hK : K = ⋃ j, (T j).carrier)
    (hTd : Pairwise fun i j => Disjoint (interior (T i).carrier) (interior (T j).carrier))
    (t : Fin N → Tri) (hsub : ∀ i, (t i).carrier ⊆ K)
    (hd : Pairwise fun i j => Disjoint (interior (t i).carrier) (interior (t j).carrier))
    (hdet : ∑ i, |detTri (t i)| = ∑ j, |detTri (T j)|) :
    (⋃ i, (t i).carrier) = K := by
  classical
  set U : Set Plane := ⋃ i, (t i).carrier with hUdef
  have hUsub : U ⊆ K := Set.iUnion_subset hsub
  have hKvol : volume K = ∑ j, volume (T j).carrier := by
    rw [hK]; exact Erdos634.ConvexCover.volume_iUnion_eq_sum T hTd
  have hUvol : volume U = volume K := by
    rw [hUdef, Erdos634.ConvexCover.volume_iUnion_eq_sum t hd, hKvol]
    simp only [volume_eq_det_mul]
    rw [← Finset.sum_mul, ← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg (fun i _ => abs_nonneg _),
      ← ENNReal.ofReal_sum_of_nonneg (fun i _ => abs_nonneg _), hdet]
  have hUclosed : IsClosed U := isClosed_iUnion_of_finite fun i => (t i).isCompact.isClosed
  have hKclosed : IsClosed K := by
    rw [hK]; exact isClosed_iUnion_of_finite fun i => (T i).isCompact.isClosed
  refine Set.Subset.antisymm hUsub ?_
  by_contra hcon
  obtain ⟨x, hxK, hxU⟩ : ∃ x, x ∈ K ∧ x ∉ U := by
    by_contra hall
    push Not at hall
    exact hcon fun x hx => hall x hx
  have hVopen : IsOpen (Uᶜ) := hUclosed.isOpen_compl
  have hxcl : x ∈ closure (interior K) := by
    rw [hK] at hxK
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hxK
    have hconv : Convex ℝ (T j).carrier := by
      rw [Erdos634.Geometry.Tri.carrier]; exact convex_convexHull ℝ _
    have h1 : x ∈ closure (interior (T j).carrier) := by
      rw [hconv.closure_interior_eq_closure_of_nonempty_interior (T j).interior_nonempty,
        (T j).isCompact.isClosed.closure_eq]
      exact hj
    refine closure_mono (interior_mono ?_) h1
    rw [hK]; exact Set.subset_iUnion (fun j => (T j).carrier) j
  obtain ⟨y, hyV, hyI⟩ : ∃ y, y ∈ Uᶜ ∧ y ∈ interior K :=
    mem_closure_iff.mp hxcl (Uᶜ) hVopen hxU
  set W : Set Plane := Uᶜ ∩ interior K with hWdef
  have hWopen : IsOpen W := hVopen.inter isOpen_interior
  have hWne : W.Nonempty := ⟨y, hyV, hyI⟩
  have hWpos : 0 < volume W := hWopen.measure_pos volume hWne
  have hWsub : W ⊆ K := fun z hz => interior_subset hz.2
  have hWdisj : Disjoint U W := Set.disjoint_right.mpr fun z hz => hz.1
  have hsum : volume U + volume W ≤ volume K := by
    have hunion : volume (U ∪ W) = volume U + volume W :=
      measure_union₀ hWopen.measurableSet.nullMeasurableSet hWdisj.aedisjoint
    rw [← hunion]
    exact measure_mono (Set.union_subset hUsub hWsub)
  rw [hUvol] at hsum
  have hfin : volume K ≠ ⊤ := by
    rw [hKvol]
    exact ENNReal.sum_ne_top.mpr fun j _ => (T j).volume_ne_top
  have : volume K + 0 < volume K + volume W := ENNReal.add_lt_add_left hfin hWpos
  simp only [add_zero] at this
  exact absurd hsum (not_le.mpr this)

theorem pairwise_of_lt {N : ℕ} (S : Fin N → Set Plane)
    (h : ∀ i j : Fin N, i < j → Disjoint (interior (S i)) (interior (S j))) :
    Pairwise fun i j => Disjoint (interior (S i)) (interior (S j)) := by
  intro i j hij
  rcases lt_or_gt_of_ne hij with h1 | h1
  · exact h i j h1
  · exact (h j i h1).symm

/-- Squared distance of two coordinate points. -/
def dsq (p q : P2) : ℝ := (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2

/-- **Shape of a triangle by squared sides.**  `SimTo a b g A B C` says the squared sides `|BC|^2 : |CA|^2 : |AB|^2` are
proportional to `a : b : g` (with `a > 0`, non-degenerate): by SSS the triangle is a scaled copy of the triangle whose
squared sides are `a, b, g`; with `a = sin^2 alpha` etc. (law of sines) the angles at `A, B, C` are `alpha, beta, gamma`. -/
def SimTo (a b g : ℝ) (A B C : P2) : Prop :=
  0 < a ∧ 0 < dsq B C ∧ dsq B C * b = dsq C A * a ∧ dsq B C * g = dsq A B * a

theorem SimTo.congr {a b g a' b' g' : ℝ} {A B C : P2} (ha : a = a') (hb : b = b') (hg : g = g') (h : SimTo a b g A B C) :
    SimTo a' b' g' A B C := by
  subst ha hb hg; exact h

/-! ## Convex quadrilaterals as a union of two triangles -/

/-- The coordinate pair of a plane point. -/
def xy (x : Plane) : P2 := (x 0, x 1)

theorem xy_pt (v : P2) : xy (pt v) = v := by
  simp [xy, pt, mkPt_zero, mkPt_one]

theorem pt_xy (x : Plane) : pt (xy x) = x := by
  ext i
  fin_cases i <;> simp [pt, xy, mkPt_zero, mkPt_one]

/-- The closed convex quadrilateral `A B C D` (counterclockwise) as the intersection of its four edge half-planes. -/
def QuadSet (A B C D : P2) : Set Plane :=
  {x | 0 ≤ D3 A B (xy x) ∧ 0 ≤ D3 B C (xy x) ∧ 0 ≤ D3 C D (xy x) ∧ 0 ≤ D3 D A (xy x)}

theorem convex_halfplane (p q : P2) : Convex ℝ {x : Plane | 0 ≤ D3 p q (xy x)} := by
  have : {x : Plane | 0 ≤ D3 p q (xy x)} = (lineFun p.1 p.2 q.1 q.2) ⁻¹' Set.Ici 0 := by
    ext x; simp [lineFun_apply, D3, det3, xy]
  rw [this]; exact (convex_Ici (0 : ℝ)).affine_preimage _

theorem quad_convex (A B C D : P2) : Convex ℝ (QuadSet A B C D) := by
  have : QuadSet A B C D = {x : Plane | 0 ≤ D3 A B (xy x)} ∩ {x | 0 ≤ D3 B C (xy x)} ∩ {x | 0 ≤ D3 C D (xy x)} ∩
      {x | 0 ≤ D3 D A (xy x)} := by
    ext x; simp [QuadSet, and_assoc]
  rw [this]
  exact (((convex_halfplane A B).inter (convex_halfplane B C)).inter (convex_halfplane C D)).inter (convex_halfplane D A)

theorem pt_mem_quad {A B C D v : P2} (h1 : 0 ≤ D3 A B v) (h2 : 0 ≤ D3 B C v) (h3 : 0 ≤ D3 C D v) (h4 : 0 ≤ D3 D A v) :
    pt v ∈ QuadSet A B C D := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simpa [xy_pt]

/-- **A convex quadrilateral is the union of the triangles `A B C` and `A C D`.** -/
theorem quad_eq_union {A B C D : P2} (h1 : 0 < D3 A B C) (h2 : 0 < D3 A C D) (hB : 0 ≤ D3 A B D) (hC : 0 ≤ D3 B C D) :
    QuadSet A B C D = (tri A B C h1).carrier ∪ (tri A C D h2).carrier := by
  apply Set.Subset.antisymm
  · intro x hx
    obtain ⟨a1, a2, a3, a4⟩ := hx
    rw [← pt_xy x]
    by_cases hle : D3 A C (xy x) ≤ 0
    · left
      apply pt_mem_tri h1
      refine ⟨?_, ?_, a1⟩
      · simp only [D3, det3] at a2 ⊢; linarith
      · simp only [D3, det3] at hle ⊢; linarith
    · right
      push Not at hle
      apply pt_mem_tri h2
      refine ⟨?_, ?_, hle.le⟩
      · simp only [D3, det3] at a3 ⊢; linarith
      · simp only [D3, det3] at a4 ⊢; linarith
  · intro x hx
    have vA : pt A ∈ QuadSet A B C D := pt_mem_quad (by simp [D3, det3]) (by simp only [D3, det3] at h1 ⊢; linarith)
      (by simp only [D3, det3] at h2 ⊢; linarith) (by simp [D3, det3])
    have vB : pt B ∈ QuadSet A B C D := pt_mem_quad (by simp [D3, det3]) (by simp [D3, det3])
      (by simp only [D3, det3] at hC ⊢; linarith) (by simp only [D3, det3] at hB ⊢; linarith)
    have vC : pt C ∈ QuadSet A B C D := pt_mem_quad h1.le (by simp [D3, det3]) (by simp [D3, det3])
      (by simp only [D3, det3] at h2 ⊢; linarith)
    have vD : pt D ∈ QuadSet A B C D := pt_mem_quad hB hC (by simp [D3, det3]) (by simp [D3, det3])
    rcases hx with hx | hx
    · exact tri_subset_convex h1 (quad_convex A B C D) vA vB vC hx
    · exact tri_subset_convex h2 (quad_convex A B C D) vA vC vD hx

/-- The two triangles of the split have disjoint interiors. -/
theorem quad_tris_disj {A B C D : P2} (h1 : 0 < D3 A B C) (h2 : 0 < D3 A C D) :
    Disjoint (interior (tri A B C h1).carrier) (interior (tri A C D h2).carrier) :=
  disj_of_sep h1 h2 (r := D) (p := A) (q := C) (by simp only [D3, det3] at h2 ⊢; exact h2.ne')
    (by simp [D3, det3]) (by simp only [D3, det3] at h1 ⊢; linarith) (by simp [D3, det3])
    (by simp [D3, det3]) (by simp [D3, det3]) (by simp only [D3, det3] at h2 ⊢; linarith)

/-! ## Interior points and failure of disjointness -/

theorem carrier_tri (p q r : P2) (h : 0 < D3 p q r) :
    (tri p q r h).carrier = convexHull ℝ {pt p, pt q, pt r} := by
  show convexHull ℝ (Set.range (tri p q r h).pts) = _
  congr 1
  ext x
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨k, rfl⟩
    fin_cases k
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩

theorem continuous_D3_xy_1 (p q : P2) : Continuous fun z : Plane => D3 (xy z) p q := by
  simp only [D3, det3, xy]; fun_prop

theorem continuous_D3_xy_2 (p q : P2) : Continuous fun z : Plane => D3 p (xy z) q := by
  simp only [D3, det3, xy]; fun_prop

theorem continuous_D3_xy_3 (p q : P2) : Continuous fun z : Plane => D3 p q (xy z) := by
  simp only [D3, det3, xy]; fun_prop

theorem pt_mem_interior_tri {p q r x : P2} (h : 0 < D3 p q r) (h0 : 0 < D3 x q r) (h1 : 0 < D3 p x r) (h2 : 0 < D3 p q x) :
    pt x ∈ interior (tri p q r h).carrier := by
  set U : Set Plane := {z | 0 < D3 (xy z) q r} ∩ {z | 0 < D3 p (xy z) r} ∩ {z | 0 < D3 p q (xy z)} with hU
  have hopen : IsOpen U :=
    ((isOpen_lt continuous_const (continuous_D3_xy_1 q r)).inter (isOpen_lt continuous_const (continuous_D3_xy_2 p r))).inter
      (isOpen_lt continuous_const (continuous_D3_xy_3 p q))
  have hsub : U ⊆ (tri p q r h).carrier := by
    intro z hz
    rw [← pt_xy z]
    exact pt_mem_tri h ⟨hz.1.1.le, hz.1.2.le, hz.2.le⟩
  have := interior_maximal hsub hopen
  exact this ⟨⟨by simpa [xy_pt] using h0, by simpa [xy_pt] using h1⟩, by simpa [xy_pt] using h2⟩

theorem pt_mem_interior_quad {A B C D x : P2} (h1 : 0 < D3 A B x) (h2 : 0 < D3 B C x) (h3 : 0 < D3 C D x) (h4 : 0 < D3 D A x) :
    pt x ∈ interior (QuadSet A B C D) := by
  set U : Set Plane := {z | 0 < D3 A B (xy z)} ∩ {z | 0 < D3 B C (xy z)} ∩ {z | 0 < D3 C D (xy z)} ∩ {z | 0 < D3 D A (xy z)} with hU
  have hopen : IsOpen U :=
    (((isOpen_lt continuous_const (continuous_D3_xy_3 A B)).inter (isOpen_lt continuous_const (continuous_D3_xy_3 B C))).inter
      (isOpen_lt continuous_const (continuous_D3_xy_3 C D))).inter (isOpen_lt continuous_const (continuous_D3_xy_3 D A))
  have hsub : U ⊆ QuadSet A B C D := fun z hz => ⟨hz.1.1.1.le, hz.1.1.2.le, hz.1.2.le, hz.2.le⟩
  have := interior_maximal hsub hopen
  exact this ⟨⟨⟨by simpa [xy_pt] using h1, by simpa [xy_pt] using h2⟩, by simpa [xy_pt] using h3⟩, by simpa [xy_pt] using h4⟩

theorem quad_subset_hull {A B C D : P2} (h1 : 0 < D3 A B C) (h2 : 0 < D3 A C D) (hB : 0 ≤ D3 A B D) (hC : 0 ≤ D3 B C D) :
    QuadSet A B C D ⊆ convexHull ℝ {pt A, pt B, pt C, pt D} := by
  rw [quad_eq_union h1 h2 hB hC, carrier_tri, carrier_tri]
  apply Set.union_subset
  · apply convexHull_mono
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
    tauto
  · apply convexHull_mono
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
    tauto

/-- **Failure of disjointness**: a point strictly inside both a convex quadrilateral (counterclockwise `A B C D`) and a triangle
(counterclockwise `p q r`) shows that the interiors of their convex hulls meet. -/
theorem not_disjoint_quad_tri {A B C D p q r x : P2} (h1 : 0 < D3 A B C) (h2 : 0 < D3 A C D) (hB : 0 ≤ D3 A B D) (hC : 0 ≤ D3 B C D)
    (ht : 0 < D3 p q r)
    (k1 : 0 < D3 A B x) (k2 : 0 < D3 B C x) (k3 : 0 < D3 C D x) (k4 : 0 < D3 D A x)
    (m0 : 0 < D3 x q r) (m1 : 0 < D3 p x r) (m2 : 0 < D3 p q x) :
    ¬ Disjoint (interior (convexHull ℝ {pt A, pt B, pt C, pt D})) (interior (convexHull ℝ {pt p, pt q, pt r})) := by
  intro hd
  have hx1 : pt x ∈ interior (convexHull ℝ {pt A, pt B, pt C, pt D}) :=
    interior_mono (quad_subset_hull h1 h2 hB hC) (pt_mem_interior_quad k1 k2 k3 k4)
  have hx2 : pt x ∈ interior (convexHull ℝ {pt p, pt q, pt r}) := by
    rw [← carrier_tri p q r ht]; exact pt_mem_interior_tri ht m0 m1 m2
  exact (Set.disjoint_left.mp hd) hx1 hx2

/-! ## Hulls of convex quadrilaterals, unions, degenerate hulls -/

theorem hull_quad_eq {A B C D : P2} (h1 : 0 < D3 A B C) (h2 : 0 < D3 A C D) (hB : 0 ≤ D3 A B D) (hC : 0 ≤ D3 B C D) :
    convexHull ℝ {pt A, pt B, pt C, pt D} = (tri A B C h1).carrier ∪ (tri A C D h2).carrier := by
  apply Set.Subset.antisymm
  · rw [← quad_eq_union h1 h2 hB hC]
    apply convexHull_min _ (quad_convex A B C D)
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact pt_mem_quad (by simp [D3, det3]) (by simp only [D3, det3] at h1 ⊢; linarith)
        (by simp only [D3, det3] at h2 ⊢; linarith) (by simp [D3, det3])
    · exact pt_mem_quad (by simp [D3, det3]) (by simp [D3, det3])
        (by simp only [D3, det3] at hC ⊢; linarith) (by simp only [D3, det3] at hB ⊢; linarith)
    · exact pt_mem_quad h1.le (by simp [D3, det3]) (by simp [D3, det3]) (by simp only [D3, det3] at h2 ⊢; linarith)
    · exact pt_mem_quad hB hC (by simp [D3, det3]) (by simp [D3, det3])
  · rw [carrier_tri, carrier_tri]
    apply Set.union_subset <;> apply convexHull_mono <;> intro x hx <;>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢ <;> tauto

theorem disjoint_interior_union' {S₁ S₂ S₃ : Set Plane} (h₁ : IsClosed S₁)
    (d₁ : Disjoint (interior S₁) (interior S₃)) (d₂ : Disjoint (interior S₂) (interior S₃)) :
    Disjoint (interior (S₁ ∪ S₂)) (interior S₃) := by
  rw [Set.disjoint_left]
  intro x hx hx3
  set U : Set Plane := interior (S₁ ∪ S₂) ∩ interior S₃ with hU
  have hUo : IsOpen U := isOpen_interior.inter isOpen_interior
  have hV : IsOpen (U ∩ S₁ᶜ) := hUo.inter h₁.isOpen_compl
  have hVS₂ : U ∩ S₁ᶜ ⊆ S₂ := by
    intro y hy
    have : y ∈ S₁ ∪ S₂ := interior_subset hy.1.1
    rcases this with h | h
    · exact absurd h hy.2
    · exact h
  have hVi : U ∩ S₁ᶜ ⊆ interior S₂ := interior_maximal hVS₂ hV
  have hUS₁ : U ⊆ S₁ := by
    intro y hy
    by_contra hyS
    exact (Set.disjoint_left.mp d₂) (hVi ⟨hy, hyS⟩) hy.2
  have hUi : U ⊆ interior S₁ := interior_maximal hUS₁ hUo
  exact (Set.disjoint_left.mp d₁) (hUi ⟨hx, hx3⟩) hx3

/-- If all points of a finite set lie on a line `D3 p q · = 0` (`p ≠ q`), the interior of its convex hull is empty. -/
theorem interior_hull_collinear_empty {S : Set Plane} {p q : P2} (hpq : p.1 ≠ q.1 ∨ p.2 ≠ q.2)
    (hS : ∀ x ∈ S, D3 p q (xy x) = 0) : interior (convexHull ℝ S) = ∅ := by
  have hf : ∀ v : Plane, lineFun p.1 p.2 q.1 q.2 v = D3 p q (xy v) := by
    intro v; simp [lineFun_apply, D3, det3, xy]
  have hconv : convexHull ℝ S ⊆ (lineFun p.1 p.2 q.1 q.2) ⁻¹' {0} := by
    apply convexHull_min
    · intro x hx; simpa [hf] using hS x hx
    · have : Convex ℝ ((lineFun p.1 p.2 q.1 q.2) ⁻¹' {0}) := by
        have h1 : (lineFun p.1 p.2 q.1 q.2) ⁻¹' {0} = (lineFun p.1 p.2 q.1 q.2) ⁻¹' Set.Ici 0 ∩ (lineFun p.1 p.2 q.1 q.2) ⁻¹' Set.Iic 0 := by
          ext x; simp [le_antisymm_iff, and_comm]
        rw [h1]
        exact ((convex_Ici (0:ℝ)).affine_preimage _).inter ((convex_Iic (0:ℝ)).affine_preimage _)
      exact this
  apply Set.eq_empty_of_forall_notMem
  intro x hx
  have hx' := interior_mono hconv hx
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx')
  have hx0 : lineFun p.1 p.2 q.1 q.2 x = 0 := by
    have := interior_subset hx'
    simpa using this
  obtain ⟨y, hy, hyneg⟩ := Erdos634.Geometry.exists_neg_near_of_affine_zero _ (lineFun_linear_ne_zero hpq) hx0 hr
  have h0 : lineFun p.1 p.2 q.1 q.2 y = 0 := hball hy
  linarith

end Erdos634.L95C.Gen
