import Erdos634.Draft.Wk38L6
import Erdos634.Draft.Wk48F

/-!
# Wk49B: grid cells in a frame (DCG 19 Lemma 7, base case, atom BASE1 part 1)

NOTE / UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  Credit: M. Laczkovich, DCG 19 (1998) 411-425, Lemma 7.
No winding numbers here.  A frame is two functionals `z -> <m1, z>`, `z -> <m2, z>` with dual vectors `e, f`.  A cell is `{a <= <m1,z> <= a', b <= <m2,z> <= b'}`;
`Cons A a a'` says that `a < a'` are consecutive elements of the finite set `A`.
* `CC_subset_closure_OC`: a closed cell (with `a < a'`, `b < b'`) lies in the closure of its open cell.
* `CC_disjoint`: cells built from distinct consecutive pairs have disjoint interiors.
* `cons_exists`: every value strictly between two elements of `A` lies in a consecutive pair.
-/

namespace Erdos634.Draft.Wk49

open scoped Classical RealInnerProductSpace Topology
open Erdos634.Geometry Erdos634.Draft.Wk38 Erdos634.Draft.Wk48

structure Frame (m1 m2 e f : Plane) : Prop where
  h11 : ⟪m1, e⟫ = 1
  h12 : ⟪m1, f⟫ = 0
  h21 : ⟪m2, e⟫ = 0
  h22 : ⟪m2, f⟫ = 1

/-- closed grid cell -/
def CC (m1 m2 : Plane) (a a' b b' : ℝ) : Set Plane :=
  {z | a ≤ ⟪m1, z⟫ ∧ ⟪m1, z⟫ ≤ a' ∧ b ≤ ⟪m2, z⟫ ∧ ⟪m2, z⟫ ≤ b'}

/-- open grid cell -/
def OC (m1 m2 : Plane) (a a' b b' : ℝ) : Set Plane :=
  {z | a < ⟪m1, z⟫ ∧ ⟪m1, z⟫ < a' ∧ b < ⟪m2, z⟫ ∧ ⟪m2, z⟫ < b'}

theorem conv_lt {s t x y a : ℝ} (hs : 0 < s) (ht : 0 ≤ t) (hst : s + t = 1) (hx : a < x) (hy : a ≤ y) :
    a < s * x + t * y := by
  obtain rfl : t = 1 - s := by linarith
  nlinarith [mul_pos hs (sub_pos.2 hx), mul_nonneg ht (sub_nonneg.2 hy)]

theorem conv_gt {s t x y a : ℝ} (hs : 0 < s) (ht : 0 ≤ t) (hst : s + t = 1) (hx : x < a) (hy : y ≤ a) :
    s * x + t * y < a := by
  obtain rfl : t = 1 - s := by linarith
  nlinarith [mul_pos hs (sub_pos.2 hx), mul_nonneg ht (sub_nonneg.2 hy)]

theorem OC_convex (m1 m2 : Plane) (a a' b b' : ℝ) : Convex ℝ (OC m1 m2 a a' b b') := by
  intro x hx y hy s t hs ht hst
  obtain ⟨x1, x2, x3, x4⟩ := hx
  obtain ⟨y1, y2, y3, y4⟩ := hy
  simp only [OC, Set.mem_setOf_eq, inner_add_right, inner_smul_right, smul_eq_mul]
  rcases hs.eq_or_lt with h0 | h0
  · subst h0
    have : t = 1 := by linarith
    subst this
    simp only [zero_mul, zero_add, one_mul]
    exact ⟨y1, y2, y3, y4⟩
  · exact ⟨conv_lt h0 ht hst x1 y1.le, conv_gt h0 ht hst x2 y2.le, conv_lt h0 ht hst x3 y3.le, conv_gt h0 ht hst x4 y4.le⟩

theorem CC_closed (m1 m2 : Plane) (a a' b b' : ℝ) : IsClosed (CC m1 m2 a a' b b') := by
  have c1 : Continuous fun z : Plane => ⟪m1, z⟫ := continuous_const.inner continuous_id
  have c2 : Continuous fun z : Plane => ⟪m2, z⟫ := continuous_const.inner continuous_id
  unfold CC
  exact (isClosed_le continuous_const c1).inter ((isClosed_le c1 continuous_const).inter
    ((isClosed_le continuous_const c2).inter (isClosed_le c2 continuous_const)))

theorem OC_subset_CC (m1 m2 : Plane) (a a' b b' : ℝ) : OC m1 m2 a a' b b' ⊆ CC m1 m2 a a' b b' :=
  fun _ ⟨h1, h2, h3, h4⟩ => ⟨h1.le, h2.le, h3.le, h4.le⟩

/-- the centre of a cell -/
noncomputable def centre (e f : Plane) (a a' b b' : ℝ) : Plane := ((a + a') / 2) • e + ((b + b') / 2) • f

theorem centre_mem {m1 m2 e f : Plane} (F : Frame m1 m2 e f) {a a' b b' : ℝ} (ha : a < a') (hb : b < b') :
    centre e f a a' b b' ∈ OC m1 m2 a a' b b' := by
  unfold centre OC
  simp only [Set.mem_setOf_eq, inner_add_right, inner_smul_right, F.h11, F.h12, F.h21, F.h22, smul_eq_mul]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

theorem CC_subset_closure_OC {m1 m2 e f : Plane} (F : Frame m1 m2 e f) {a a' b b' : ℝ} (ha : a < a') (hb : b < b') :
    CC m1 m2 a a' b b' ⊆ closure (OC m1 m2 a a' b b') := by
  intro z hz
  obtain ⟨z1, z2, z3, z4⟩ := hz
  obtain ⟨c1, c2, c3, c4⟩ := centre_mem F ha hb
  set c0 := centre e f a a' b b'
  have hlim : Filter.Tendsto (fun t : ℝ => c0 + t • (z - c0)) (𝓝[<] 1) (𝓝 (c0 + (1 : ℝ) • (z - c0))) :=
    (Continuous.tendsto (by fun_prop) 1).mono_left nhdsWithin_le_nhds
  have h1 : c0 + (1 : ℝ) • (z - c0) = z := by simp
  rw [h1] at hlim
  refine mem_closure_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with t ht
  obtain ⟨t0, t1⟩ := ht
  simp only [OC, Set.mem_setOf_eq, inner_add_right, inner_smul_right, inner_sub_right, smul_eq_mul]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith [mul_pos t0 (sub_pos.2 t1)]

/-- `a < a'` are consecutive elements of `A` -/
def Cons (A : Finset ℝ) (a a' : ℝ) : Prop := a ∈ A ∧ a' ∈ A ∧ a < a' ∧ ∀ x ∈ A, ¬(a < x ∧ x < a')

theorem cons_overlap {A : Finset ℝ} {a a' c c' : ℝ} (h1 : Cons A a a') (h2 : Cons A c c')
    (h : c < a' ∧ a < c') : a = c ∧ a' = c' := by
  obtain ⟨ha, ha', hlt, hn⟩ := h1
  obtain ⟨hc, hc', hlt2, hn2⟩ := h2
  have e1 : c ≤ a := by
    by_contra hh; push_neg at hh
    exact hn c hc ⟨hh, h.1⟩
  have e2 : a ≤ c := by
    by_contra hh; push_neg at hh
    exact hn2 a ha ⟨hh, h.2⟩
  have e3 : a' ≤ c' := by
    by_contra hh; push_neg at hh
    exact hn c' hc' ⟨by linarith, hh⟩
  have e4 : c' ≤ a' := by
    by_contra hh; push_neg at hh
    exact hn2 a' ha' ⟨by linarith, hh⟩
  exact ⟨le_antisymm e2 e1, le_antisymm e3 e4⟩

theorem cons_exists {A : Finset ℝ} {s : ℝ} (hmin : ∃ x ∈ A, x < s) (hmax : ∃ x ∈ A, s < x) :
    ∃ a a', Cons A a a' ∧ a ≤ s ∧ s < a' := by
  obtain ⟨x0, hx0, hx0s⟩ := hmin
  obtain ⟨y0, hy0, hy0s⟩ := hmax
  have hne1 : (A.filter (fun x => x ≤ s)).Nonempty := ⟨x0, Finset.mem_filter.2 ⟨hx0, hx0s.le⟩⟩
  have hne2 : (A.filter (fun x => s < x)).Nonempty := ⟨y0, Finset.mem_filter.2 ⟨hy0, hy0s⟩⟩
  set a := (A.filter (fun x => x ≤ s)).max' hne1 with ha
  set a' := (A.filter (fun x => s < x)).min' hne2 with ha'
  have hamem := Finset.mem_filter.1 (Finset.max'_mem _ hne1)
  have ha'mem := Finset.mem_filter.1 (Finset.min'_mem _ hne2)
  refine ⟨a, a', ⟨hamem.1, ha'mem.1, by linarith [hamem.2, ha'mem.2], ?_⟩, hamem.2, ha'mem.2⟩
  rintro x hx ⟨h1, h2⟩
  by_cases hxs : x ≤ s
  · have := Finset.le_max' (A.filter (fun x => x ≤ s)) x (Finset.mem_filter.2 ⟨hx, hxs⟩)
    linarith
  · push_neg at hxs
    have := Finset.min'_le (A.filter (fun x => s < x)) x (Finset.mem_filter.2 ⟨hx, hxs⟩)
    linarith

theorem disj_halfplane {m : Plane} (hm : m ≠ 0) {S T : Set Plane} {r : ℝ}
    (hS : ∀ z ∈ S, ⟪m, z⟫ ≤ r) (hT : ∀ z ∈ T, r ≤ ⟪m, z⟫) : Disjoint (interior S) (interior T) :=
  disjoint_interior_of_halfplanes hm (fun z hz => hS z hz) (fun z hz => hT z hz)

theorem CC_disjoint {m1 m2 : Plane} (hm1 : m1 ≠ 0) (hm2 : m2 ≠ 0) {A B : Finset ℝ}
    {a a' b b' c c' d d' : ℝ} (hA : Cons A a a') (hA' : Cons A c c') (hB : Cons B b b') (hB' : Cons B d d')
    (hne : (a, a', b, b') ≠ (c, c', d, d')) :
    Disjoint (interior (CC m1 m2 a a' b b')) (interior (CC m1 m2 c c' d d')) := by
  by_cases hov : c < a' ∧ a < c'
  · obtain ⟨e1, e2⟩ := cons_overlap hA hA' hov
    by_cases hov2 : d < b' ∧ b < d'
    · obtain ⟨e3, e4⟩ := cons_overlap hB hB' hov2
      exact absurd (by rw [e1, e2, e3, e4]) hne
    · rw [not_and_or] at hov2
      rcases hov2 with h | h
      · push_neg at h
        exact disj_halfplane hm2 (S := CC m1 m2 a a' b b') (T := CC m1 m2 c c' d d') (r := b')
          (fun z hz => hz.2.2.2) (fun z hz => h.trans hz.2.2.1)
      · push_neg at h
        exact (disj_halfplane hm2 (S := CC m1 m2 c c' d d') (T := CC m1 m2 a a' b b') (r := d')
          (fun z hz => hz.2.2.2) (fun z hz => h.trans hz.2.2.1)).symm
  · rw [not_and_or] at hov
    rcases hov with h | h
    · push_neg at h
      exact disj_halfplane hm1 (S := CC m1 m2 a a' b b') (T := CC m1 m2 c c' d d') (r := a')
        (fun z hz => hz.2.1) (fun z hz => h.trans hz.1)
    · push_neg at h
      exact (disj_halfplane hm1 (S := CC m1 m2 c c' d d') (T := CC m1 m2 a a' b b') (r := c')
        (fun z hz => hz.2.1) (fun z hz => h.trans hz.1)).symm

end Erdos634.Draft.Wk49
