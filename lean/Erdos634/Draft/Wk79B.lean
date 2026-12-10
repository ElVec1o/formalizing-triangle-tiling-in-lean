import Erdos634.Draft.Wk79A
import Erdos634.Draft.Wk56A

/-!
# Wk79B: DCG 19 Proposition 1, step (a): a symmetric trapezoid whose base is at least twice the leg is three similar triangles

NOTE / UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  Credit: M. Laczkovich,
DCG 19 (1998) 411-425, proof of Proposition 1.

Frame coordinates: the trapezoid `trapCoords c b d` has `D = (0,0)`, `A = (dc, d)`, `P = (p, 0)`, `B = (b - dc, d)`, `C = (b, 0)`,
bases `DC` (length `b`) and `AB` (length `b - 2dc`), leg `AD` with `AD² = d²(1+c²)`.  The print finds `P` on `DM` with
angle `APB = γ` by comparing angles; here `P` is explicit: `p² - bp + d²(1+c²) = 0`, solvable with `0 < p ≤ b/2` exactly when
`b ≥ 2·AD`.  The triangles `DAP`, `PBA`, `CPB` (in this vertex order) are similar, with ratios `1`, `√((b-2dc)/p)`, `√((b-p)/p)`.
-/

namespace Erdos634.Draft.Wk79

open Erdos634.Geometry Erdos634.TilePlacement Erdos634.Draft.Wk38 Erdos634.CertCoord
open scoped RealInnerProductSpace

/-- the data of one trapezoid with the split point `(p, 0)` -/
structure Split (c b d p : ℝ) : Prop where
  hd : 0 < d
  hb : 0 < b
  ha : 0 < b - 2 * d * c
  hp : 0 < p
  hp2 : 2 * p ≤ b
  hq : p * p - b * p + d ^ 2 * (1 + c ^ 2) = 0

theorem Split.lt {c b d p : ℝ} (H : Split c b d p) : p < b := by have := H.hp; have := H.hp2; linarith

/-- the split point exists as soon as the base is at least twice the leg (`b ≥ 2 · AD`) -/
theorem split_exists (c b d : ℝ) (hd : 0 < d) (hb : 0 < b) (ha : 0 < b - 2 * d * c)
    (h : 4 * (d ^ 2 * (1 + c ^ 2)) ≤ b ^ 2) : ∃ p, Split c b d p := by
  have hD : 0 ≤ b ^ 2 - 4 * (d ^ 2 * (1 + c ^ 2)) := by linarith
  have hsq := Real.sq_sqrt hD
  have hs0 := Real.sqrt_nonneg (b ^ 2 - 4 * (d ^ 2 * (1 + c ^ 2)))
  have hL : 0 < d ^ 2 * (1 + c ^ 2) := by positivity
  have hlt : Real.sqrt (b ^ 2 - 4 * (d ^ 2 * (1 + c ^ 2))) < b := by
    nlinarith
  refine ⟨(b - Real.sqrt (b ^ 2 - 4 * (d ^ 2 * (1 + c ^ 2)))) / 2, hd, hb, ha, by linarith, by linarith, ?_⟩
  nlinarith

/-- the vertices of the three triangles `DAP`, `PBA`, `CPB` -/
def V (c b d p : ℝ) : Fin 3 → Fin 3 → ℝ × ℝ :=
  ![![(0, 0), (d * c, d), (p, 0)], ![(p, 0), (b - d * c, d), (d * c, d)], ![(b, 0), (p, 0), (b - d * c, d)]]

theorem cdet_V {c b d p : ℝ} (H : Split c b d p) (k : Fin 3) : cdet (V c b d p k 0) (V c b d p k 1) (V c b d p k 2) ≠ 0 := by
  have hpb := H.lt
  fin_cases k
  · have e : cdet (V c b d p 0 0) (V c b d p 0 1) (V c b d p 0 2) = -(p * d) := by
      simp [V, cdet]
    show cdet (V c b d p 0 0) (V c b d p 0 1) (V c b d p 0 2) ≠ 0
    rw [e]; exact neg_ne_zero.mpr (mul_pos H.hp H.hd).ne'
  · have e : cdet (V c b d p 1 0) (V c b d p 1 1) (V c b d p 1 2) = d * (b - 2 * d * c) := by
      simp [V, cdet]; ring
    show cdet (V c b d p 1 0) (V c b d p 1 1) (V c b d p 1 2) ≠ 0
    rw [e]; exact (mul_pos H.hd H.ha).ne'
  · have e : cdet (V c b d p 2 0) (V c b d p 2 1) (V c b d p 2 2) = -((b - p) * d) := by
      simp [V, cdet]; ring
    show cdet (V c b d p 2 0) (V c b d p 2 1) (V c b d p 2 2) ≠ 0
    rw [e]; exact neg_ne_zero.mpr (mul_pos (by linarith : 0 < b - p) H.hd).ne'

/-- squared similarity ratios -/
noncomputable def rat (c b d p : ℝ) : Fin 3 → ℝ := ![1, (b - 2 * d * c) / p, (b - p) / p]

theorem rat_pos {c b d p : ℝ} (H : Split c b d p) (k : Fin 3) : 0 < rat c b d p k := by
  have hpb := H.lt
  fin_cases k
  · simp [rat]
  · exact div_pos H.ha H.hp
  · exact div_pos (by linarith) H.hp

theorem d2_V {c b d p : ℝ} (H : Split c b d p) (k i j : Fin 3) :
    d2 (V c b d p k i) (V c b d p k j) = rat c b d p k * d2 (V c b d p 0 i) (V c b d p 0 j) := by
  have hp := H.hp.ne'
  have hq := H.hq
  have e01 : d2 (V c b d p 0 0) (V c b d p 0 1) = p * (b - p) := by
    simp [V, d2]; linear_combination hq
  have e02 : d2 (V c b d p 0 0) (V c b d p 0 2) = p ^ 2 := by simp [V, d2]
  have e12 : d2 (V c b d p 0 1) (V c b d p 0 2) = p * (b - 2 * d * c) := by
    simp [V, d2]; linear_combination hq
  have f01 : d2 (V c b d p 1 0) (V c b d p 1 1) = (b - 2 * d * c) * (b - p) := by
    simp [V, d2]; linear_combination hq
  have f02 : d2 (V c b d p 1 0) (V c b d p 1 2) = p * (b - 2 * d * c) := by
    simp [V, d2]; linear_combination hq
  have f12 : d2 (V c b d p 1 1) (V c b d p 1 2) = (b - 2 * d * c) ^ 2 := by simp [V, d2]; ring
  have g01 : d2 (V c b d p 2 0) (V c b d p 2 1) = (b - p) ^ 2 := by simp [V, d2]
  have g02 : d2 (V c b d p 2 0) (V c b d p 2 2) = p * (b - p) := by
    simp [V, d2]; linear_combination hq
  have g12 : d2 (V c b d p 2 1) (V c b d p 2 2) = (b - p) * (b - 2 * d * c) := by
    simp [V, d2]; linear_combination hq
  have self : ∀ q : ℝ × ℝ, d2 q q = 0 := fun q => by simp [d2]
  have hpair : ∀ k : Fin 3, d2 (V c b d p k 0) (V c b d p k 1) = rat c b d p k * (p * (b - p)) ∧
      d2 (V c b d p k 0) (V c b d p k 2) = rat c b d p k * p ^ 2 ∧
      d2 (V c b d p k 1) (V c b d p k 2) = rat c b d p k * (p * (b - 2 * d * c)) := by
    intro k
    fin_cases k
    · show d2 (V c b d p 0 0) (V c b d p 0 1) = rat c b d p 0 * _ ∧ d2 (V c b d p 0 0) (V c b d p 0 2) = rat c b d p 0 * _ ∧
        d2 (V c b d p 0 1) (V c b d p 0 2) = rat c b d p 0 * _
      have r : rat c b d p 0 = 1 := rfl
      rw [e01, e02, e12, r]; exact ⟨by ring, by ring, by ring⟩
    · show d2 (V c b d p 1 0) (V c b d p 1 1) = rat c b d p 1 * _ ∧ d2 (V c b d p 1 0) (V c b d p 1 2) = rat c b d p 1 * _ ∧
        d2 (V c b d p 1 1) (V c b d p 1 2) = rat c b d p 1 * _
      have r : rat c b d p 1 = (b - 2 * d * c) / p := rfl
      rw [f01, f02, f12, r]; refine ⟨?_, ?_, ?_⟩ <;> field_simp
    · show d2 (V c b d p 2 0) (V c b d p 2 1) = rat c b d p 2 * _ ∧ d2 (V c b d p 2 0) (V c b d p 2 2) = rat c b d p 2 * _ ∧
        d2 (V c b d p 2 1) (V c b d p 2 2) = rat c b d p 2 * _
      have r : rat c b d p 2 = (b - p) / p := rfl
      rw [g01, g02, g12, r]; refine ⟨?_, ?_, ?_⟩ <;> field_simp
  obtain ⟨hk01, hk02, hk12⟩ := hpair k
  obtain ⟨z01, z02, z12⟩ : d2 (V c b d p 0 0) (V c b d p 0 1) = p * (b - p) ∧ d2 (V c b d p 0 0) (V c b d p 0 2) = p ^ 2 ∧
      d2 (V c b d p 0 1) (V c b d p 0 2) = p * (b - 2 * d * c) := ⟨e01, e02, e12⟩
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, self, mul_zero]
  · rw [hk01, z01]
  · rw [hk02, z02]
  · rw [d2_comm, hk01, d2_comm (V c b d p 0 1), z01]
  · rw [hk12, z12]
  · rw [d2_comm, hk02, d2_comm (V c b d p 0 2), z02]
  · rw [d2_comm, hk12, d2_comm (V c b d p 0 2), z12]

/-! ### containment, covering, disjointness -/

/-- the trapezoid in the plane -/
def img (F : Frame) (O : Plane) (s : ℝ) (R : Set (ℝ × ℝ)) : Set Plane := fr O F.u F.v s '' R

theorem convex_trapCoords (c B H : ℝ) : Convex ℝ (trapCoords c B H) := by
  intro x hx y hy a b ha hb hab
  obtain ⟨x1, x2, x3, x4⟩ := hx
  obtain ⟨y1, y2, y3, y4⟩ := hy
  have hb' : b = 1 - a := by linarith
  subst hb'
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  · nlinarith
  · nlinarith
  · nlinarith
  · nlinarith

theorem convex_img (F : Frame) (O : Plane) (s : ℝ) {R : Set (ℝ × ℝ)} (hR : Convex ℝ R) : Convex ℝ (img F O s R) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ a b ha hb hab
  refine ⟨a • x + b • y, hR hx hy ha hb hab, ?_⟩
  have hb' : b = 1 - a := by linarith
  subst hb'
  unfold fr
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  module

/-- tile `k` of the split trapezoid, placed by the similarity `(F, O, s)` -/
noncomputable def tri (F : Frame) (O : Plane) {s : ℝ} (hs : s ≠ 0) {c b d p : ℝ} (H : Split c b d p) (k : Fin 3) : Tri :=
  frTri F O hs (V c b d p k) (cdet_V H k)

theorem V_mem {c b d p : ℝ} (H : Split c b d p) (k j : Fin 3) : V c b d p k j ∈ trapCoords c b d := by
  have h1 := H.hd
  have h2 := H.hb
  have h3 := H.ha
  have h4 := H.hp
  have h5 := H.lt
  fin_cases k <;> fin_cases j <;> simp only [V, trapCoords, Set.mem_setOf_eq, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Matrix.cons_val] <;>
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

theorem tri_subset (F : Frame) (O : Plane) {s : ℝ} (hs : s ≠ 0) {c b d p : ℝ} (H : Split c b d p) (k : Fin 3) :
    (tri F O hs H k).carrier ⊆ img F O s (trapCoords c b d) :=
  frTri_subset F O hs _ _ (convex_img F O s (convex_trapCoords _ _ _)) (fun j => ⟨_, V_mem H k j, rfl⟩)

theorem tri_cover (F : Frame) (O : Plane) {s : ℝ} (hs : s ≠ 0) {c b d p : ℝ} (H : Split c b d p) :
    (⋃ k, (tri F O hs H k).carrier) = img F O s (trapCoords c b d) := by
  refine Set.Subset.antisymm (Set.iUnion_subset (tri_subset F O hs H)) ?_
  rintro _ ⟨⟨x, y⟩, ⟨h1, h2, h3, h4⟩, rfl⟩
  simp only at h1 h2 h3 h4
  have hd := H.hd
  have hp := H.hp
  have ha := H.ha
  have hqp : 0 < b - p := by have := H.lt; linarith
  set t := y / d with ht
  have hy : y = t * d := by rw [ht]; field_simp
  have t0 : 0 ≤ t := div_nonneg h1 hd.le
  have t1 : t ≤ 1 := by rw [ht, div_le_one hd]; exact h2
  rw [Set.mem_iUnion]
  by_cases c1 : t + (x - y * c) / p ≤ 1
  · have e1 : 0 ≤ (x - y * c) / p := div_nonneg (by linarith) hp.le
    refine ⟨0, mem_frTri F O hs _ _ (x, y) (1 - t - (x - y * c) / p) t ((x - y * c) / p) (by linarith) t0 e1 (by ring) ?_ ?_⟩
    · show x = (1 - t - (x - y * c) / p) * 0 + t * (d * c) + (x - y * c) / p * p
      rw [div_mul_cancel₀ _ hp.ne', hy]; ring
    · show y = (1 - t - (x - y * c) / p) * 0 + t * d + (x - y * c) / p * 0
      rw [hy]; ring
  by_cases c2 : t + (b - y * c - x) / (b - p) ≤ 1
  · have e1 : 0 ≤ (b - y * c - x) / (b - p) := div_nonneg (by linarith) hqp.le
    refine ⟨2, mem_frTri F O hs _ _ (x, y) (1 - t - (b - y * c - x) / (b - p)) ((b - y * c - x) / (b - p)) t
      (by linarith) e1 t0 (by ring) ?_ ?_⟩
    · show x = (1 - t - (b - y * c - x) / (b - p)) * b + (b - y * c - x) / (b - p) * p + t * (b - d * c)
      have : (b - y * c - x) / (b - p) * (b - p) = b - y * c - x := div_mul_cancel₀ _ hqp.ne'
      linear_combination (1 : ℝ) * this - c * hy
    · show y = (1 - t - (b - y * c - x) / (b - p)) * 0 + (b - y * c - x) / (b - p) * 0 + t * d
      rw [hy]; ring
  · have k1 : p * (1 - t) < x - y * c := by
      have := not_le.mp c1
      have h : 1 - t < (x - y * c) / p := by linarith
      rw [lt_div_iff₀ hp] at h; linarith
    have k2 : (b - p) * (1 - t) < b - y * c - x := by
      have := not_le.mp c2
      have h : 1 - t < (b - y * c - x) / (b - p) := by linarith
      rw [lt_div_iff₀ hqp] at h; linarith
    set w := (x - (1 - t) * p - t * (d * c)) / (b - 2 * d * c) with hw
    have hwm : w * (b - 2 * d * c) = x - (1 - t) * p - t * (d * c) := div_mul_cancel₀ _ ha.ne'
    have hyc : y * c = t * (d * c) := by rw [hy]; ring
    have w0 : 0 ≤ w := div_nonneg (by nlinarith) ha.le
    have w1 : w ≤ t := by
      rw [hw, div_le_iff₀ ha]; nlinarith
    refine ⟨1, mem_frTri F O hs _ _ (x, y) (1 - t) w (t - w) (by linarith) w0 (by linarith) (by ring) ?_ ?_⟩
    · show x = (1 - t) * p + w * (b - d * c) + (t - w) * (d * c)
      linear_combination (-1 : ℝ) * hwm
    · show y = (1 - t) * 0 + w * d + (t - w) * d
      rw [hy]; ring

theorem inner_fr (F : Frame) (O : Plane) (s α β : ℝ) (q : ℝ × ℝ) :
    ⟪α • F.u + β • F.v, fr O F.u F.v s q⟫ = ⟪α • F.u + β • F.v, O⟫ + s * (α * q.1 + β * q.2) := by
  have huu : ⟪F.u, F.u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, F.hu, one_pow]
  have hvv : ⟪F.v, F.v⟫ = 1 := by rw [real_inner_self_eq_norm_sq, F.hv, one_pow]
  have hvu : ⟪F.v, F.u⟫ = 0 := by rw [real_inner_comm]; exact F.huv
  unfold fr
  rw [add_assoc, inner_add_right]
  congr 1
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, huu, hvv, hvu, F.huv]
  ring

theorem normal_ne (F : Frame) {α β : ℝ} (h : α ≠ 0) : α • F.u + β • F.v ≠ 0 := by
  intro e
  have h1 : ⟪α • F.u + β • F.v, F.u⟫ = α := by
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq, F.hu]
    have hvu : ⟪F.v, F.u⟫ = 0 := by rw [real_inner_comm]; exact F.huv
    rw [hvu]; ring
  rw [e, inner_zero_left] at h1
  exact h h1.symm

/-- two tiles separated by the frame line `α x + β y = ρ` have disjoint interiors -/
theorem tri_sep (F : Frame) (O : Plane) {s : ℝ} (hs : 0 < s) {c b d p : ℝ} (H : Split c b d p) (k k' : Fin 3)
    (α β ρ : ℝ) (hα : α ≠ 0) (h1 : ∀ j, α * (V c b d p k j).1 + β * (V c b d p k j).2 ≤ ρ)
    (h2 : ∀ j, ρ ≤ α * (V c b d p k' j).1 + β * (V c b d p k' j).2) :
    Disjoint (interior (tri F O hs.ne' H k).carrier) (interior (tri F O hs.ne' H k').carrier) := by
  have hlin : IsLinearMap ℝ (fun z : Plane => ⟪α • F.u + β • F.v, z⟫) :=
    ⟨fun x y => inner_add_right _ _ _, fun r x => real_inner_smul_right _ _ _⟩
  refine disjoint_interior_of_halfplanes (normal_ne F (β := β) hα)
    (r := ⟪α • F.u + β • F.v, O⟫ + s * ρ) ?_ ?_
  · refine frTri_subset F O hs.ne' _ _ (convex_halfSpace_le hlin _) (fun j => ?_)
    show ⟪α • F.u + β • F.v, fr O F.u F.v s (V c b d p k j)⟫ ≤ _
    rw [inner_fr]
    have := mul_le_mul_of_nonneg_left (h1 j) hs.le
    linarith
  · refine frTri_subset F O hs.ne' _ _ (convex_halfSpace_ge hlin _) (fun j => ?_)
    show _ ≤ ⟪α • F.u + β • F.v, fr O F.u F.v s (V c b d p k' j)⟫
    rw [inner_fr]
    have := mul_le_mul_of_nonneg_left (h2 j) hs.le
    linarith

theorem tri_disjoint (F : Frame) (O : Plane) {s : ℝ} (hs : 0 < s) {c b d p : ℝ} (H : Split c b d p) :
    Pairwise fun k k' => Disjoint (interior (tri F O hs.ne' H k).carrier) (interior (tri F O hs.ne' H k').carrier) := by
  have hd := H.hd.ne'
  have hp := H.hp
  have ha := H.ha
  have hqp : 0 < b - p := by have := H.lt; linarith
  have hip : (1 / p : ℝ) ≠ 0 := (div_pos one_pos hp).ne'
  have hiq : -(1 / (b - p) : ℝ) ≠ 0 := neg_ne_zero.mpr (div_pos one_pos hqp).ne'
  -- line AP
  have L0 : ∀ j, 1 / p * (V c b d p 0 j).1 + (1 / d - c / p) * (V c b d p 0 j).2 ≤ 1 := by
    intro j
    have e1 : 1 / p * (d * c) + (1 / d - c / p) * d = 1 := by field_simp; ring
    have e2 : 1 / p * p + (1 / d - c / p) * 0 = 1 := by field_simp; ring
    fin_cases j
    · show 1 / p * 0 + (1 / d - c / p) * 0 ≤ 1
      norm_num
    · exact le_of_eq e1
    · exact le_of_eq e2
  have L1 : ∀ j, 1 ≤ 1 / p * (V c b d p 1 j).1 + (1 / d - c / p) * (V c b d p 1 j).2 := by
    intro j
    have e0 : 1 / p * p + (1 / d - c / p) * 0 = 1 := by field_simp; ring
    have e1 : 1 / p * (b - d * c) + (1 / d - c / p) * d = 1 + (b - 2 * d * c) / p := by field_simp; ring
    have e2 : 1 / p * (d * c) + (1 / d - c / p) * d = 1 := by field_simp; ring
    fin_cases j
    · exact e0.ge
    · show 1 ≤ 1 / p * (b - d * c) + (1 / d - c / p) * d
      rw [e1]; have := div_pos ha hp; linarith
    · exact e2.ge
  have L2 : ∀ j, 1 ≤ 1 / p * (V c b d p 2 j).1 + (1 / d - c / p) * (V c b d p 2 j).2 := by
    intro j
    have e0 : 1 / p * b + (1 / d - c / p) * 0 = b / p := by ring
    have e1 : 1 / p * p + (1 / d - c / p) * 0 = 1 := by field_simp; ring
    have e2 : 1 / p * (b - d * c) + (1 / d - c / p) * d = 1 + (b - 2 * d * c) / p := by field_simp; ring
    fin_cases j
    · show 1 ≤ 1 / p * b + (1 / d - c / p) * 0
      rw [e0, one_le_div hp]; linarith
    · exact e1.ge
    · show 1 ≤ 1 / p * (b - d * c) + (1 / d - c / p) * d
      rw [e2]; have := div_pos ha hp; linarith
  -- line BP
  have M2 : ∀ j, -(1 / (b - p)) * (V c b d p 2 j).1 + (1 / d - c / (b - p)) * (V c b d p 2 j).2 ≤ 1 - b / (b - p) := by
    intro j
    have hq0 := hqp.ne'
    have e0 : -(1 / (b - p)) * b + (1 / d - c / (b - p)) * 0 = -(b / (b - p)) := by ring
    have e1 : -(1 / (b - p)) * p + (1 / d - c / (b - p)) * 0 = 1 - b / (b - p) := by field_simp; ring
    have e2 : -(1 / (b - p)) * (b - d * c) + (1 / d - c / (b - p)) * d = 1 - b / (b - p) := by field_simp; ring
    fin_cases j
    · show -(1 / (b - p)) * b + (1 / d - c / (b - p)) * 0 ≤ _
      rw [e0]; linarith
    · exact le_of_eq e1
    · exact le_of_eq e2
  have M1 : ∀ j, 1 - b / (b - p) ≤ -(1 / (b - p)) * (V c b d p 1 j).1 + (1 / d - c / (b - p)) * (V c b d p 1 j).2 := by
    intro j
    have hq0 := hqp.ne'
    have e0 : -(1 / (b - p)) * p + (1 / d - c / (b - p)) * 0 = 1 - b / (b - p) := by field_simp; ring
    have e1 : -(1 / (b - p)) * (b - d * c) + (1 / d - c / (b - p)) * d = 1 - b / (b - p) := by field_simp; ring
    have e2 : -(1 / (b - p)) * (d * c) + (1 / d - c / (b - p)) * d = 1 - b / (b - p) + (b - 2 * d * c) / (b - p) := by
      field_simp; ring
    fin_cases j
    · exact e0.ge
    · exact e1.ge
    · show _ ≤ -(1 / (b - p)) * (d * c) + (1 / d - c / (b - p)) * d
      rw [e2]; have := div_pos ha hqp; linarith
  have s01 := tri_sep F O hs H 0 1 _ _ _ hip L0 L1
  have s02 := tri_sep F O hs H 0 2 _ _ _ hip L0 L2
  have s21 := tri_sep F O hs H 2 1 _ _ _ hiq M2 M1
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact s01
  · exact s02
  · exact s01.symm
  · exact absurd rfl hij
  · exact s21.symm
  · exact s02.symm
  · exact s21
  · exact absurd rfl hij

/-! ### similarity of all tiles to the model `DAP` -/

/-- the standard frame -/
noncomputable def stdFrame : Frame where
  u := EuclideanSpace.single 0 1
  v := EuclideanSpace.single 1 1
  hu := by simp
  hv := by simp
  huv := by simp [EuclideanSpace.inner_single_left]

/-- the model triangle `DAP` -/
noncomputable def model {c b d p : ℝ} (H : Split c b d p) : Tri := tri stdFrame 0 (s := 1) one_ne_zero H 0

theorem tri_angles (F : Frame) (O : Plane) {s : ℝ} (hs : 0 < s) {c b d p : ℝ} (H : Split c b d p) (k v : Fin 3) :
    (model H).angleAt v = (tri F O hs.ne' H k).angleAt v := by
  have hr := rat_pos H k
  have key := angles_of_dists (tri F O hs.ne' H k) (model H) (Equiv.refl _)
    (k := s * Real.sqrt (rat c b d p k)) (mul_pos hs (Real.sqrt_pos.mpr hr)) (fun i j => by
      show dist (fr O F.u F.v s (V c b d p k i)) (fr O F.u F.v s (V c b d p k j))
        = s * Real.sqrt (rat c b d p k) * dist (fr 0 stdFrame.u stdFrame.v 1 (V c b d p 0 i))
            (fr 0 stdFrame.u stdFrame.v 1 (V c b d p 0 j))
      rw [dist_fr F O hs.le, dist_fr stdFrame 0 zero_le_one, d2_V H k i j, Real.sqrt_mul hr.le]
      ring) v
  exact key

/-- **the angle `DAP` is small when `p` is small**: `1 - cos(angle DAP) ≤ p / b` if the top base is at least `b/2` -/
theorem one_sub_cos_model {c b d p : ℝ} (H : Split c b d p) (ha2 : b / 2 ≤ b - 2 * d * c) :
    1 - Real.cos ((model H).angleAt 1) ≤ p / b := by
  have hp := H.hp
  have hb := H.hb
  have ha := H.ha
  have hqp : 0 < b - p := by have := H.lt; linarith
  have hq2 : b / 2 ≤ b - p := by have := H.hp2; linarith
  have law := EuclideanGeometry.dist_sq_eq_dist_sq_add_dist_sq_sub_two_mul_dist_mul_dist_mul_cos_angle
    ((model H).pts 2) ((model H).pts 1) ((model H).pts 0)
  have hang : (model H).angleAt 1 = EuclideanGeometry.angle ((model H).pts 2) ((model H).pts 1) ((model H).pts 0) := rfl
  rw [← hang] at law
  have hdist : ∀ i j : Fin 3, dist ((model H).pts i) ((model H).pts j) = Real.sqrt (d2 (V c b d p 0 i) (V c b d p 0 j)) := by
    intro i j
    show dist (fr 0 stdFrame.u stdFrame.v 1 (V c b d p 0 i)) (fr 0 stdFrame.u stdFrame.v 1 (V c b d p 0 j)) = _
    rw [dist_fr stdFrame 0 zero_le_one, one_mul]
  have e01 : d2 (V c b d p 0 0) (V c b d p 0 1) = p * (b - p) := by
    simp [V, d2]; linear_combination H.hq
  have e02 : d2 (V c b d p 0 0) (V c b d p 0 2) = p ^ 2 := by simp [V, d2]
  have e12 : d2 (V c b d p 0 1) (V c b d p 0 2) = p * (b - 2 * d * c) := by
    simp [V, d2]; linear_combination H.hq
  have x1 : dist ((model H).pts 2) ((model H).pts 0) = p := by
    rw [hdist, d2_comm, e02, Real.sqrt_sq hp.le]
  have x2 : dist ((model H).pts 2) ((model H).pts 1) = Real.sqrt p * Real.sqrt (b - 2 * d * c) := by
    rw [hdist, d2_comm, e12, Real.sqrt_mul hp.le]
  have x3 : dist ((model H).pts 0) ((model H).pts 1) = Real.sqrt p * Real.sqrt (b - p) := by
    rw [hdist, e01, Real.sqrt_mul hp.le]
  rw [x1, x2, x3] at law
  set A := Real.sqrt (b - 2 * d * c) with hA
  set Q := Real.sqrt (b - p) with hQ
  set R := Real.sqrt p with hR
  have A2 : A ^ 2 = b - 2 * d * c := Real.sq_sqrt ha.le
  have Q2 : Q ^ 2 = b - p := Real.sq_sqrt hqp.le
  have R2 : R ^ 2 = p := Real.sq_sqrt hp.le
  set C := Real.cos ((model H).angleAt 1) with hC
  have main : p = (b - 2 * d * c) + (b - p) - 2 * (A * Q) * C := by
    have : p * p = p * ((b - 2 * d * c) + (b - p) - 2 * (A * Q) * C) := by
      have e : R * A * (R * A) + R * Q * (R * Q) - 2 * (R * A) * (R * Q) * C = R ^ 2 * (A ^ 2 + Q ^ 2 - 2 * (A * Q) * C) := by ring
      rw [e, R2, A2, Q2] at law
      exact law
    exact mul_left_cancel₀ hp.ne' this
  have hAQ : b / 2 ≤ A * Q := by
    have h1 : Real.sqrt (b / 2) ≤ A := Real.sqrt_le_sqrt ha2
    have h2 : Real.sqrt (b / 2) ≤ Q := Real.sqrt_le_sqrt hq2
    have h3 : Real.sqrt (b / 2) * Real.sqrt (b / 2) = b / 2 := Real.mul_self_sqrt (by linarith)
    calc b / 2 = Real.sqrt (b / 2) * Real.sqrt (b / 2) := h3.symm
      _ ≤ A * Q := mul_le_mul h1 h2 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hC1 : C ≤ 1 := Real.cos_le_one _
  have h2 : 2 * (A * Q) * (1 - C) ≤ p := by
    have : 2 * (A * Q) * (1 - C) = p - (A - Q) ^ 2 := by
      have : (A - Q) ^ 2 = A ^ 2 + Q ^ 2 - 2 * (A * Q) := by ring
      rw [this, A2, Q2]; linear_combination (-1 : ℝ) * main
    rw [this]; nlinarith [sq_nonneg (A - Q)]
  have h3 : b * (1 - C) ≤ p := by
    have : b * (1 - C) ≤ 2 * (A * Q) * (1 - C) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith
  rw [le_div_iff₀ hb]; linarith

end Erdos634.Draft.Wk79
