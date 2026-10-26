import Erdos634.Draft.L95CL22Gen
import Erdos634.Draft.L95CGlue
import Erdos634.Draft.L95CMirror

/-!
# L95C Strips: the strip subdivision of Lemma 2.2(ii) when `CE > DC` (Stage C1, 2026-10-26)

NOTE / UNAUDITED.  Credit: Laczkovich (Discrete Math. 140 (1995) 79-94, Lemma 2.2(ii)), Beeson, Beeson-Zhang, Zhang, Roșu, Paliy, Herdt, Mihaletzky.
Set-level formulation: `TilesTrap a b g K` says `K` is the union of finitely many pieces with pairwise disjoint interiors, each piece a tile copy (`SimTo a b g`, a hull of
three points) or a parallelogram (hull of four points `x y z w` with `z - w = y - x`).  The base case (`L95CL22Gen`) gives `TilesTrap` for the trapezoid
with `CE < DC`; translation and stacking (`union_tiles`, via `L95CGlue.horiz_sep_interior`) give the strip case by induction on the number of strips.
-/

namespace Erdos634.L95C.Strips

open Erdos634.Geometry Erdos634.CertCoord Erdos634.CertGeom Erdos634.L95C.Gen Erdos634.L95C.L22

/-- A piece: a tile copy (squared sides proportional to `a, b, g`) or a parallelogram. -/
def Piece (a b g : ℝ) (S : Set Plane) : Prop :=
  (∃ x y z : P2, SimTo a b g x y z ∧ S = convexHull ℝ {pt x, pt y, pt z}) ∨
  (∃ x y z w : P2, S = convexHull ℝ {pt x, pt y, pt z, pt w} ∧ z.1 - w.1 = y.1 - x.1 ∧ z.2 - w.2 = y.2 - x.2 ∧ D3 x y w ≠ 0)

def TilesTrap (a b g : ℝ) (K : Set Plane) : Prop :=
  ∃ (n : ℕ) (S : Fin n → Set Plane), (⋃ i, S i) = K ∧
    (Pairwise fun i j => Disjoint (interior (S i)) (interior (S j))) ∧ ∀ i, Piece a b g (S i)

theorem D3_Fn_pos (P : Par) : 0 < D3 (L22_A P) (L22_F P) (L22_D P) := by
  have h1 : (L22_F P).1 = P.fx := L22_F1 P
  have h2 : (L22_F P).2 = 0 := L22_Fy P
  have hD : (L22_D P).2 = P.sa * P.sb * P.q * P.sg := by
    simp only [L22_D, Par.sg]; ring
  have hA1 : (L22_A P).1 = 0 := by simp [L22_A]
  have hA2 : (L22_A P).2 = 0 := by simp [L22_A]
  have hfx := P.fx_pos
  have hs := P.hsa; have hb := P.hsb; have hq := P.hq; have hg := P.sg_pos
  simp only [D3, det3, h1, h2, hD, hA1, hA2]
  have : 0 < P.fx * (P.sa * P.sb * P.q * P.sg) := by positivity
  nlinarith

theorem D3_FED_pos (P : Par) : 0 < D3 (L22_F P) (L22_E P) (L22_D P) := by
  have h1 : (L22_F P).1 = P.fx := L22_F1 P
  have h2 : (L22_F P).2 = 0 := L22_Fy P
  have hD : (L22_D P).2 = P.sa * P.sb * P.q * P.sg := by
    simp only [L22_D, Par.sg]; ring
  have hE2 : (L22_E P).2 = (L22_D P).2 := L22_EDy P
  have hp1 := L22_par1 P
  have hA1 : (L22_A P).1 = 0 := by simp [L22_A]
  have hfx := P.fx_pos
  have hs := P.hsa; have hb := P.hsb; have hq := P.hq; have hg := P.sg_pos
  simp only [D3, det3, h1, h2, hE2]
  rw [hA1] at hp1
  have : 0 < P.fx * (P.sa * P.sb * P.q * P.sg) := by positivity
  rw [hD] at *
  nlinarith

theorem base_tiles (P : Par) : TilesTrap (P.sa ^ 2) (P.sb ^ 2) (P.sg ^ 2) (L22_K P) := by
  obtain ⟨hcov, hd⟩ := L22_tiling P
  have d : ∀ i j : Fin 4, i ≠ j → Disjoint (interior (L22_tl P i).carrier) (interior (L22_tl P j).carrier) :=
    fun i j h => hd h
  have c2 : (L22_tl P 2).carrier ∪ (L22_tl P 3).carrier = convexHull ℝ {pt (L22_A P), pt (L22_F P), pt (L22_E P), pt (L22_D P)} :=
    (hull_quad_eq (L22_pos P 2) (L22_pos P 3) (D3_Fn_pos P).le (D3_FED_pos P).le).symm
  refine ⟨3, ![(L22_tl P 0).carrier, (L22_tl P 1).carrier, (L22_tl P 2).carrier ∪ (L22_tl P 3).carrier], ?_, ?_, ?_⟩
  · rw [← hcov]
    ext x
    simp only [Set.mem_iUnion, Set.mem_union, Fin.exists_fin_succ]
    try simp [Fin.exists_fin_succ]
    try tauto
  · have hcl2 : IsClosed (L22_tl P 2).carrier := (L22_tl P 2).isCompact.isClosed
    apply pairwise_of_lt
    intro i j hij
    fin_cases i <;> fin_cases j <;> first
      | exact absurd hij (by decide)
      | exact d _ _ (by decide)
      | exact (disjoint_interior_union' hcl2 (d 2 0 (by decide)) (d 3 0 (by decide))).symm
      | exact (disjoint_interior_union' hcl2 (d 2 1 (by decide)) (d 3 1 (by decide))).symm
  · intro i
    fin_cases i
    · left
      refine ⟨L22_E P, L22_B P, L22_C P, L22_sim0 P, ?_⟩
      show (L22_tl P 0).carrier = _
      rw [L22_tl, carrier_tri]
      congr 1; ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    · left
      refine ⟨L22_B P, L22_F P, L22_E P, L22_sim1 P, ?_⟩
      show (L22_tl P 1).carrier = _
      rw [L22_tl, carrier_tri]
      congr 1; ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    · right
      refine ⟨L22_A P, L22_F P, L22_E P, L22_D P, ?_, ?_, ?_, (D3_Fn_pos P).ne'⟩
      · exact c2.symm ▸ rfl
      · have := L22_par1 P; linarith
      · have := L22_par2 P; linarith

/-! ## Stacking and translation -/

theorem pt_add (v x : P2) : pt (v + x) = pt v + pt x := by
  ext i
  fin_cases i <;> simp [pt, mkPt_zero, mkPt_one]

theorem hull_shift (w : Plane) (s : Set Plane) :
    (fun z => w + z) '' convexHull ℝ s = convexHull ℝ ((fun z => w + z) '' s) := by
  have := AffineMap.image_convexHull (AffineEquiv.constVAdd ℝ Plane w).toAffineMap s
  simpa [AffineEquiv.constVAdd, vadd_eq_add] using this

theorem piece_shift (a b g : ℝ) (v : P2) (S : Set Plane) (h : Piece a b g S) :
    Piece a b g ((fun z => pt v + z) '' S) := by
  rcases h with ⟨x, y, z, hs, rfl⟩ | ⟨x, y, z, w, rfl, h1, h2, h3⟩
  · left
    refine ⟨v + x, v + y, v + z, ?_, ?_⟩
    · obtain ⟨h0, h1, h2, h3⟩ := hs
      refine ⟨h0, ?_, ?_, ?_⟩ <;> simp only [dsq, Prod.fst_add, Prod.snd_add] at * <;> nlinarith
    · rw [hull_shift]
      congr 1
      ext q
      simp only [Set.image_insert_eq, Set.image_singleton, pt_add]
  · right
    refine ⟨v + x, v + y, v + z, v + w, ?_, ?_, ?_, ?_⟩
    · rw [hull_shift]
      congr 1
      ext q
      simp only [Set.image_insert_eq, Set.image_singleton, pt_add]
    · simp only [Prod.fst_add]; linarith
    · simp only [Prod.snd_add]; linarith
    · intro hh; apply h3; simp only [D3, det3, Prod.fst_add, Prod.snd_add] at hh ⊢; nlinarith

theorem tiles_shift (a b g : ℝ) (v : P2) (K : Set Plane) (h : TilesTrap a b g K) :
    TilesTrap a b g ((fun z => pt v + z) '' K) := by
  obtain ⟨n, S, hcov, hd, hp⟩ := h
  obtain ⟨hc', hd'⟩ := tiling_image (Homeomorph.addLeft (pt v)) S K hcov hd
  refine ⟨n, fun i => (fun z => pt v + z) '' S i, ?_, ?_, fun i => piece_shift a b g v _ (hp i)⟩
  · exact hc'
  · exact hd'

theorem tiles_union (a b g : ℝ) (K1 K2 : Set Plane) (c : ℝ) (h1 : TilesTrap a b g K1) (h2 : TilesTrap a b g K2)
    (hK1 : ∀ x ∈ K1, x 1 ≤ c) (hK2 : ∀ x ∈ K2, c ≤ x 1) : TilesTrap a b g (K1 ∪ K2) := by
  obtain ⟨n1, S1, c1, d1, p1⟩ := h1
  obtain ⟨n2, S2, c2, d2, p2⟩ := h2
  have s1 : ∀ i, S1 i ⊆ K1 := fun i => c1 ▸ Set.subset_iUnion S1 i
  have s2 : ∀ i, S2 i ⊆ K2 := fun i => c2 ▸ Set.subset_iUnion S2 i
  refine ⟨n1 + n2, Fin.append S1 S2, ?_, ?_, ?_⟩
  · ext x
    simp only [Set.mem_iUnion, Set.mem_union]
    constructor
    · rintro ⟨i, hi⟩
      refine Fin.addCases (fun j hj => ?_) (fun j hj => ?_) i hi
      · left; rw [← c1]; exact Set.mem_iUnion.mpr ⟨j, by simpa using hj⟩
      · right; rw [← c2]; exact Set.mem_iUnion.mpr ⟨j, by simpa using hj⟩
    · rintro (h | h)
      · rw [← c1] at h; obtain ⟨j, hj⟩ := Set.mem_iUnion.mp h; exact ⟨Fin.castAdd n2 j, by simpa using hj⟩
      · rw [← c2] at h; obtain ⟨j, hj⟩ := Set.mem_iUnion.mp h; exact ⟨Fin.natAdd n1 j, by simpa using hj⟩
  · intro i j
    refine Fin.addCases (fun a => ?_) (fun a => ?_) i <;> refine Fin.addCases (fun b => ?_) (fun b => ?_) j <;> intro hij
    · simp only [Fin.append_left]
      exact d1 (fun h => hij (by rw [h]))
    · simp only [Fin.append_left, Fin.append_right]
      exact horiz_sep_interior c (fun x hx => hK1 x (s1 a hx)) (fun x hx => hK2 x (s2 b hx))
    · simp only [Fin.append_left, Fin.append_right]
      exact (horiz_sep_interior c (fun x hx => hK1 x (s1 b hx)) (fun x hx => hK2 x (s2 a hx))).symm
    · simp only [Fin.append_right]
      exact d2 (fun h => hij (by rw [h]))
  · intro i
    refine Fin.addCases (fun a => ?_) (fun a => ?_) i
    · simpa using p1 a
    · simpa using p2 a

/-! ## The split of a stacked trapezoid -/

/-- The trapezoid with bottom width `m`, scale `k`, and edge data `c1` (right slant), `dx` (left slant), `h` (height per unit). -/
def T (c1 dx h m k : ℝ) : Set Plane := QuadSet (0, 0) (m, 0) (m - k * c1, k * h) (k * dx, k * h)

theorem mem_T {c1 dx h m k : ℝ} {x : Plane} :
    x ∈ T c1 dx h m k ↔ 0 ≤ m * x 1 ∧ 0 ≤ (-(k * c1)) * x 1 - (x 0 - m) * (k * h) ∧
      0 ≤ (m - k * c1 - k * dx) * (k * h - x 1) ∧ 0 ≤ (k * h) * x 0 - (k * dx) * x 1 := by
  simp only [T, QuadSet, Set.mem_setOf_eq, D3, det3, xy]
  constructor <;> rintro ⟨a, b, c, d⟩ <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith

theorem xy_shift (v : P2) (z : Plane) : (pt v + z) 0 = v.1 + z 0 ∧ (pt v + z) 1 = v.2 + z 1 := by
  constructor <;> simp [pt, mkPt_zero, mkPt_one]

theorem trap_split (c1 dx h m r : ℝ) (hr : 0 < r) (hh : 0 < h) (hm : 0 < m) (hw1 : 0 < m - c1 - dx)
    (hwQ : 0 < m - (r + 1) * (c1 + dx)) :
    T c1 dx h m (r + 1) = T c1 dx h m 1 ∪ ((fun z => pt (dx, h) + z) '' T c1 dx h (m - c1 - dx) r) := by
  ext x
  simp only [Set.mem_union, Set.mem_image, mem_T]
  constructor
  · rintro ⟨a1, a2, a3, a4⟩
    by_cases hy : x 1 ≤ h
    · left
      refine ⟨a1, ?_, ?_, ?_⟩
      · nlinarith
      · nlinarith
      · nlinarith
    · right
      push Not at hy
      refine ⟨x - pt (dx, h), ?_, ?_⟩
      · have e0 : (x - pt (dx, h)) 0 = x 0 - dx := by simp [pt, mkPt_zero]
        have e1 : (x - pt (dx, h)) 1 = x 1 - h := by simp [pt, mkPt_one]
        rw [e0, e1]
        refine ⟨?_, ?_, ?_, ?_⟩
        · nlinarith
        · nlinarith
        · nlinarith
        · nlinarith
      · abel
  · rintro (⟨a1, a2, a3, a4⟩ | ⟨z, ⟨b1, b2, b3, b4⟩, rfl⟩)
    · refine ⟨a1, ?_, ?_, ?_⟩
      · nlinarith
      · have hy : x 1 ≤ h := by
          by_contra hc; push Not at hc
          nlinarith [mul_pos hw1 (sub_pos.mpr hc)]
        have hq : 0 < m - (r + 1) * c1 - (r + 1) * dx := by nlinarith
        have h2 : 0 ≤ (r + 1) * h - x 1 := by nlinarith
        exact mul_nonneg hq.le h2
      · nlinarith
    · obtain ⟨e0, e1⟩ := xy_shift (dx, h) z
      simp only at e0 e1
      have hz : 0 ≤ z 1 := by
        by_contra hc; push Not at hc
        nlinarith [mul_pos hw1 (neg_pos.mpr hc)]
      rw [e0, e1]
      refine ⟨?_, ?_, ?_, ?_⟩
      · nlinarith
      · nlinarith
      · nlinarith
      · nlinarith

/-! ## Induction on the number of strips -/

/-- Slant data of a strip of leg `δ` for the angle data of `P0`. -/
noncomputable def c1of (P0 : Par) (δ : ℝ) : ℝ := P0.sa * P0.sb * δ * (P0.ca * P0.cb - P0.sa * P0.sb)
noncomputable def dxof (P0 : Par) (δ : ℝ) : ℝ := P0.sa * δ * P0.sg * P0.cb
noncomputable def hof (P0 : Par) (δ : ℝ) : ℝ := P0.sa * P0.sb * δ * P0.sg

theorem K_eq (P : Par) :
    L22_K P = T (c1of P P.q) (dxof P P.q) (hof P P.q) (P.p * P.sa * P.sb) 1 := by
  unfold L22_K T c1of dxof hof
  have hA : L22_A P = ((0 : ℝ), (0 : ℝ)) := by simp [L22_A]
  have hB : L22_B P = (P.p * P.sa * P.sb, (0 : ℝ)) := by simp [L22_B]
  have hC : L22_C P = (P.p * P.sa * P.sb - 1 * (P.sa * P.sb * P.q * (P.ca * P.cb - P.sa * P.sb)),
      1 * (P.sa * P.sb * P.q * P.sg)) := by
    refine Prod.ext ?_ ?_ <;> simp only [L22_C, Par.sg, Par.fx, Par.w, Par.hh, Par.u] <;> ring
  have hD : L22_D P = (1 * (P.sa * P.q * P.sg * P.cb), 1 * (P.sa * P.sb * P.q * P.sg)) := by
    refine Prod.ext ?_ ?_ <;> simp only [L22_D, Par.sg, Par.fx, Par.w, Par.hh, Par.u] <;> ring
  rw [hA, hB, hC, hD]

theorem fx_real (sa ca sb cb p q : ℝ) (hB : cb ^ 2 + sb ^ 2 = 1) :
    p * sa * sb - 2 * ca * cb * q * sa * sb + 2 * q * sa ^ 2 * sb ^ 2 - q * sa ^ 2 - q * sb ^ 2 =
      p * sa * sb - (sa * sb * q * (ca * cb - sa * sb) + sa * q * (sa * cb + ca * sb) * cb) - q * sb ^ 2 := by
  linear_combination (q * sa ^ 2) * hB

/-- Strip-tiling hypothesis: widths stay above `δ sb^2`. -/
def Hyp (P0 : Par) (δ : ℝ) (r : ℕ) (m : ℝ) : Prop :=
  0 < m ∧ ∀ j : ℕ, 1 ≤ j → j ≤ r → δ * P0.sb ^ 2 < m - j * (c1of P0 δ + dxof P0 δ)

theorem strip_base (P0 : Par) (δ : ℝ) (hδ : 0 < δ) (m : ℝ) (hm : 0 < m) (hw : δ * P0.sb ^ 2 < m - (c1of P0 δ + dxof P0 δ)) :
    TilesTrap (P0.sa ^ 2) (P0.sb ^ 2) (P0.sg ^ 2) (T (c1of P0 δ) (dxof P0 δ) (hof P0 δ) m 1) := by
  have hsb := P0.hsb; have hsa := P0.hsa
  have hp : 0 < m / (P0.sa * P0.sb) := by positivity
  have hpm : m / (P0.sa * P0.sb) * P0.sa * P0.sb = m := by field_simp
  have hfx : 0 < m / (P0.sa * P0.sb) * P0.sa * P0.sb - 2 * P0.ca * P0.cb * δ * P0.sa * P0.sb + 2 * δ * P0.sa ^ 2 * P0.sb ^ 2
      - δ * P0.sa ^ 2 - δ * P0.sb ^ 2 := by
    rw [fx_real P0.sa P0.ca P0.sb P0.cb _ δ P0.hB, hpm]
    unfold c1of dxof Par.sg at hw
    linarith
  let P : Par := { P0 with p := m / (P0.sa * P0.sb), q := δ, hp := hp, hq := hδ, hfx := hfx }
  have := base_tiles P
  have hK := K_eq P
  have e1 : c1of P P.q = c1of P0 δ := rfl
  have e2 : dxof P P.q = dxof P0 δ := rfl
  have e3 : hof P P.q = hof P0 δ := rfl
  have e4 : P.p * P.sa * P.sb = m := hpm
  rw [e1, e2, e3, e4] at hK
  rw [hK] at this
  exact this

theorem hof_pos (P0 : Par) (δ : ℝ) (hδ : 0 < δ) : 0 < hof P0 δ := by
  have := P0.hsa; have := P0.hsb; have := P0.sg_pos
  unfold hof; positivity

theorem strips_ind (P0 : Par) (δ : ℝ) (hδ : 0 < δ) :
    ∀ r : ℕ, 1 ≤ r → ∀ m : ℝ, Hyp P0 δ r m →
      TilesTrap (P0.sa ^ 2) (P0.sb ^ 2) (P0.sg ^ 2) (T (c1of P0 δ) (dxof P0 δ) (hof P0 δ) m (r : ℝ)) := by
  have hsb2 : 0 < δ * P0.sb ^ 2 := by have := P0.hsb; positivity
  intro r hr
  induction r, hr using Nat.le_induction with
  | base =>
    intro m ⟨hm, hj⟩
    have h1 := hj 1 le_rfl le_rfl
    simp only [Nat.cast_one, one_mul] at h1 ⊢
    exact strip_base P0 δ hδ m hm h1
  | succ r hr ih =>
    intro m ⟨hm, hj⟩
    set ξ := c1of P0 δ + dxof P0 δ with hξ
    have h1 := hj 1 (le_refl 1) (by omega)
    simp only [Nat.cast_one, one_mul] at h1
    have hm' : 0 < m - c1of P0 δ - dxof P0 δ := by linarith
    have hQ := hj (r + 1) (by omega) le_rfl
    have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
    have hwQ : 0 < m - ((r : ℝ) + 1) * (c1of P0 δ + dxof P0 δ) := by
      push_cast at hQ; linarith
    have hh := hof_pos P0 δ hδ
    have hsplit := trap_split (c1of P0 δ) (dxof P0 δ) (hof P0 δ) m r hr0 hh hm hm' hwQ
    have hcast : ((r + 1 : ℕ) : ℝ) = (r : ℝ) + 1 := by push_cast; ring
    rw [hcast, hsplit]
    have hbase : TilesTrap (P0.sa ^ 2) (P0.sb ^ 2) (P0.sg ^ 2) (T (c1of P0 δ) (dxof P0 δ) (hof P0 δ) m 1) :=
      strip_base P0 δ hδ m hm h1
    have hhyp : Hyp P0 δ r (m - c1of P0 δ - dxof P0 δ) := by
      refine ⟨hm', fun j hj1 hjr => ?_⟩
      have := hj (j + 1) (by omega) (by omega)
      push_cast at this
      linarith
    have hup := tiles_shift (P0.sa ^ 2) (P0.sb ^ 2) (P0.sg ^ 2) (dxof P0 δ, hof P0 δ) _ (ih _ hhyp)
    refine tiles_union _ _ _ _ _ (hof P0 δ) hbase hup ?_ ?_
    · intro x hx
      rw [mem_T] at hx
      obtain ⟨-, -, h3, -⟩ := hx
      by_contra hc
      push Not at hc
      nlinarith [mul_pos hm' (sub_pos.mpr hc)]
    · rintro x ⟨z, hz, rfl⟩
      rw [mem_T] at hz
      obtain ⟨hz1, -, -, -⟩ := hz
      have hz1' : 0 ≤ z 1 := by
        by_contra hc; push Not at hc
        nlinarith [mul_pos hm' (neg_pos.mpr hc)]
      obtain ⟨-, e1⟩ := xy_shift (dxof P0 δ, hof P0 δ) z
      simp only at e1
      rw [e1]; linarith

theorem quad_congr {A B C D A' B' C' D' : P2} (hA : A = A') (hB : B = B') (hC : C = C') (hD : D = D') :
    QuadSet A B C D = QuadSet A' B' C' D' := by subst hA hB hC hD; rfl

/-! ## The strip case in real angles -/

open Real in
/-- **Lemma 2.2(ii), the strip case `CE > DC` (and every other case with `DC > 0`), for all angles.**  `α, β > 0`, `α + β < π`, `p = AB > 0`, `q = BC > 0`, and `DC > 0`, i.e.
`q sin(α + 2β) < p sin β`.  There is `n >= 1` such that the trapezoid `A B C D` (coordinates scaled by `sin α sin β`: `A = (0,0)`, `B = (p sa sb, 0)`, `C = B + q sa sb (-cos(α+β), sin(α+β))`,
`D = (sa q sg cb, sa sb q sg)`) is the union of finitely many pieces with pairwise disjoint interiors, each a copy of the tile `(sin α, sin β, sin(α+β))` or a parallelogram
(`n` strips of leg `q/n`, each cut as in the base case `CE < DC`, which holds for large `n`). -/
theorem lemma22ii_strips_all_angles (α β p q : ℝ) (hα : 0 < α) (hβ : 0 < β) (hαβ : α + β < π) (hp : 0 < p) (hq : 0 < q)
    (hDC : q * sin (α + 2 * β) < p * sin β) :
    ∃ n : ℕ, 1 ≤ n ∧ TilesTrap (sin α ^ 2) (sin β ^ 2) (sin (α + β) ^ 2)
      (QuadSet (0, 0) (p * sin α * sin β, 0)
        (p * sin α * sin β - q * (sin α * sin β * cos (α + β)), q * (sin α * sin β * sin (α + β)))
        (sin α * q * sin (α + β) * cos β, q * (sin α * sin β * sin (α + β)))) := by
  have hsa : 0 < sin α := sin_pos_of_pos_of_lt_pi hα (by linarith)
  have hsb : 0 < sin β := sin_pos_of_pos_of_lt_pi hβ (by linarith)
  have hsg : 0 < sin (α + β) := sin_pos_of_pos_of_lt_pi (by linarith) hαβ
  obtain ⟨P0, h1, h2, h3, h4, -, -⟩ := exists_par α β (sin β / sin α + |sin (α + 2 * β)| / sin β + 1) 1 hα hβ hαβ
    (by positivity) one_pos (by
      have h5 : sin (α + 2 * β) / sin β ≤ |sin (α + 2 * β)| / sin β :=
        div_le_div_of_nonneg_right (le_abs_self _) hsb.le
      have h6 : 1 * sin β / sin α = sin β / sin α := by ring
      rw [h6]
      have : 1 * sin (α + 2 * β) / sin β = sin (α + 2 * β) / sin β := by ring
      rw [this]
      linarith)
  have hsg0 : P0.sg = sin (α + β) := by rw [Par.sg, h1, h2, h3, h4, sin_add]
  have hcab : P0.ca * P0.cb - P0.sa * P0.sb = cos (α + β) := by rw [h2, h4, h1, h3, cos_add]
  have hs3 : sin (α + 2 * β) = sin (α + β) * cos β + cos (α + β) * sin β := by
    rw [show α + 2 * β = (α + β) + β by ring, sin_add]
  set m : ℝ := p * sin α * sin β with hm
  set κ : ℝ := sin α * sin (α + 2 * β) with hκ
  have hmpos : 0 < m := by positivity
  have hwpos : 0 < m - q * κ := by
    have : m - q * κ = sin α * (p * sin β - q * sin (α + 2 * β)) := by rw [hm, hκ]; ring
    rw [this]; exact mul_pos hsa (by linarith)
  set μ : ℝ := min m (m - q * κ) with hμ
  have hμpos : 0 < μ := lt_min hmpos hwpos
  obtain ⟨n, hn⟩ := exists_nat_gt (q * sin β ^ 2 / μ)
  have hnpos : 0 < (n : ℝ) := lt_trans (by positivity) hn
  have hn1 : 1 ≤ n := by exact_mod_cast hnpos
  refine ⟨n, hn1, ?_⟩
  set δ : ℝ := q / n with hδ
  have hδpos : 0 < δ := by positivity
  have hcd : c1of P0 δ + dxof P0 δ = δ * κ := by
    unfold c1of dxof
    rw [hsg0, hcab, hκ, hs3, h1, h3, h4]
    ring
  have hHyp : Hyp P0 δ n m := by
    refine ⟨hmpos, fun j hj1 hjn => ?_⟩
    rw [hcd, h3]
    have hjn' : (j : ℝ) ≤ n := by exact_mod_cast hjn
    have hlow : μ ≤ m - j * (δ * κ) := by
      have hjδ : (j : ℝ) * δ ≤ q := by
        have : (j : ℝ) * (q / n) ≤ n * (q / n) := by
          apply mul_le_mul_of_nonneg_right hjn' (by positivity)
        rwa [mul_div_cancel₀ _ hnpos.ne'] at this
      have hjδ0 : 0 ≤ (j : ℝ) * δ := by positivity
      rcases le_total 0 κ with hk | hk
      · have : m - j * (δ * κ) ≥ m - q * κ := by nlinarith
        exact le_trans (min_le_right _ _) this
      · have : m - j * (δ * κ) ≥ m := by nlinarith
        exact le_trans (min_le_left _ _) this
    have : δ * sin β ^ 2 < μ := by
      have h7 : q * sin β ^ 2 / μ < n := hn
      rw [div_lt_iff₀ hμpos] at h7
      rw [hδ, div_mul_eq_mul_div, div_lt_iff₀ hnpos]
      linarith
    linarith
  have key := strips_ind P0 δ hδpos n hn1 m hHyp
  rw [h1, h3, hsg0] at key
  have hn0 : (n : ℝ) ≠ 0 := hnpos.ne'
  have hq' : q = n * δ := by rw [hδ]; field_simp
  have hEq : QuadSet (0, 0) (m, 0) (m - q * (sin α * sin β * cos (α + β)), q * (sin α * sin β * sin (α + β)))
      (sin α * q * sin (α + β) * cos β, q * (sin α * sin β * sin (α + β))) =
      T (c1of P0 δ) (dxof P0 δ) (hof P0 δ) m (n : ℝ) := by
    unfold T c1of dxof hof
    rw [hsg0, hcab, h1, h3, h4, hq']
    apply quad_congr <;> refine Prod.ext ?_ ?_ <;> simp only <;> ring
  rw [hEq]
  exact key

/-! ## Abstract induction (used for the isosceles strips) -/

def HypA (c1 dx : ℝ) (OK : ℝ → Prop) (r : ℕ) (m : ℝ) : Prop :=
  0 < m ∧ (∀ j : ℕ, 1 ≤ j → j ≤ r → 0 < m - j * (c1 + dx)) ∧ ∀ j : ℕ, j < r → OK (m - j * (c1 + dx))

theorem strips_ind_abs (a b g c1 dx h : ℝ) (hh : 0 < h) (OK : ℝ → Prop)
    (hbase : ∀ m, OK m → TilesTrap a b g (T c1 dx h m 1)) :
    ∀ r : ℕ, 1 ≤ r → ∀ m : ℝ, HypA c1 dx OK r m → TilesTrap a b g (T c1 dx h m (r : ℝ)) := by
  intro r hr
  induction r, hr using Nat.le_induction with
  | base =>
    intro m ⟨hm, hj, hok⟩
    have := hok 0 (by omega)
    simp only [Nat.cast_zero, zero_mul, sub_zero, Nat.cast_one] at this ⊢
    exact hbase m this
  | succ r hr ih =>
    intro m ⟨hm, hj, hok⟩
    have h1 := hj 1 (le_refl 1) (by omega)
    simp only [Nat.cast_one, one_mul] at h1
    have hm' : 0 < m - c1 - dx := by linarith
    have hQ := hj (r + 1) (by omega) le_rfl
    have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
    have hwQ : 0 < m - ((r : ℝ) + 1) * (c1 + dx) := by
      push_cast at hQ; linarith
    have hsplit := trap_split c1 dx h m r hr0 hh hm hm' hwQ
    have hcast : ((r + 1 : ℕ) : ℝ) = (r : ℝ) + 1 := by push_cast; ring
    rw [hcast, hsplit]
    have hbase1 : TilesTrap a b g (T c1 dx h m 1) := by
      have := hok 0 (by omega)
      simp only [Nat.cast_zero, zero_mul, sub_zero] at this
      exact hbase m this
    have hhyp : HypA c1 dx OK r (m - c1 - dx) := by
      refine ⟨hm', fun j hj1 hjr => ?_, fun j hjr => ?_⟩
      · have := hj (j + 1) (by omega) (by omega)
        push_cast at this
        linarith
      · have := hok (j + 1) (by omega)
        push_cast at this
        have e : m - c1 - dx - (j : ℝ) * (c1 + dx) = m - ((j : ℝ) + 1) * (c1 + dx) := by ring
        rw [e]; exact this
    have hup := tiles_shift a b g (dx, h) _ (ih _ hhyp)
    refine tiles_union _ _ _ _ _ h hbase1 hup ?_ ?_
    · intro x hx
      rw [mem_T] at hx
      obtain ⟨-, -, h3, -⟩ := hx
      by_contra hc
      push Not at hc
      nlinarith [mul_pos hm' (sub_pos.mpr hc)]
    · rintro x ⟨z, hz, rfl⟩
      rw [mem_T] at hz
      obtain ⟨hz1, -, -, -⟩ := hz
      have hz1' : 0 ≤ z 1 := by
        by_contra hc; push Not at hc
        nlinarith [mul_pos hm' (neg_pos.mpr hc)]
      obtain ⟨-, e1⟩ := xy_shift (dx, h) z
      simp only at e1
      rw [e1]; linarith

/-! ## The isosceles trapezoid of Lemma 2.2(iii) -/

theorem iso_base (P : Par) : TilesTrap (P.sa ^ 2) (P.sb ^ 2) (P.sg ^ 2) (L22I_K P) := by
  obtain ⟨hcov, hd⟩ := L22I_tiling P
  have d : ∀ i j : Fin 5, i ≠ j → Disjoint (interior (L22I_tl P i).carrier) (interior (L22I_tl P j).carrier) :=
    fun i j h => hd h
  have c3 : (L22I_tl P 3).carrier ∪ (L22I_tl P 4).carrier = convexHull ℝ {pt (L22_A P), pt (L22_F P), pt (L22_E P), pt (L22_D P)} :=
    (hull_quad_eq (L22I_pos P 3) (L22I_pos P 4) (D3_Fn_pos P).le (D3_FED_pos P).le).symm
  refine ⟨4, ![(L22I_tl P 0).carrier, (L22I_tl P 1).carrier, (L22I_tl P 2).carrier,
    (L22I_tl P 3).carrier ∪ (L22I_tl P 4).carrier], ?_, ?_, ?_⟩
  · rw [← hcov]
    ext x
    simp only [Set.mem_iUnion, Set.mem_union, Fin.exists_fin_succ]
    try simp [Fin.exists_fin_succ]
    try tauto
  · have hcl3 : IsClosed (L22I_tl P 3).carrier := (L22I_tl P 3).isCompact.isClosed
    apply pairwise_of_lt
    intro i j hij
    fin_cases i <;> fin_cases j <;> first
      | exact absurd hij (by decide)
      | exact d _ _ (by decide)
      | exact (disjoint_interior_union' hcl3 (d 3 0 (by decide)) (d 4 0 (by decide))).symm
      | exact (disjoint_interior_union' hcl3 (d 3 1 (by decide)) (d 4 1 (by decide))).symm
      | exact (disjoint_interior_union' hcl3 (d 3 2 (by decide)) (d 4 2 (by decide))).symm
  · intro i
    fin_cases i
    · left
      refine ⟨L22_C P, L22_H P, L22_B P, L22I_sim P, ?_⟩
      show (L22I_tl P 0).carrier = _
      rw [L22I_tl, carrier_tri]
      congr 1; ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    · left
      refine ⟨L22_E P, L22_B P, L22_C P, L22_sim0 P, ?_⟩
      show (L22I_tl P 1).carrier = _
      rw [L22I_tl, carrier_tri]
      congr 1; ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    · left
      refine ⟨L22_B P, L22_F P, L22_E P, L22_sim1 P, ?_⟩
      show (L22I_tl P 2).carrier = _
      rw [L22I_tl, carrier_tri]
      congr 1; ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    · right
      refine ⟨L22_A P, L22_F P, L22_E P, L22_D P, ?_, ?_, ?_, (D3_Fn_pos P).ne'⟩
      · exact c3.symm ▸ rfl
      · have := L22_par1 P; linarith
      · have := L22_par2 P; linarith

theorem iso_K_eq (P : Par) :
    L22I_K P = T (dxof P P.q) (dxof P P.q) (hof P P.q) (P.p * P.sa * P.sb + P.q * P.sa ^ 2) 1 := by
  unfold L22I_K T dxof hof
  have hA : L22_A P = ((0 : ℝ), (0 : ℝ)) := by simp [L22_A]
  have hH : L22_H P = (P.p * P.sa * P.sb + P.q * P.sa ^ 2, (0 : ℝ)) := by simp [L22_H]
  have hC : L22_C P = (P.p * P.sa * P.sb + P.q * P.sa ^ 2 - 1 * (P.sa * P.q * P.sg * P.cb),
      1 * (P.sa * P.sb * P.q * P.sg)) := by
    refine Prod.ext ?_ ?_ <;> simp only [L22_C, Par.sg, Par.fx, Par.w, Par.hh, Par.u] <;> try ring
    linear_combination (P.q * P.sa ^ 2) * P.hB
  have hD : L22_D P = (1 * (P.sa * P.q * P.sg * P.cb), 1 * (P.sa * P.sb * P.q * P.sg)) := by
    refine Prod.ext ?_ ?_ <;> simp only [L22_D, Par.sg, Par.fx, Par.w, Par.hh, Par.u] <;> ring
  rw [hA, hH, hC, hD]

theorem iso_strip_base (P0 : Par) (δ : ℝ) (hδ : 0 < δ) (m : ℝ) (h1 : 0 < m - δ * P0.sa ^ 2)
    (h2 : δ * P0.sb ^ 2 < m - δ * P0.sa ^ 2 - (c1of P0 δ + dxof P0 δ)) :
    TilesTrap (P0.sa ^ 2) (P0.sb ^ 2) (P0.sg ^ 2) (T (dxof P0 δ) (dxof P0 δ) (hof P0 δ) m 1) := by
  have hsb := P0.hsb; have hsa := P0.hsa
  set mP : ℝ := m - δ * P0.sa ^ 2 with hmP
  have hp : 0 < mP / (P0.sa * P0.sb) := by positivity
  have hpm : mP / (P0.sa * P0.sb) * P0.sa * P0.sb = mP := by field_simp
  have hfx : 0 < mP / (P0.sa * P0.sb) * P0.sa * P0.sb - 2 * P0.ca * P0.cb * δ * P0.sa * P0.sb + 2 * δ * P0.sa ^ 2 * P0.sb ^ 2
      - δ * P0.sa ^ 2 - δ * P0.sb ^ 2 := by
    rw [fx_real P0.sa P0.ca P0.sb P0.cb _ δ P0.hB, hpm]
    unfold c1of dxof Par.sg at h2
    linarith
  let P : Par := { P0 with p := mP / (P0.sa * P0.sb), q := δ, hp := hp, hq := hδ, hfx := hfx }
  have := iso_base P
  have hK := iso_K_eq P
  have e2 : dxof P P.q = dxof P0 δ := rfl
  have e3 : hof P P.q = hof P0 δ := rfl
  have e4 : P.p * P.sa * P.sb + P.q * P.sa ^ 2 = m := by
    show mP / (P0.sa * P0.sb) * P0.sa * P0.sb + δ * P0.sa ^ 2 = m
    rw [hpm, hmP]; ring
  rw [e2, e3, e4] at hK
  rw [hK] at this
  exact this

open Real in
/-- **Lemma 2.2(iii), all cases with `DC > 0`, for all angles.**  The isosceles trapezoid `A H C D` (base `AH = p0`, legs `q0`, base angles `β`, top width `p0 - 2 q0 cos β > 0`; coordinates
scaled by `sin α sin β`) is, for some `n >= 1`, a union of finitely many pieces with pairwise disjoint interiors, each a tile copy `(sin α, sin β, sin(α+β))` or a parallelogram
(`n` isosceles strips, each cut as in the base case of (iii)). -/
theorem lemma22iii_strips_all_angles (α β p0 q0 : ℝ) (hα : 0 < α) (hβ : 0 < β) (hαβ : α + β < π) (hp0 : 0 < p0) (hq0 : 0 < q0)
    (hDC : 2 * q0 * cos β < p0) :
    ∃ n : ℕ, 1 ≤ n ∧ TilesTrap (sin α ^ 2) (sin β ^ 2) (sin (α + β) ^ 2)
      (QuadSet (0, 0) (p0 * sin α * sin β, 0)
        (p0 * sin α * sin β - q0 * sin α * sin β * cos β, q0 * sin α * sin β * sin β)
        (q0 * sin α * sin β * cos β, q0 * sin α * sin β * sin β)) := by
  have hsa : 0 < sin α := sin_pos_of_pos_of_lt_pi hα (by linarith)
  have hsb : 0 < sin β := sin_pos_of_pos_of_lt_pi hβ (by linarith)
  have hsg : 0 < sin (α + β) := sin_pos_of_pos_of_lt_pi (by linarith) hαβ
  obtain ⟨P0, h1, h2, h3, h4, -, -⟩ := exists_par α β (sin β / sin α + |sin (α + 2 * β)| / sin β + 1) 1 hα hβ hαβ
    (by positivity) one_pos (by
      have h5 : sin (α + 2 * β) / sin β ≤ |sin (α + 2 * β)| / sin β :=
        div_le_div_of_nonneg_right (le_abs_self _) hsb.le
      have h6 : 1 * sin β / sin α = sin β / sin α := by ring
      rw [h6]
      have : 1 * sin (α + 2 * β) / sin β = sin (α + 2 * β) / sin β := by ring
      rw [this]
      linarith)
  have hsg0 : P0.sg = sin (α + β) := by rw [Par.sg, h1, h2, h3, h4, sin_add]
  have hcab : P0.ca * P0.cb - P0.sa * P0.sb = cos (α + β) := by rw [h2, h4, h1, h3, cos_add]
  have hs3 : sin (α + 2 * β) = sin (α + β) * cos β + cos (α + β) * sin β := by
    rw [show α + 2 * β = (α + β) + β by ring, sin_add]
  set m : ℝ := p0 * sin α * sin β with hm
  set D2 : ℝ := 2 * sin α * sin β * q0 * cos β with hD2
  have hmpos : 0 < m := by positivity
  have hwpos : 0 < m - D2 := by
    have : m - D2 = sin α * sin β * (p0 - 2 * q0 * cos β) := by rw [hm, hD2]; ring
    rw [this]; have := mul_pos hsa hsb; nlinarith
  set μ : ℝ := min m (m - D2) with hμ
  have hμpos : 0 < μ := lt_min hmpos hwpos
  set C0 : ℝ := sin α ^ 2 + |sin α * sin (α + 2 * β)| + sin β ^ 2 with hC0
  have hC0pos : 0 < C0 := by positivity
  obtain ⟨n, hn⟩ := exists_nat_gt (q0 * sin β * C0 / (sin (α + β) * μ))
  have hnpos : 0 < (n : ℝ) := lt_trans (by positivity) hn
  have hn1 : 1 ≤ n := by exact_mod_cast hnpos
  refine ⟨n, hn1, ?_⟩
  set δ : ℝ := q0 * sin β / (n * sin (α + β)) with hδ
  have hδpos : 0 < δ := by positivity
  have hdx : dxof P0 δ = sin α * sin β * q0 * cos β / n := by
    unfold dxof; rw [hsg0, h1, h4, hδ]; field_simp
  have hκ : c1of P0 δ + dxof P0 δ = δ * (sin α * sin (α + 2 * β)) := by
    unfold c1of dxof
    rw [hsg0, hcab, hs3, h1, h3, h4]
    ring
  have hδC : δ * C0 < μ := by
    have h7 : q0 * sin β * C0 / (sin (α + β) * μ) < n := hn
    rw [div_lt_iff₀ (by positivity)] at h7
    rw [hδ, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  have hmj : ∀ j : ℕ, j ≤ n → μ ≤ m - j * (dxof P0 δ + dxof P0 δ) := by
    intro j hj
    have hjn : (j : ℝ) ≤ n := by exact_mod_cast hj
    have e : (j : ℝ) * (dxof P0 δ + dxof P0 δ) = ((j : ℝ) / n) * D2 := by
      rw [hdx, hD2]; field_simp; ring
    rw [e]
    have ht0 : 0 ≤ (j : ℝ) / n := by positivity
    have ht1 : (j : ℝ) / n ≤ 1 := by rw [div_le_one hnpos]; exact hjn
    rcases le_total 0 D2 with hk | hk
    · have h8 := mul_le_mul_of_nonneg_right ht1 hk
      have : m - D2 ≤ m - ((j : ℝ) / n) * D2 := by linarith
      exact le_trans (min_le_right _ _) this
    · have h8 := mul_nonpos_of_nonneg_of_nonpos ht0 hk
      have : m ≤ m - ((j : ℝ) / n) * D2 := by linarith
      exact le_trans (min_le_left _ _) this
  have hOK : ∀ x : ℝ, μ ≤ x → 0 < x - δ * P0.sa ^ 2 ∧ δ * P0.sb ^ 2 < x - δ * P0.sa ^ 2 - (c1of P0 δ + dxof P0 δ) := by
    intro x hx
    rw [hκ, h1, h3]
    have hC0e : δ * C0 = δ * sin α ^ 2 + δ * |sin α * sin (α + 2 * β)| + δ * sin β ^ 2 := by rw [hC0]; ring
    have hk1 := mul_nonneg hδpos.le (abs_nonneg (sin α * sin (α + 2 * β)))
    have hk2 := mul_nonneg hδpos.le (sq_nonneg (sin β))
    have hk3 := mul_le_mul_of_nonneg_left (le_abs_self (sin α * sin (α + 2 * β))) hδpos.le
    have hxg : δ * C0 < x := lt_of_lt_of_le hδC hx
    constructor <;> linarith
  have hh := hof_pos P0 δ hδpos
  have key := strips_ind_abs (P0.sa ^ 2) (P0.sb ^ 2) (P0.sg ^ 2) (dxof P0 δ) (dxof P0 δ) (hof P0 δ) hh
    (fun x => 0 < x - δ * P0.sa ^ 2 ∧ δ * P0.sb ^ 2 < x - δ * P0.sa ^ 2 - (c1of P0 δ + dxof P0 δ))
    (fun x hx => iso_strip_base P0 δ hδpos x hx.1 hx.2) n hn1 m
    ⟨hmpos, fun j _ hjn => by have := hmj j hjn; linarith, fun j hjn => hOK _ (hmj j hjn.le)⟩
  rw [h1, h3, hsg0] at key
  have hn0 : (n : ℝ) ≠ 0 := hnpos.ne'
  have hhn : (n : ℝ) * hof P0 δ = q0 * sin α * sin β * sin β := by
    unfold hof; rw [hsg0, h1, h3, hδ]; field_simp
  have hdn : (n : ℝ) * dxof P0 δ = q0 * sin α * sin β * cos β := by
    rw [hdx]; field_simp
  have hEq : QuadSet (0, 0) (m, 0) (m - q0 * sin α * sin β * cos β, q0 * sin α * sin β * sin β)
      (q0 * sin α * sin β * cos β, q0 * sin α * sin β * sin β) =
      T (dxof P0 δ) (dxof P0 δ) (hof P0 δ) m (n : ℝ) := by
    unfold T
    rw [hhn, hdn]
  rw [hEq]
  exact key

end Erdos634.L95C.Strips

#print axioms Erdos634.L95C.Strips.lemma22ii_strips_all_angles

#print axioms Erdos634.L95C.Strips.lemma22iii_strips_all_angles
