import Mathlib

/-!
# Beeson (arXiv 1206.1974 v7) Lemma 11.14 (boundary representations) and the arithmetic core of Theorem 11.15

NOTE, UNAUDITED.  Credit: Michael Beeson (arXiv 1206.1974 v7, Lemmas 11.2, 11.11, 11.12, 11.13, 11.14, Theorem 11.15),
Beeson-Rosu, Beeson-Zhang, Zhang, Laczkovich, Paliy.  Formalization debt, not progress on the /goal outcomes.

A *possible boundary tiling* (printed definition, p. 43) is a tile `(a,b,c) = (k^2, m^2-k^2, mk)` (Lemma 11.2, `gcd(k,m)=1`,
`k < m`; `m < 2k` is the triangle inequality `b < a + c`) together with integers `(p,q,r)`, `(u,v,w)` with
`X = pa+qb+rc`, `X^2 = N a b` (area equation), `X Y = N b c`, `Y = ua+vb+wc`, satisfying the Lemma 11.11 bound
`p+q+r < (N+1)/4`, Lemma 11.12 `m < N + (N+1)^2/16` and Lemma 11.13 `q, r >= 1`.
`pbt N (k,m,p,q,r,u,v,w)` encodes exactly this.  The GEOMETRIC inputs (a tiling gives such data: Lemmas 11.2, 11.11, 11.13) are
HYPOTHESES of `l11_14_of_tiling`; they are not proved here (Lemma 11.11 and 11.13 are geometric).

* `pbt_finite`: for each `N` the set of possible boundary tilings is finite (explicit boxes).
* `btFinset N`: the explicit finite set (the printed algorithm's output), `mem_btFinset`.
* `l11_14`: Lemma 11.14: there are a finite set `Δ` of tiles and, per tile, a finite set of representations such that every
  possible boundary tiling has its tile in `Δ` and its representation allowed.
* `l11_14_of_tiling`: the same for the data a tiling gives, with Lemmas 11.2/11.11/11.13 as explicit hypotheses.
* `hasPBT N`: a Boolean-valued bounded search (marked noncomputable only because of the instance path of `Finset.Icc`; the search is over an explicit finite box), with `hasPBT_iff` (the computable core of Theorem 11.15).
* Witness `wit_pbt_20`: `N = 20`, tile `(4,5,6)`, `(p,q,r)=(1,2,1)`, `(u,v,w)=(3,0,3)` (Beeson's remark: possible boundary
  tilings exist for N = 20).  `wit_l11_14_20`: instantiates `l11_14` there.
-/

namespace Erdos634.Draft.BeesonMap18f

/-- possible boundary tiling data `(k,m,p,q,r,u,v,w)` for `N`. -/
def pbt (N : ℤ) (x : ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) : Prop :=
  match x with
  | (k, m, p, q, r, u, v, w) =>
    0 < k ∧ k < m ∧ m < 2 * k ∧ Int.gcd k m = 1 ∧ 16 * m < 16 * N + (N + 1) ^ 2 ∧
    0 ≤ p ∧ 1 ≤ q ∧ 1 ≤ r ∧ 0 ≤ u ∧ 0 ≤ v ∧ 0 ≤ w ∧ 4 * (p + q + r) < N + 1 ∧
    (p * k ^ 2 + q * (m ^ 2 - k ^ 2) + r * (m * k)) ^ 2 = N * k ^ 2 * (m ^ 2 - k ^ 2) ∧
    (p * k ^ 2 + q * (m ^ 2 - k ^ 2) + r * (m * k)) * (u * k ^ 2 + v * (m ^ 2 - k ^ 2) + w * (m * k))
      = N * (m ^ 2 - k ^ 2) * (m * k)

instance (N : ℤ) : DecidablePred (pbt N) := fun x => by
  obtain ⟨k, m, p, q, r, u, v, w⟩ := x
  unfold pbt
  infer_instance

/-- box bounds for the search. -/
def bB (N : ℕ) : ℤ := 16 * N + (N + 1) ^ 2
def bC (N : ℕ) : ℤ := N * (bB N) ^ 4

/-- the explicit finite search box. -/
noncomputable def box (N : ℕ) : Finset (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) :=
  Finset.Icc (0 : ℤ) (bB N) ×ˢ Finset.Icc (0 : ℤ) (bB N) ×ˢ Finset.Icc (0 : ℤ) N ×ˢ Finset.Icc (0 : ℤ) N ×ˢ
    Finset.Icc (0 : ℤ) N ×ˢ Finset.Icc (0 : ℤ) (bC N) ×ˢ Finset.Icc (0 : ℤ) (bC N) ×ˢ Finset.Icc (0 : ℤ) (bC N)

/-- the finite set of possible boundary tilings (the output of the printed algorithm). -/
noncomputable def btFinset (N : ℕ) : Finset (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) := (box N).filter (pbt N)

theorem pbt_bounds {N : ℕ} {k m p q r u v w : ℤ} (h : pbt N (k, m, p, q, r, u, v, w)) :
    (k, m, p, q, r, u, v, w) ∈ box N := by
  obtain ⟨hk, hkm, hm2, -, hm, hp, hq, hr, hu, hv, hw, h11, hX, hXY⟩ := h
  have hB : m ≤ bB N := by unfold bB; linarith
  have hpN : p ≤ N := by linarith
  have hqN : q ≤ N := by linarith
  have hrN : r ≤ N := by linarith
  have hb1 : 1 ≤ m ^ 2 - k ^ 2 := by nlinarith
  have ha1 : 1 ≤ k ^ 2 := by nlinarith
  have hc1 : 1 ≤ m * k := by nlinarith
  set a := k ^ 2 with ha
  set b := m ^ 2 - k ^ 2 with hb
  set c := m * k with hc
  have hm0 : 0 < m := by omega
  have hbB : b ≤ (bB N) ^ 2 := by
    have : b ≤ m ^ 2 := by nlinarith
    calc b ≤ m ^ 2 := this
      _ ≤ (bB N) ^ 2 := by nlinarith
  have hcB : c ≤ (bB N) ^ 2 := by
    have : c ≤ m ^ 2 := by nlinarith
    calc c ≤ m ^ 2 := this
      _ ≤ (bB N) ^ 2 := by nlinarith
  have hX1 : 1 ≤ p * a + q * b + r * c := by
    have h1 : 0 ≤ p * a := mul_nonneg hp (by omega)
    have h2 : b ≤ q * b := le_mul_of_one_le_left (by omega) hq
    have h3 : 0 ≤ r * c := mul_nonneg (by omega) (by omega)
    linarith
  set Y := u * a + v * b + w * c with hY
  have hY0 : 0 ≤ Y := by
    have := mul_nonneg hu (show (0:ℤ) ≤ a by omega)
    have := mul_nonneg hv (show (0:ℤ) ≤ b by omega)
    have := mul_nonneg hw (show (0:ℤ) ≤ c by omega)
    linarith
  have hYle : Y ≤ N * b * c := by
    have : 1 * Y ≤ (p * a + q * b + r * c) * Y := mul_le_mul_of_nonneg_right hX1 hY0
    rw [one_mul, hXY] at this; exact this
  have hbc : b * c ≤ (bB N) ^ 4 := by
    have h0 : 0 ≤ b := by omega
    have h0' : 0 ≤ c := by omega
    calc b * c ≤ (bB N) ^ 2 * (bB N) ^ 2 := mul_le_mul hbB hcB h0' (by positivity)
      _ = (bB N) ^ 4 := by ring
  have hYC : Y ≤ bC N := by
    unfold bC
    calc Y ≤ N * b * c := hYle
      _ = N * (b * c) := by ring
      _ ≤ N * (bB N) ^ 4 := by
        apply mul_le_mul_of_nonneg_left hbc (by positivity)
  have hu' : u ≤ bC N := by
    have : u * a ≥ u := by have := mul_le_mul_of_nonneg_left ha1 hu; linarith
    have : v * b ≥ 0 := mul_nonneg hv (by omega)
    have : w * c ≥ 0 := mul_nonneg hw (by omega)
    linarith
  have hv' : v ≤ bC N := by
    have : v * b ≥ v := by have := mul_le_mul_of_nonneg_left hb1 hv; linarith
    have : u * a ≥ 0 := mul_nonneg hu (by omega)
    have : w * c ≥ 0 := mul_nonneg hw (by omega)
    linarith
  have hw' : w ≤ bC N := by
    have : w * c ≥ w := by have := mul_le_mul_of_nonneg_left hc1 hw; linarith
    have : u * a ≥ 0 := mul_nonneg hu (by omega)
    have : v * b ≥ 0 := mul_nonneg hv (by omega)
    linarith
  unfold box
  simp only [Finset.mem_product, Finset.mem_Icc]
  refine ⟨⟨by omega, by omega⟩, ⟨by omega, hB⟩, ⟨hp, hpN⟩, ⟨by omega, hqN⟩, ⟨by omega, hrN⟩, ⟨hu, hu'⟩, ⟨hv, hv'⟩, ⟨hw, hw'⟩⟩

theorem mem_btFinset {N : ℕ} {x : ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ} : x ∈ btFinset N ↔ pbt N x := by
  unfold btFinset
  rw [Finset.mem_filter]
  constructor
  · exact fun h => h.2
  · intro h
    obtain ⟨k, m, p, q, r, u, v, w⟩ := x
    exact ⟨pbt_bounds h, h⟩

theorem pbt_finite (N : ℕ) : {x | pbt N x}.Finite := by
  apply (btFinset N).finite_toSet.subset
  intro x hx
  exact mem_btFinset.mpr hx

/-- the tile of the data. -/
def tileOf (x : ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  (x.1 ^ 2, x.2.1 ^ 2 - x.1 ^ 2, x.2.1 * x.1)

/-- the boundary representations `((p,q,r),(u,v,w))` of the data. -/
def repOf (x : ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) : (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) :=
  ((x.2.2.1, x.2.2.2.1, x.2.2.2.2.1), (x.2.2.2.2.2.1, x.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2))

/-- **Lemma 11.14** (Beeson 1206.1974 v7): given `N`, there is a finite set `Δ` of tiles with integer sides
and, for each tile of `Δ`, a finite set of representations `X = pa+qb+rc`, `Y = ua+vb+wc`, such that every
possible boundary tiling (the data a tiling gives, see `l11_14_of_tiling`) has its tile in `Δ` and its representation allowed. -/
theorem l11_14 (N : ℕ) :
    ∃ (Δ : Finset (ℤ × ℤ × ℤ)) (R : (ℤ × ℤ × ℤ) → Finset ((ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ))),
      ∀ k m p q r u v w : ℤ, pbt N (k, m, p, q, r, u, v, w) →
        (k ^ 2, m ^ 2 - k ^ 2, m * k) ∈ Δ ∧
        ((p, q, r), (u, v, w)) ∈ R (k ^ 2, m ^ 2 - k ^ 2, m * k) := by
  classical
  refine ⟨(btFinset N).image tileOf,
    fun t => ((btFinset N).filter (fun x => tileOf x = t)).image repOf, ?_⟩
  intro k m p q r u v w h
  have hx : (k, m, p, q, r, u, v, w) ∈ btFinset N := mem_btFinset.mpr h
  refine ⟨Finset.mem_image.mpr ⟨(k, m, p, q, r, u, v, w), hx, rfl⟩, Finset.mem_image.mpr ⟨(k, m, p, q, r, u, v, w), ?_, rfl⟩⟩
  exact Finset.mem_filter.mpr ⟨hx, rfl⟩

/-- Lemma 11.14 for the data of an `N`-tiling, the geometric inputs as explicit hypotheses:
`h112`: Lemma 11.2 (tile `(k^2, m^2-k^2, mk)`, `gcd = 1`, `k < m`, triangle inequality `m < 2k`);
`h1111`: Lemma 11.11 bound `4(p+q+r) < N+1` on one side; `h1113`: Lemma 11.13 `q, r >= 1`;
`h1112`: Lemma 11.12 `16 m < 16N + (N+1)^2`; `hX, hA, hY`: boundary and area equations. -/
theorem l11_14_of_tiling (N : ℕ) (k m p q r u v w X Y : ℤ)
    (h112 : 0 < k ∧ k < m ∧ m < 2 * k ∧ Int.gcd k m = 1)
    (h1111 : 4 * (p + q + r) < N + 1 ∧ 0 ≤ p)
    (h1113 : 1 ≤ q ∧ 1 ≤ r)
    (h1112 : 16 * m < 16 * N + (N + 1) ^ 2)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (hX : X = p * k ^ 2 + q * (m ^ 2 - k ^ 2) + r * (m * k))
    (hA : X ^ 2 = N * k ^ 2 * (m ^ 2 - k ^ 2))
    (hY : Y = u * k ^ 2 + v * (m ^ 2 - k ^ 2) + w * (m * k))
    (hXY : X * Y = N * (m ^ 2 - k ^ 2) * (m * k)) :
    (k, m, p, q, r, u, v, w) ∈ btFinset N := by
  rw [mem_btFinset]
  subst hX hY
  exact ⟨h112.1, h112.2.1, h112.2.2.1, h112.2.2.2, h1112, h1111.2, h1113.1, h1113.2, hu, hv, hw, h1111.1, hA, hXY⟩

/-- computable core of Theorem 11.15: a bounded search for a possible boundary tiling. -/
noncomputable def hasPBT (N : ℕ) : Bool := decide ((btFinset N).Nonempty)

theorem hasPBT_iff (N : ℕ) : hasPBT N = true ↔ ∃ x, pbt N x := by
  unfold hasPBT
  rw [decide_eq_true_iff]
  constructor
  · rintro ⟨x, hx⟩; exact ⟨x, mem_btFinset.mp hx⟩
  · rintro ⟨x, hx⟩; exact ⟨x, mem_btFinset.mpr hx⟩

/-- witness: `N = 20`, tile `(4,5,6)` (`k=2, m=3`), `X = 20`, `Y = 30`. -/
theorem wit_pbt_20 : pbt 20 (2, 3, 1, 2, 1, 3, 0, 3) := by
  unfold pbt
  norm_num [Int.gcd]

theorem wit_l11_14_20 : hasPBT 20 = true ∧
    (4, 5, 6) = tileOf (2, 3, 1, 2, 1, 3, 0, 3) := by
  exact ⟨(hasPBT_iff 20).mpr ⟨_, wit_pbt_20⟩, by simp [tileOf]⟩

end Erdos634.Draft.BeesonMap18f

#print axioms Erdos634.Draft.BeesonMap18f.pbt_finite
#print axioms Erdos634.Draft.BeesonMap18f.l11_14
#print axioms Erdos634.Draft.BeesonMap18f.l11_14_of_tiling
#print axioms Erdos634.Draft.BeesonMap18f.hasPBT_iff
#print axioms Erdos634.Draft.BeesonMap18f.wit_pbt_20
#print axioms Erdos634.Draft.BeesonMap18f.wit_l11_14_20
