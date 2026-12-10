import Mathlib
import Erdos634.Draft.Wk27L12Core
import Erdos634.Draft.Wk27L12Chain
import Erdos634.Draft.Wk27L12Net

/-!
# Wk27L12Final: Laczkovich, Combinatorica 10 (1990), Lemma 12 (conjugate tilings), for a general (possibly non-convex) polygon, as printed (2026-11-22)

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  No label is raised by this file.
Credit: Miklos Laczkovich (Combinatorica 10 (1990), Section 2, Lemma 12 and its proof), Beeson-Zhang.

Printed Lemma 12.  "Let `P` be a polygon with vertices `V_1, ..., V_n` listed counterclockwise, decomposed into the non-overlapping triangles `Delta_j`; `U` the set of the vertices of the `Delta_j`, `phi : U -> R^2` a
collineation preserving the orientation of each `Delta_j`.  If the points `phi(V_i)` are the consecutive vertices of a polygon `P'`, then the triangles `Delta_j' = phi(Delta_j)` are non-overlapping and constitute a tiling of `P'`."

`laczkovich1990_lemma12` is this lemma, with the polygons `P`, `P'` as `SimpleLoop`s (the simple-polygon machinery of `Wk25*`, `LaczFormalDCG19*`; positively oriented = positive shoelace sum, injective vertices) and the triangles as the
counterclockwise triples `(a_j, b_j, c_j)` (`oriP > 0`), whose closed triangles have disjoint interiors and cover `loopRegion P`.  `phi` is any map `Plane -> Plane` that sends collinear triples of `U` to collinear triples
(including coincident points: `Collinear` of a set) and satisfies `oriP (phi a_j) (phi b_j) (phi c_j) >= 0` (orientation preserved or degenerate).  Conclusion: `Q = (phi V_i)` has winding values in `{0,1}` (so it is positively oriented),
the closed image triangles that are non-degenerate have pairwise disjoint interiors, and their union is `loopRegion Q`.
PROOF (the printed one, in full): the winding-number form of "the cycles `d Delta_j` add up to the cycle `d P`" (`horig_tw`: tiling + `W01` of `P`) is turned into the chain relation `FRel` (`horig_th`); the chain theorem
`Wk27L12Chain.chain_zero U (Wk27L12Net.netZero U)` shows that it annihilates every antisymmetric collinear-additive cochain, in particular `(x, y) -> th z (phi x) (phi y)` (this is where the collineation is used,
`cochain_image`), giving `sum_j twP (phi a_j, phi b_j, phi c_j) z = windP Q z` at generic `z` (`chain_image`); then `Wk27L12Core.lemma12_core` (all `twP >= 0`, so `Q` is positive, `sum <= 1`: non-overlap; the set where the sum is `1` is `Q`).
Hypotheses beyond the print: (i) the vertices of `P` belong to `U` (the print applies `phi` to `V_i`; automatic for a non-straight corner, not derived here), (ii) vertices of `Q` pairwise distinct (a polygon), (iii) the degenerate image
triangles are not claimed to lie in `P'` (the print's proof shows only that the non-degenerate ones tile `P'`).
-/

namespace Erdos634.Draft.Wk27L12Final

open scoped Classical Fin.NatCast
open Erdos634.Geometry Erdos634.CertCoord
open Erdos634.Draft.LaczFormal4 Erdos634.Draft.LaczFormal4E
open Erdos634.Draft.Wk25W01Aux (W01)
open Erdos634.Draft.Wk25Shoe (shoe)
open Erdos634.Draft.LaczFormal.WN (windP edgeSetP)
open Erdos634.Draft.Wk27L12Core Erdos634.Draft.Wk27L12Chain
local notation "tC" => Erdos634.Draft.LaczFormal.WN.toC

/-! ## collinear triples and `oriP` -/

theorem oriP_zero_of_collinear {a b c : Plane} (h : Collinear ℝ ({a, b, c} : Set Plane)) : oriP a b c = 0 := by
  rw [collinear_iff_of_mem (p₀ := a) (by simp)] at h
  obtain ⟨v, hv⟩ := h
  obtain ⟨r1, hb⟩ := hv b (by simp)
  obtain ⟨r2, hc⟩ := hv c (by simp)
  rw [hb, hc]
  unfold oriP
  simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

theorem collinear_of_oriP_zero {a b c : Plane} (h : oriP a b c = 0) : Collinear ℝ ({a, b, c} : Set Plane) := by
  by_cases hab : a = b
  · subst hab
    have : ({a, a, c} : Set Plane) = {a, c} := by simp
    rw [this]
    exact collinear_pair ℝ a c
  · obtain ⟨γ, hγ⟩ := Erdos634.Draft.Wk27L12Net.exists_lp hab h
    rw [collinear_iff_of_mem (p₀ := a) (by simp)]
    refine ⟨b - a, ?_⟩
    intro p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩
    · refine ⟨γ, ?_⟩
      rw [hγ]
      simp [Erdos634.Draft.Wk27L12Chain.lp, add_comm]

/-! ## the original winding relation -/

theorem twP_pos_cases {u v w z : Plane} (hpos : 0 < oriP u v w) (h1 : z ∉ Lset u v) (h2 : z ∉ Lset v w) (h3 : z ∉ Lset w u) :
    (twP u v w z = 1 ∧ z ∈ closedTri u v w ∧ z ∈ openTri u v w) ∨ (twP u v w z = 0 ∧ z ∉ closedTri u v w) := by
  rcases twP_cases u v w z hpos.le h1 h2 h3 with ⟨-, ⟨h, ho⟩ | h⟩ | ⟨h0, -⟩
  · exact Or.inl ⟨h, ⟨ho.1.le, ho.2.1.le, ho.2.2.le⟩, ho⟩
  · exact Or.inr h
  · exact absurd h0 hpos.ne'

theorem horig_tw {m N : ℕ} (P : SimpleLoop (m + 3)) (hinjP : Function.Injective P.v) (hccw : 0 < shoe P.v)
    (a b c : Fin N → Plane) (hpos : ∀ j, 0 < oriP (a j) (b j) (c j))
    (hcover : (⋃ j, closedTri (a j) (b j) (c j)) = loopRegion P)
    (hdisj : ∀ j k, j ≠ k → Disjoint (interior (closedTri (a j) (b j) (c j))) (interior (closedTri (a k) (b k) (c k))))
    (U : Finset Plane) (haU : ∀ j, a j ∈ U) (hbU : ∀ j, b j ∈ U) (hcU : ∀ j, c j ∈ U) (hPU : ∀ i, P.v i ∈ U) :
    ∀ w, GenP U w → ∑ j, twP (a j) (b j) (c j) w = windP P.v w := by
  intro w hw
  have hW : W01 P.v := Erdos634.Draft.Wk25ShoeW01.W01_of_shoe_pos (by omega) P hinjP hccw
  have hwe : w ∉ edgeSetP P.v := gen_not_edge P U hPU hw
  have hcases : ∀ j, (twP (a j) (b j) (c j) w = 1 ∧ w ∈ closedTri (a j) (b j) (c j) ∧ w ∈ openTri (a j) (b j) (c j)) ∨
      (twP (a j) (b j) (c j) w = 0 ∧ w ∉ closedTri (a j) (b j) (c j)) := fun j =>
    twP_pos_cases (hpos j) (hw _ (haU j) _ (hbU j)) (hw _ (hbU j) _ (hcU j)) (hw _ (hcU j) _ (haU j))
  by_cases hmem : w ∈ loopRegion P
  · have hne : windP P.v w ≠ 0 := Erdos634.Draft.LaczFormal4E.wind_ne_of_closure P.v w hwe hmem
    have h1 : windP P.v w = 1 := by
      rcases hW w hwe with h | h
      · exact absurd h hne
      · exact h
    rw [h1]
    rw [← hcover] at hmem
    obtain ⟨j0, hj0⟩ := Set.mem_iUnion.1 hmem
    have hj0' : twP (a j0) (b j0) (c j0) w = 1 ∧ w ∈ openTri (a j0) (b j0) (c j0) := by
      rcases hcases j0 with ⟨h, -, ho⟩ | ⟨-, hn⟩
      · exact ⟨h, ho⟩
      · exact absurd hj0 hn
    rw [Finset.sum_eq_single_of_mem j0 (Finset.mem_univ _) ?_]
    · exact hj0'.1
    · intro j _ hj
      rcases hcases j with ⟨-, -, hoj⟩ | ⟨h, -⟩
      · exfalso
        exact Set.disjoint_left.1 (hdisj j j0 hj) (by rw [interior_closedTri _ _ _ (hpos j)]; exact hoj)
          (by rw [interior_closedTri _ _ _ (hpos j0)]; exact hj0'.2)
      · exact h
  · have h0 : windP P.v w = 0 := by
      rcases hW w hwe with h | h
      · exact h
      · exfalso
        exact hmem (subset_closure ⟨hwe, by rw [h]; norm_num⟩)
    rw [h0]
    apply Finset.sum_eq_zero
    intro j _
    rcases hcases j with ⟨-, hc, -⟩ | ⟨h, -⟩
    · exfalso
      apply hmem
      rw [← hcover]
      exact Set.mem_iUnion.2 ⟨j, hc⟩
    · exact h

theorem two_pi_windP {n : ℕ} [NeZero n] (P : Fin n → Plane) (w : Plane) :
    2 * Real.pi * windP P w = ∑ i, th w (P i) (P (i + 1)) := by
  unfold Erdos634.Draft.LaczFormal.WN.windP Erdos634.Draft.LaczFormal.WN.wind Erdos634.Draft.LaczFormal.WN.turnSum
    Erdos634.Draft.LaczFormal.WN.angStep th
  have : (2 * Real.pi) ≠ 0 := by positivity
  field_simp

theorem horig_th {m N : ℕ} (P : SimpleLoop (m + 3)) (hinjP : Function.Injective P.v) (hccw : 0 < shoe P.v)
    (a b c : Fin N → Plane) (hpos : ∀ j, 0 < oriP (a j) (b j) (c j))
    (hcover : (⋃ j, closedTri (a j) (b j) (c j)) = loopRegion P)
    (hdisj : ∀ j k, j ≠ k → Disjoint (interior (closedTri (a j) (b j) (c j))) (interior (closedTri (a k) (b k) (c k))))
    (U : Finset Plane) (haU : ∀ j, a j ∈ U) (hbU : ∀ j, b j ∈ U) (hcU : ∀ j, c j ∈ U) (hPU : ∀ i, P.v i ∈ U) :
    ∀ w, GenP U w → ∑ j, (th w (a j) (b j) + th w (b j) (c j) + th w (c j) (a j)) = ∑ i, th w (P.v i) (P.v (i + 1)) := by
  intro w hw
  rw [← two_pi_windP, ← horig_tw P hinjP hccw a b c hpos hcover hdisj U haU hbU hcU hPU w hw, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun j _ => th_tri _ _ _ _)

/-! ## the chain identity -/

theorem Fsum_finset_sum {ι : Type*} (g : Plane → Plane → ℝ) (s : Finset ι) (f : ι → Multiset Edge) :
    Fsum g (∑ i ∈ s, f i) = ∑ i ∈ s, Fsum g (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [Fsum]
  | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, Fsum_add, ih]

theorem chain_identity {n N : ℕ} [NeZero n] (P : Fin n → Plane) (a b c : Fin N → Plane) (U : Finset Plane)
    (haU : ∀ j, a j ∈ U) (hbU : ∀ j, b j ∈ U) (hcU : ∀ j, c j ∈ U) (hPU : ∀ i, P i ∈ U)
    (horig : ∀ w, GenP U w → ∑ j, (th w (a j) (b j) + th w (b j) (c j) + th w (c j) (a j)) = ∑ i, th w (P i) (P (i + 1)))
    (g : Plane → Plane → ℝ) (hg : IsCochain U g) :
    ∑ j, (g (a j) (b j) + g (b j) (c j) + g (c j) (a j)) = ∑ i, g (P i) (P (i + 1)) := by
  set tileE : Fin N → Multiset Edge := fun j => (a j, b j, 1) ::ₘ (b j, c j, 1) ::ₘ (c j, a j, 1) ::ₘ 0 with htileE
  set polyE : Fin n → Multiset Edge := fun i => (P i, P (i + 1), -1) ::ₘ 0 with hpolyE
  set E : Multiset Edge := (∑ j, tileE j) + ∑ i, polyE i with hE
  have hFs : ∀ g' : Plane → Plane → ℝ, Fsum g' E =
      ∑ j, (g' (a j) (b j) + g' (b j) (c j) + g' (c j) (a j)) - ∑ i, g' (P i) (P (i + 1)) := by
    intro g'
    rw [hE, Fsum_add, Fsum_finset_sum, Fsum_finset_sum]
    have h1 : ∀ j, Fsum g' (tileE j) = g' (a j) (b j) + g' (b j) (c j) + g' (c j) (a j) := by
      intro j
      simp only [htileE, Fsum_cons, Fsum, Multiset.map_zero, Multiset.sum_zero]
      simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_zero, Multiset.sum_zero]
      ring
    have h2 : ∀ i, Fsum g' (polyE i) = - g' (P i) (P (i + 1)) := by
      intro i
      simp only [hpolyE, Fsum, Multiset.map_cons, Multiset.sum_cons, Multiset.map_zero, Multiset.sum_zero]
      ring
    simp only [h1, h2, Finset.sum_neg_distrib]
    ring
  have hU : InU U E := by
    intro e he
    rw [hE, Multiset.mem_add, Multiset.mem_sum, Multiset.mem_sum] at he
    rcases he with ⟨j, -, hj⟩ | ⟨i, -, hi⟩
    · simp only [htileE, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hj
      rcases hj with rfl | rfl | rfl
      · exact ⟨haU j, hbU j⟩
      · exact ⟨hbU j, hcU j⟩
      · exact ⟨hcU j, haU j⟩
    · simp only [hpolyE, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hi
      rcases hi with rfl
      exact ⟨hPU i, hPU (i + 1)⟩
  have hF : FRel U E := by
    intro w hw
    rw [hFs, horig w hw]
    ring
  have := chain_zero U (Erdos634.Draft.Wk27L12Net.netZero U) E hU hF g hg
  rw [hFs] at this
  linarith

theorem cochain_image (U : Finset Plane) (φ : Plane → Plane)
    (hcol : ∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, Collinear ℝ ({x, y, z} : Set Plane) → Collinear ℝ ({φ x, φ y, φ z} : Set Plane))
    {z : Plane} (hz : GenP (U.image φ) z) : IsCochain U (fun x y => th z (φ x) (φ y)) := by
  have hc := th_isCochain (U.image φ) hz
  refine ⟨fun x hx y hy => hc.1 _ (Finset.mem_image_of_mem φ hx) _ (Finset.mem_image_of_mem φ hy), ?_⟩
  intro x hx y hy w hw h0
  exact hc.2 _ (Finset.mem_image_of_mem φ hx) _ (Finset.mem_image_of_mem φ hy) _ (Finset.mem_image_of_mem φ hw)
    (oriP_zero_of_collinear (hcol x hx y hy w hw (collinear_of_oriP_zero h0)))

/-! ## Lemma 12 -/

theorem laczkovich1990_lemma12 {m N : ℕ} (P : SimpleLoop (m + 3)) (hinjP : Function.Injective P.v) (hccw : 0 < shoe P.v)
    (a b c : Fin N → Plane) (hpos : ∀ j, 0 < oriP (a j) (b j) (c j))
    (hcover : (⋃ j, closedTri (a j) (b j) (c j)) = loopRegion P)
    (hdisj : ∀ j k, j ≠ k → Disjoint (interior (closedTri (a j) (b j) (c j))) (interior (closedTri (a k) (b k) (c k))))
    (U : Finset Plane) (haU : ∀ j, a j ∈ U) (hbU : ∀ j, b j ∈ U) (hcU : ∀ j, c j ∈ U) (hPU : ∀ i, P.v i ∈ U)
    (φ : Plane → Plane)
    (hcol : ∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, Collinear ℝ ({x, y, z} : Set Plane) → Collinear ℝ ({φ x, φ y, φ z} : Set Plane))
    (horient : ∀ j, 0 ≤ oriP (φ (a j)) (φ (b j)) (φ (c j)))
    (Q : SimpleLoop (m + 3)) (hQ : ∀ i, Q.v i = φ (P.v i)) (hinjQ : Function.Injective Q.v) :
    W01 Q.v ∧
    (∀ j k, 0 < oriP (φ (a j)) (φ (b j)) (φ (c j)) → 0 < oriP (φ (a k)) (φ (b k)) (φ (c k)) → j ≠ k →
      Disjoint (interior (closedTri (φ (a j)) (φ (b j)) (φ (c j)))) (interior (closedTri (φ (a k)) (φ (b k)) (φ (c k))))) ∧
    (⋃ j ∈ {j | 0 < oriP (φ (a j)) (φ (b j)) (φ (c j))}, closedTri (φ (a j)) (φ (b j)) (φ (c j))) = loopRegion Q := by
  have hth := horig_th P hinjP hccw a b c hpos hcover hdisj U haU hbU hcU hPU
  apply lemma12_core Q hinjQ (fun j => φ (a j)) (fun j => φ (b j)) (fun j => φ (c j)) horient (U.image φ)
    (fun j => Finset.mem_image_of_mem φ (haU j)) (fun j => Finset.mem_image_of_mem φ (hbU j))
    (fun j => Finset.mem_image_of_mem φ (hcU j))
    (fun i => by rw [hQ]; exact Finset.mem_image_of_mem φ (hPU i))
  intro z hz
  have hci := chain_identity P.v a b c U haU hbU hcU hPU hth (fun x y => th z (φ x) (φ y)) (cochain_image U φ hcol hz)
  beta_reduce at hci
  have e1 : ∑ i, th z (φ (P.v i)) (φ (P.v (i + 1))) = 2 * Real.pi * windP Q.v z := by
    rw [two_pi_windP]
    apply Finset.sum_congr rfl
    intro i _
    rw [hQ, hQ]
  have e2 : ∑ j, (th z (φ (a j)) (φ (b j)) + th z (φ (b j)) (φ (c j)) + th z (φ (c j)) (φ (a j)))
      = 2 * Real.pi * ∑ j, twP (φ (a j)) (φ (b j)) (φ (c j)) z := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => th_tri _ _ _ _)
  rw [e1, e2] at hci
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  exact mul_left_cancel₀ hpi hci

end Erdos634.Draft.Wk27L12Final

#print axioms Erdos634.Draft.Wk27L12Final.horig_tw
#print axioms Erdos634.Draft.Wk27L12Final.chain_identity
#print axioms Erdos634.Draft.Wk27L12Final.laczkovich1990_lemma12
