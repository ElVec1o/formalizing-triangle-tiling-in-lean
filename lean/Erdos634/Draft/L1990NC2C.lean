import Mathlib
import Erdos634.Draft.L1990NC2B

/-!
# Laczkovich, Combinatorica 10 (1990), Theorem 1 -- non-convex part NC2-C: sorting a finite family of non-crossing affine graphs

NOTE, UNAUDITED.  Credit: Miklos Laczkovich (Combinatorica 10 (1990), Theorem 1), Beeson-Zhang.
-/

namespace Erdos634.Laczkovich.L1990NC2

open Set

/-- An affine function with no zero on an interval keeps the sign it has at one point. -/
theorem affine_pos {a b xs x c0 c1 : ℝ} (hz : ∀ y ∈ Ioo a b, c0 + c1 * y ≠ 0) (hxs : xs ∈ Ioo a b)
    (hx : x ∈ Ioo a b) (hpos : 0 < c0 + c1 * xs) : 0 < c0 + c1 * x := by
  by_contra h
  have hneg : c0 + c1 * x < 0 := lt_of_le_of_ne (not_lt.1 h) (hz x hx)
  set s : ℝ := (c0 + c1 * xs) / ((c0 + c1 * xs) - (c0 + c1 * x)) with hs
  have hden : 0 < (c0 + c1 * xs) - (c0 + c1 * x) := by linarith
  have hs0 : 0 ≤ s := div_nonneg hpos.le hden.le
  have hs1 : s ≤ 1 := by rw [hs, div_le_one hden]; linarith
  have hmem : (1 - s) * xs + s * x ∈ Ioo a b :=
    (convex_Ioo a b) hxs hx (by linarith) hs0 (by ring)
  apply hz _ hmem
  have : s * ((c0 + c1 * xs) - (c0 + c1 * x)) = c0 + c1 * xs := by
    rw [hs]; field_simp
  nlinarith

/-- A finite family of affine functions that never meet over `(a, b)` can be listed in increasing order. -/
theorem sort_affine {ι : Type*} (J : Finset ι) (α β : ι → ℝ) (a b : ℝ) (hab : a < b)
    (hne : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → ∀ x ∈ Ioo a b, α i + β i * x ≠ α j + β j * x) :
    ∃ (n : ℕ) (α' β' : ℕ → ℝ),
      (∀ x ∈ Ioo a b, ∀ m k, m < k → k < n → α' m + β' m * x < α' k + β' k * x) ∧
      (∀ i ∈ J, ∃ m < n, α' m = α i ∧ β' m = β i) := by
  classical
  set xs : ℝ := (a + b) / 2 with hxs
  have hxsm : xs ∈ Ioo a b := ⟨by linarith, by linarith⟩
  set f : ι → ℝ := fun i => α i + β i * xs with hf
  have hinj : Set.InjOn f (J : Set ι) := by
    intro i hi j hj hij
    by_contra hneq
    exact hne i hi j hj hneq xs hxsm hij
  set Y : Finset ℝ := J.image f with hY
  have hcard : Y.card = J.card := Finset.card_image_of_injOn hinj
  set e := Y.orderEmbOfFin hcard with he
  have hex : ∀ r : Fin J.card, ∃ i ∈ J, f i = e r := fun r =>
    Finset.mem_image.1 (Finset.orderEmbOfFin_mem Y hcard r)
  choose idx hidxJ hidxf using hex
  refine ⟨J.card, fun m => if h : m < J.card then α (idx ⟨m, h⟩) else 0,
    fun m => if h : m < J.card then β (idx ⟨m, h⟩) else 0, ?_, ?_⟩
  · intro x hx m k hmk hk
    have hm : m < J.card := lt_trans hmk hk
    simp only [hm, hk, dite_true]
    set i := idx ⟨m, hm⟩
    set j := idx ⟨k, hk⟩
    have hlt : f i < f j := by
      rw [hidxf, hidxf]
      exact e.strictMono (show (⟨m, hm⟩ : Fin J.card) < ⟨k, hk⟩ from hmk)
    have hij : i ≠ j := fun h => by rw [h] at hlt; exact lt_irrefl _ hlt
    have := affine_pos (a := a) (b := b) (xs := xs) (x := x) (c0 := α j - α i) (c1 := β j - β i)
      (fun y hy h0 => hne i (hidxJ _) j (hidxJ _) hij y hy (by linarith)) hxsm hx (by simp only [hf] at hlt; linarith)
    linarith
  · intro i hi
    have hmem : f i ∈ Y := Finset.mem_image_of_mem f hi
    have hmem' : f i ∈ (Y : Set ℝ) := hmem
    rw [← Finset.range_orderEmbOfFin Y hcard] at hmem'
    obtain ⟨r, hr⟩ := hmem'
    have : idx r = i := hinj (hidxJ r) hi (by rw [hidxf]; exact hr)
    refine ⟨r.val, r.2, ?_, ?_⟩ <;> simp [this]

end Erdos634.Laczkovich.L1990NC2

#print axioms Erdos634.Laczkovich.L1990NC2.sort_affine
