-- Draft/LaczFormal4w.lean -- Laczkovich, DCG 19 (1998), LEMMA 9, the counting statement: `lemma9`.
--   n >= 1, a_i in (0,2), a_i != 1, sum a_i < n  ==>  the set S9 n a of admissible triples (x,y,z) is finite with  ncard <= C9 * n^6,  C9 = 144 * 121^4 + 2101^4.
--   (Admissible = positive, sum 1, and a system `MSys n a v` exists: conditions (i') (the printed proof's weaker form of (i)), (ii), (iii), (iv).)
-- NOTE, UNAUDITED.  Credit: Laczkovich (DCG 19 (1998), Lemma 9), Beeson, Beeson-Zhang.
import Erdos634.Draft.LaczFormal4v

open scoped BigOperators Classical

namespace Erdos634.Draft.LaczFormal4

set_option maxHeartbeats 6400000

noncomputable def Cv {n : ℕ} (a : Fin n → ℝ) : Finset ℝ :=
  Finset.univ.image a ∪ Finset.univ.image (fun i => a i - 1) ∪ {1, 2}

theorem Cv_card {n : ℕ} (a : Fin n → ℝ) : (Cv a).card ≤ 2 * n + 2 := by
  unfold Cv
  have h1 : (Finset.univ.image a).card ≤ n := by simpa using (Finset.card_image_le (s := (Finset.univ : Finset (Fin n))) (f := a))
  have h2 : (Finset.univ.image (fun i => a i - 1)).card ≤ n := by
    simpa using (Finset.card_image_le (s := (Finset.univ : Finset (Fin n))) (f := fun i => a i - 1))
  have h3 : ({1, 2} : Finset ℝ).card ≤ 2 := Finset.card_le_two
  have := Finset.card_union_le (Finset.univ.image a ∪ Finset.univ.image (fun i => a i - 1)) ({1, 2} : Finset ℝ)
  have := Finset.card_union_le (Finset.univ.image a) (Finset.univ.image (fun i => a i - 1))
  omega

theorem rowof_mem_Cv {n : ℕ} {a : Fin n → ℝ} {v : Fin 3 → ℝ} (S : MSys n a v) {w : Fin 3 → ℕ} {c : ℝ} (h : RowOf S w c) : c ∈ Cv a := by
  unfold Cv
  rcases h with ⟨i, -, hc, -⟩ | ⟨t, -, -, hct, hb, -⟩
  · rcases hc with rfl | rfl
    · simp
    · simp
  · rcases hb with hb | hb
    · simp [hct, hb]
    · simp [hct, hb]

/-- The rationals `k/d` with `1 <= d <= M`, `0 <= k <= M`. -/
@[irreducible] noncomputable def Fr (M : ℕ) : Finset ℝ :=
  ((Finset.range (M + 1) ×ˢ Finset.range (M + 1)).filter (fun p => 0 < p.2)).image (fun p => (p.1 : ℝ) / p.2)

theorem Fr_card (M : ℕ) : (Fr M).card ≤ (M + 1) * (M + 1) := by
  unfold Fr
  refine le_trans Finset.card_image_le (le_trans (Finset.card_filter_le _ _) ?_)
  simp

theorem mem_Fr (M d : ℕ) (hd0 : 0 < d) (hdM : d ≤ M) (z : ℤ) (hz0 : 0 < z) (hzd : z < d) : ((z : ℝ) / d) ∈ Fr M := by
  unfold Fr
  refine Finset.mem_image.2 ⟨(z.toNat, d), ?_, ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    refine ⟨⟨by omega, by omega⟩, hd0⟩
  · have : ((z.toNat : ℕ) : ℝ) = (z : ℝ) := by
      have : ((z.toNat : ℕ) : ℤ) = z := Int.toNat_of_nonneg hz0.le
      exact_mod_cast this
    simp only [this]

noncomputable def Dom9 {n : ℕ} (a : Fin n → ℝ) : Finset (((Fin 3 → ℕ) × ℝ) × ((Fin 3 → ℕ) × ℝ)) :=
  ((VecF (120 * n)) ×ˢ (Cv a)) ×ˢ ((VecF (120 * n)) ×ˢ (Cv a))

noncomputable def F1of {n : ℕ} (a : Fin n → ℝ) : Finset (Fin 3 → ℝ) := (Dom9 a).image Phi

noncomputable def F2of : Finset (Fin 3 → ℝ) := (Fr 2100 ×ˢ Fr 2100).image (fun p => (![p.1, p.2, 1 - p.1 - p.2] : Fin 3 → ℝ))

theorem lemma9 {n : ℕ} (hn : 0 < n) (a : Fin n → ℝ) (haC : ∀ i, 0 < a i ∧ a i < 2 ∧ a i ≠ 1) (hsumA : ∑ i, a i < n) :
    (S9 n a).Finite ∧ (S9 n a).ncard ≤ (144 * 121 ^ 4 + 2101 ^ 4) * n ^ 6 := by
  have hsub : S9 n a ⊆ ↑(F1of a ∪ F2of) := by
    intro v hvS
    obtain ⟨hv, hs, ⟨S⟩⟩ := hvS
    obtain ⟨S0, hmin⟩ := exists_min (⟨S⟩ : Nonempty (MSys n a v))
    simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe, F1of, F2of]
    by_cases hN : S0.N ≤ 120 * n
    · left
      obtain ⟨w, w', c, c', hr, hr', hb, hb', hz, hz', hD⟩ := exists_detpair hv hs haC hsumA S0 hmin
      have hr1 : ∑ l, (w l : ℝ) * v l = c := by
        rcases hr with ⟨i, -, -, h⟩ | ⟨t, -, -, -, -, h⟩ <;> exact h
      have hr2 : ∑ l, (w' l : ℝ) * v l = c' := by
        rcases hr' with ⟨i, -, -, h⟩ | ⟨t, -, -, -, -, h⟩ <;> exact h
      refine Finset.mem_image.2 ⟨((w, c), (w', c')), ?_, phi_eq hs w w' c c' hr1 hr2 hD⟩
      simp only [Dom9, Finset.mem_product]
      exact ⟨⟨mem_VecF (fun l => le_trans (hb l) hN) hz, rowof_mem_Cv S0 hr⟩, ⟨mem_VecF (fun l => le_trans (hb' l) hN) hz', rowof_mem_Cv S0 hr'⟩⟩
    · right
      push Not at hN
      have hcor : ∀ i, a i < 2 := fun i => (haC i).2.1
      have h13 := lemma13 hv hs hcor S0 hmin hn hN
      have hFr : ∀ l, v l ∈ Fr 2100 := by
        intro l
        obtain ⟨d, hd0, hd, z, hz⟩ := h13 l
        have hvl := hv l
        have hlt : v l < 1 := by
          have : ∀ l', 0 < v l' := hv
          have h0 := this 0; have h1 := this 1; have h2 := this 2
          fin_cases l <;> simp <;> linarith
        have hdr : (0 : ℝ) < d := by exact_mod_cast hd0
        have hzpos : (0 : ℝ) < z := by rw [← hz]; positivity
        have hzlt : (z : ℝ) < d := by rw [← hz]; nlinarith
        have hz0 : 0 < z := by exact_mod_cast hzpos
        have hzd : z < d := by exact_mod_cast hzlt
        have hvz : v l = (z : ℝ) / d := by field_simp; linarith
        rw [hvz]
        exact mem_Fr 2100 d hd0 hd z hz0 hzd
      refine Finset.mem_image.2 ⟨(v 0, v 1), Finset.mem_product.2 ⟨hFr 0, hFr 1⟩, ?_⟩
      funext l
      rcases (by decide : ∀ l : Fin 3, l = 0 ∨ l = 1 ∨ l = 2) l with rfl | rfl | rfl
      · rfl
      · rfl
      · show 1 - v 0 - v 1 = v 2
        linarith
  have hfin : (↑(F1of a ∪ F2of) : Set (Fin 3 → ℝ)).Finite := Finset.finite_toSet _
  refine ⟨hfin.subset hsub, ?_⟩
  have hnc : (S9 n a).ncard ≤ (F1of a ∪ F2of).card := by
    have := Set.ncard_le_ncard hsub hfin
    rwa [Set.ncard_coe_finset] at this
  have hc1 : (F1of a).card ≤ (3 * (120 * n + 1) ^ 2 * (2 * n + 2)) ^ 2 := by
    refine le_trans Finset.card_image_le ?_
    simp only [Dom9, Finset.card_product]
    have h1 := VecF_card (120 * n)
    have h2 := Cv_card a
    have h3 : (VecF (120 * n)).card * (Cv a).card ≤ 3 * (120 * n + 1) ^ 2 * (2 * n + 2) := Nat.mul_le_mul h1 h2
    calc (VecF (120 * n)).card * (Cv a).card * ((VecF (120 * n)).card * (Cv a).card) ≤ (3 * (120 * n + 1) ^ 2 * (2 * n + 2)) * (3 * (120 * n + 1) ^ 2 * (2 * n + 2)) :=
          Nat.mul_le_mul h3 h3
      _ = (3 * (120 * n + 1) ^ 2 * (2 * n + 2)) ^ 2 := by ring
  have hc2 : F2of.card ≤ (2101 * 2101) * (2101 * 2101) := by
    refine le_trans Finset.card_image_le ?_
    rw [Finset.card_product]
    exact Nat.mul_le_mul (Fr_card 2100) (Fr_card 2100)
  have hcu := Finset.card_union_le (F1of a) F2of
  have hbound : (3 * (120 * n + 1) ^ 2 * (2 * n + 2)) ^ 2 ≤ 144 * 121 ^ 4 * n ^ 6 := by
    have e1 : 120 * n + 1 ≤ 121 * n := by omega
    have e2 : 2 * n + 2 ≤ 4 * n := by omega
    calc (3 * (120 * n + 1) ^ 2 * (2 * n + 2)) ^ 2 ≤ (3 * (121 * n) ^ 2 * (4 * n)) ^ 2 := by
          apply Nat.pow_le_pow_left
          exact Nat.mul_le_mul (Nat.mul_le_mul le_rfl (Nat.pow_le_pow_left e1 2)) e2
      _ = 144 * 121 ^ 4 * n ^ 6 := by ring
  have hn6 : 1 ≤ n ^ 6 := Nat.one_le_pow _ _ hn
  have hconst : (2101 * 2101) * (2101 * 2101) ≤ 2101 ^ 4 * n ^ 6 := by
    calc (2101 * 2101) * (2101 * 2101) = 2101 ^ 4 * 1 := by norm_num
      _ ≤ 2101 ^ 4 * n ^ 6 := Nat.mul_le_mul le_rfl hn6
  calc (S9 n a).ncard ≤ (F1of a ∪ F2of).card := hnc
    _ ≤ (F1of a).card + F2of.card := hcu
    _ ≤ 144 * 121 ^ 4 * n ^ 6 + 2101 ^ 4 * n ^ 6 := by omega
    _ = (144 * 121 ^ 4 + 2101 ^ 4) * n ^ 6 := by ring

end Erdos634.Draft.LaczFormal4

#print axioms Erdos634.Draft.LaczFormal4.lemma9
