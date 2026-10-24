import Erdos634.Draft.BeesonRF20E

/-!
# Beeson 1206.2229 v4, Lemma 16: the type of the vertex `Q` at the tail of a reverse arrow is `(0,1,3)` or `(2,2,2)` (chunk F)

NOTE, UNAUDITED.  Credit: Michael Beeson (arXiv 1206.2229 v4, Lemma 16, first sentence), Beeson-Rosu, Zhang, Laczkovich, Paliy.
Formalization debt, not progress on the /goal outcomes.

For a fan `F` at an interior vertex `Q` containing two distinct sectors with angle `gamma`:
* `fan_sum_two_pi`: the local angles of the tiles at `Q` add up to `2 pi`;
* `fan_classes`: every sector is a vertex sector with angle `alpha`, `beta` or `gamma` (a straight sector or one covering `Q` would, together with the two `gamma` sectors, exceed `2 pi`);
* `type_count2`: `i alpha + j beta + k gamma = 2 pi` forces `j + k = 4`, `i + 2 k = 6` (`alpha/pi` irrational);
* `fan_type`: there is a class function `g` with the numbers of `alpha`, `beta`, `gamma` tiles equal to `(0,1,3)` or `(2,2,2)`.
This is the first sentence of printed Lemma 16 ("Q is a vertex of type (0,1,3) or (2,2,2)"), given only the fan, not the arrow.
-/

open Erdos634.Geometry Erdos634.BeesonMap22a Erdos634.Draft.BeesonL71 Erdos634.Draft.LaczFormal.Graph Erdos634.Draft.BeesonFan

namespace Erdos634.Draft.BeesonRF20

variable {N : ℕ}

open scoped Classical

theorem type_count2 (α β : ℝ) (hrel : 3 * α + 2 * β = Real.pi) (hirr : ¬ ∃ q : ℚ, α = (q : ℝ) * Real.pi) (i j k : ℕ)
    (h : (i : ℝ) * α + j * β + k * (Real.pi - α - β) = 2 * Real.pi) : j + k = 4 ∧ i + 2 * k = 6 := by
  have hpi := Real.pi_pos
  have hb : β = (Real.pi - 3 * α) / 2 := by linarith
  have hγ : Real.pi - α - β = 2 * α + β := by linarith
  rw [hγ] at h
  rw [hb] at h
  have key : (2 * ((i : ℝ) + 2 * k) - 3 * ((j : ℝ) + k)) * α = (4 - ((j : ℝ) + k)) * Real.pi := by
    linear_combination 2 * h
  by_cases hz : 2 * ((i : ℝ) + 2 * k) - 3 * ((j : ℝ) + k) = 0
  · rw [hz, zero_mul] at key
    have h2 : 4 - ((j : ℝ) + k) = 0 := by
      rcases mul_eq_zero.mp key.symm with h | h
      · exact h
      · exact absurd h hpi.ne'
    have hjk : (j : ℝ) + k = 4 := by linarith
    have hik : (i : ℝ) + 2 * k = 6 := by rw [hjk] at hz; linarith
    exact ⟨by exact_mod_cast hjk, by exact_mod_cast hik⟩
  · exfalso
    apply hirr
    refine ⟨((4 : ℚ) - j - k) / (2 * ((i : ℚ) + 2 * k) - 3 * ((j : ℚ) + k)), ?_⟩
    push_cast
    rw [div_mul_eq_mul_div, eq_div_iff hz]
    linear_combination key

theorem fan_sum_two_pi (D : Dissection N) {Q : Plane} (F : ExtFan D Q Empty) :
    ∑ s : AtV D Q, (D.tile s.1).localAngle Q = 2 * Real.pi := by
  have h := F.hsum
  have h0 : ∑ j : Empty, wd (F.pe j) (F.qe j) = 0 := by simp
  rw [h0, add_zero] at h
  rw [← h]
  exact Finset.sum_congr rfl (fun s _ => (F.hwd s).symm)

theorem fan_classes (D : CongruentDissection N) (kA kB kG : Fin 3)
    (hperm : (kB = kA + 1 ∧ kG = kA + 2) ∨ (kB = kA + 2 ∧ kG = kA + 1))
    (hrel : 3 * mA D kA + 2 * mA D kB = Real.pi) {Q : Plane} (F : ExtFan D.toDissection Q Empty)
    {x y : AtV D.toDissection Q} (hxy : x ≠ y) (hx : (D.tile x.1).localAngle Q = mA D kG)
    (hy : (D.tile y.1).localAngle Q = mA D kG) (s : AtV D.toDissection Q) :
    (∃ k, (D.tile s.1).pts k = Q) ∧ ∃ g : Fin 3, (D.tile s.1).localAngle Q = mA D g := by
  have hg := gamma_gt_half D kA kB kG hperm hrel
  have hgl := mA_lt_pi D kG
  have hpos : 0 < (D.tile s.1).localAngle Q := by rw [← F.hwd s]; exact wd_pos (F.hok s)
  have hlt : (D.tile s.1).localAngle Q < Real.pi := by
    by_contra hge
    push Not at hge
    have hsx : s ≠ x := fun h => by rw [h, hx] at hge; linarith
    have hsy : s ≠ y := fun h => by rw [h, hy] at hge; linarith
    have hsum := fan_sum_two_pi D.toDissection F
    have hsub : ({s, x, y} : Finset (AtV D.toDissection Q)) ⊆ Finset.univ := Finset.subset_univ _
    have := Finset.sum_le_sum_of_subset_of_nonneg (f := fun t : AtV D.toDissection Q => (D.tile t.1).localAngle Q) hsub
      (fun t _ _ => (D.tile t.1).localAngle_nonneg Q)
    rw [Finset.sum_insert (by simp [hsx, hsy]), Finset.sum_pair hxy, hx, hy, hsum] at this
    linarith
  exact tile_class D s.1 Q hpos hlt

theorem fan_type (D : CongruentDissection N) (kA kB kG : Fin 3)
    (hperm : (kB = kA + 1 ∧ kG = kA + 2) ∨ (kB = kA + 2 ∧ kG = kA + 1))
    (hrel : 3 * mA D kA + 2 * mA D kB = Real.pi) (hirr : ¬ ∃ q : ℚ, mA D kA = (q : ℝ) * Real.pi)
    {Q : Plane} (F : ExtFan D.toDissection Q Empty)
    {x y : AtV D.toDissection Q} (hxy : x ≠ y) (hx : (D.tile x.1).localAngle Q = mA D kG)
    (hy : (D.tile y.1).localAngle Q = mA D kG) :
    ∃ g : AtV D.toDissection Q → Fin 3, (∀ s, (∃ k, (D.tile s.1).pts k = Q) ∧ (D.tile s.1).localAngle Q = mA D (g s)) ∧
      ((Finset.univ.filter (fun s => g s = kA)).card = 0 ∧ (Finset.univ.filter (fun s => g s = kB)).card = 1 ∧
        (Finset.univ.filter (fun s => g s = kG)).card = 3 ∨
       (Finset.univ.filter (fun s => g s = kA)).card = 2 ∧ (Finset.univ.filter (fun s => g s = kB)).card = 2 ∧
        (Finset.univ.filter (fun s => g s = kG)).card = 2) := by
  classical
  have hcl := fan_classes D kA kB kG hperm hrel F hxy hx hy
  choose g hg using fun s => (hcl s).2
  have hv := fun s => (hcl s).1
  have hall0 : ∀ k kA : Fin 3, k = kA ∨ k = kA + 1 ∨ k = kA + 2 := by decide
  have hall1 : ∀ k kA : Fin 3, k = kA ∨ k = kA + 2 ∨ k = kA + 1 := by decide
  have hn0 : ∀ kA : Fin 3, kA ≠ kA + 1 ∧ kA ≠ kA + 2 ∧ kA + 1 ≠ kA + 2 := by decide
  have hn1' : ∀ kA : Fin 3, kA ≠ kA + 2 ∧ kA ≠ kA + 1 ∧ kA + 2 ≠ kA + 1 := by decide
  have hall : ∀ k : Fin 3, k = kA ∨ k = kB ∨ k = kG := by
    rcases hperm with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · intro k; rw [h1, h2]; exact hall0 k kA
    · intro k; rw [h1, h2]; exact hall1 k kA
  have hn1 : kA ≠ kB ∧ kA ≠ kG ∧ kB ≠ kG := by
    rcases hperm with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]; exact hn0 kA
    · rw [h1, h2]; exact hn1' kA
  have hrel' : 3 * mA D kA + 2 * mA D (kA + 1) = Real.pi ∨ 3 * mA D kA + 2 * mA D (kA + 2) = Real.pi := by
    rcases hperm with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; rw [← h1]; exact hrel
    · right; rw [← h1]; exact hrel
  obtain ⟨n1, n2, n3⟩ := hn1
  refine ⟨g, fun s => ⟨hv s, hg s⟩, ?_⟩
  set nA := (Finset.univ.filter (fun s : AtV D.toDissection Q => g s = kA)).card with hnA
  set nB := (Finset.univ.filter (fun s : AtV D.toDissection Q => g s = kB)).card with hnB
  set nG := (Finset.univ.filter (fun s : AtV D.toDissection Q => g s = kG)).card with hnG
  have hsum : (nA : ℝ) * mA D kA + nB * mA D kB + nG * mA D kG = 2 * Real.pi := by
    rw [← fan_sum_two_pi D.toDissection F]
    have pt : ∀ s : AtV D.toDissection Q, (D.tile s.1).localAngle Q =
        (if g s = kA then mA D kA else 0) + (if g s = kB then mA D kB else 0) + (if g s = kG then mA D kG else 0) := by
      intro s
      rw [hg s]
      rcases hall (g s) with h | h | h
      · simp [h, n1, n2]
      · simp [h, n1.symm, n3]
      · simp [h, n2.symm, n3.symm]
    rw [Finset.sum_congr rfl (fun s _ => pt s), Finset.sum_add_distrib, Finset.sum_add_distrib]
    simp only [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rfl
  have hrot := mA_rot D kA
  have hγ : mA D kG = Real.pi - mA D kA - mA D kB := by
    rcases hperm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith
  rw [hγ] at hsum
  obtain ⟨e1, e2⟩ := type_count2 (mA D kA) (mA D kB) hrel hirr nA nB nG (by linarith)
  have h2 : 2 ≤ nG := by
    have hsub : ({x, y} : Finset (AtV D.toDissection Q)) ⊆ Finset.univ.filter (fun s => g s = kG) := by
      intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hgm : ∀ z : AtV D.toDissection Q, (D.tile z.1).localAngle Q = mA D kG → g z = kG := by
        intro z hz
        have := (hg z).symm.trans hz
        exact angles_inj D kA hrel' hirr _ _ this
      rcases ht with rfl | rfl
      · exact hgm _ hx
      · exact hgm _ hy
    have := Finset.card_le_card hsub
    rwa [Finset.card_pair hxy] at this
  have h3 : nG ≤ 3 := by omega
  interval_cases nG
  · right; omega
  · left; omega

end Erdos634.Draft.BeesonRF20

#print axioms Erdos634.Draft.BeesonRF20.type_count2
#print axioms Erdos634.Draft.BeesonRF20.fan_sum_two_pi
#print axioms Erdos634.Draft.BeesonRF20.fan_classes
#print axioms Erdos634.Draft.BeesonRF20.fan_type
