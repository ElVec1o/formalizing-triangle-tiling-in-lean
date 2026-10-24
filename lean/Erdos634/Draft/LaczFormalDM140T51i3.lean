-- Draft/LaczFormalDM140T51i3.lean -- Laczkovich (Discrete Math. 140 (1995)) Thm 5.1, wiring part 3: the residue tiles.
--   `hkill_geo`: the three residue tiles (4,6,14)/24, (4,2,18)/24, (4,10,10)/24 force the target to be a permutation of the tile.  This is `T51e.survivor_A/B`,
--   `T51g.kill_4_10_10` with the conjugate data supplied by the geometry (`T51f9.geo_conj`, `T51h3.geo_conj_b`), for a normalised similar dissection.
-- NOTE, UNAUDITED.  Credit: Laczkovich (Discrete Math. 140 (1995) Thm 5.1; Combinatorica 10 (1990) pp. 299-300), Beeson-Zhang.
import Erdos634.Draft.LaczFormalDM140T51i2
import Erdos634.Draft.LaczFormalDM140T51f9
import Erdos634.Draft.LaczFormalDM140T51g
import Erdos634.Draft.LaczFormalDM140T51h3

open scoped Classical
open Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal.RG Erdos634.TilePlacement
open Erdos634.Laczkovich.L1990H (modelAngles)
open Erdos634.Laczkovich.L23W (cotFieldS)
open Erdos634.Draft.LaczFormal4 (T3 t3_0 t3_1 t3_2 t3_3 t3_4 t3_5 exists_perm3)
open Erdos634.Draft.LaczFormal4.T51d (Resid)

namespace Erdos634.Draft.LaczFormal.T51i3

variable {N : ℕ}

theorem t3_of_nat6 (A : Fin 3 → ℝ) (u : Fin 3 → ℕ) (x y z : ℕ) (hA : ∀ j, A j = u j * Real.pi / 24)
    (h : (u 0 = x ∧ u 1 = y ∧ u 2 = z) ∨ (u 0 = x ∧ u 1 = z ∧ u 2 = y) ∨ (u 0 = y ∧ u 1 = x ∧ u 2 = z) ∨
      (u 0 = y ∧ u 1 = z ∧ u 2 = x) ∨ (u 0 = z ∧ u 1 = x ∧ u 2 = y) ∨ (u 0 = z ∧ u 1 = y ∧ u 2 = x)) :
    T3 (A 0) (A 1) (A 2) (x * Real.pi / 24) (y * Real.pi / 24) (z * Real.pi / 24) := by
  rcases h with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
  · exact t3_0 ⟨by rw [hA, h0], by rw [hA, h1], by rw [hA, h2]⟩
  · exact t3_1 ⟨by rw [hA, h0], by rw [hA, h1], by rw [hA, h2]⟩
  · exact t3_2 ⟨by rw [hA, h0], by rw [hA, h1], by rw [hA, h2]⟩
  · exact t3_3 ⟨by rw [hA, h0], by rw [hA, h1], by rw [hA, h2]⟩
  · exact t3_4 ⟨by rw [hA, h0], by rw [hA, h1], by rw [hA, h2]⟩
  · exact t3_5 ⟨by rw [hA, h0], by rw [hA, h1], by rw [hA, h2]⟩

theorem T3_swap23 {a0 a1 a2 x y z : ℝ} (h : T3 a0 a1 a2 x y z) : T3 a0 a1 a2 x z y := by
  unfold T3 at *; tauto

theorem mx {n : ℕ} (hn : 0 < n) {m : ℝ} {na w : ℕ} (hm : m = na * Real.pi / n) (h : 24 * na = w * n) :
    m = w * Real.pi / 24 := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have h' : (24 : ℝ) * na = w * n := by exact_mod_cast h
  rw [hm]; field_simp; linarith

theorem u_data {A m : Fin 3 → ℝ} {c : Fin 3 → Fin 3 → ℕ} {a b : Fin 3} {wa wb : ℕ}
    (hAs : A 0 + A 1 + A 2 = Real.pi) (hAe : ∀ i, A i = c i a * m a + c i b * m b)
    (hma : m a = wa * Real.pi / 24) (hmb : m b = wb * Real.pi / 24) :
    (∀ j, A j = ((c j a * wa + c j b * wb : ℕ) : ℝ) * Real.pi / 24) ∧ ∑ j, (c j a * wa + c j b * wb) = 24 := by
  have h1 : ∀ j, A j = ((c j a * wa + c j b * wb : ℕ) : ℝ) * Real.pi / 24 := by
    intro j; rw [hAe j, hma, hmb]; push_cast; ring
  refine ⟨h1, ?_⟩
  have hpi := Real.pi_pos
  have h2 : (((∑ j, (c j a * wa + c j b * wb) : ℕ) : ℝ)) * Real.pi / 24 = Real.pi := by
    rw [Fin.sum_univ_three]; push_cast
    have e0 := h1 0; have e1 := h1 1; have e2 := h1 2
    push_cast at e0 e1 e2
    linarith
  have h3 : (((∑ j, (c j a * wa + c j b * wb) : ℕ) : ℝ)) = 24 := by
    field_simp at h2; nlinarith
  exact_mod_cast h3

theorem hkill_geo (D : SimRD N) (hN : 0 < N) (T : Tri) (hreg : D.region = T.carrier)
    (hbase : (T.pts 1 - T.pts 0) 1 = 0) (hup : T.pts 0 1 ≤ T.pts 2 1)
    (hTF : ∀ k v, T.pts k v ∈ cotFieldS (modelAngles D.model))
    {n : ℕ} (hn : 0 < n) (na : Fin 3 → ℕ) (hna : ∀ l, D.model.angleAt l = na l * Real.pi / n)
    (A : Fin 3 → ℝ) (ρ : Equiv.Perm (Fin 3)) (hAρ : ∀ i, A i = T.angleAt (ρ i)) (hAs : A 0 + A 1 + A 2 = Real.pi)
    (c : Fin 3 → Fin 3 → ℕ) (a b ℓ : Fin 3) (hab : a ≠ b) (hal : a ≠ ℓ) (hbl : b ≠ ℓ)
    (hAe : ∀ i, A i = c i a * D.model.angleAt a + c i b * D.model.angleAt b)
    (hres : Resid n (na a) (na b) (na ℓ)) :
    T3 (A 0) (A 1) (A 2) (D.model.angleAt a) (D.model.angleAt b) (D.model.angleAt ℓ) := by
  obtain ⟨ha4, hr⟩ := hres
  have hma := mx hn (hna a) (by omega : 24 * na a = 4 * n)
  have hAt : ∀ (wa wb : ℕ), D.model.angleAt a = wa * Real.pi / 24 → D.model.angleAt b = wb * Real.pi / 24 →
      (∀ j, T.angleAt (ρ j) = ((c j a * wa + c j b * wb : ℕ) : ℝ) * Real.pi / 24) ∧ ∑ j, (c j a * wa + c j b * wb) = 24 := by
    intro wa wb h1 h2
    obtain ⟨e1, e2⟩ := u_data (A := A) (m := fun l => D.model.angleAt l) (c := c) hAs hAe h1 h2
    exact ⟨fun j => by rw [← hAρ]; exact e1 j, e2⟩
  have hu24 : ∀ (w : Fin 3 → ℕ), (∀ i, 0 < w i ∧ w i < 24) → True := fun _ _ => trivial
  rcases hr with ⟨h6, h14⟩ | ⟨h14, h6⟩ | ⟨h2, h18⟩ | ⟨h18, h2⟩ | ⟨h10, h10'⟩
  · -- (4,6,14)
    have hmb := mx hn (hna b) (by omega : 24 * na b = 6 * n)
    have hml := mx hn (hna ℓ) (by omega : 24 * na ℓ = 14 * n)
    obtain ⟨σ, e0, e1, e2⟩ := exists_perm3 a b ℓ hab hal hbl
    have hm : ∀ i, D.model.angleAt (σ i) = (![4, 6, 14] : Fin 3 → ℕ) i * Real.pi / 24 := by
      intro i; fin_cases i
      · simpa [e0] using hma
      · simpa [e1] using hmb
      · simpa [e2] using hml
    obtain ⟨ht, hu⟩ := hAt 4 6 hma hmb
    have hconj := Erdos634.Draft.LaczFormal.T51f9.geo_conj D hN T hreg hbase hup hTF σ ![4, 6, 14] ![4, 18, 2]
      (fun i => by fin_cases i <;> simp) hm (by simp [Fin.sum_univ_three]) (fun i => by fin_cases i <;> simp)
    have := Erdos634.Draft.LaczFormal.T51e.survivor_A D T hreg σ ρ _ hm ht hu hconj
    rw [hma, hmb, hml]
    exact t3_of_nat6 A _ 4 6 14 (fun j => by rw [hAρ, ht]) this
  · have hmb := mx hn (hna b) (by omega : 24 * na b = 14 * n)
    have hml := mx hn (hna ℓ) (by omega : 24 * na ℓ = 6 * n)
    obtain ⟨σ, e0, e1, e2⟩ := exists_perm3 a ℓ b hal hab hbl.symm
    have hm : ∀ i, D.model.angleAt (σ i) = (![4, 6, 14] : Fin 3 → ℕ) i * Real.pi / 24 := by
      intro i; fin_cases i
      · simpa [e0] using hma
      · simpa [e1] using hml
      · simpa [e2] using hmb
    obtain ⟨ht, hu⟩ := hAt 4 14 hma hmb
    have hconj := Erdos634.Draft.LaczFormal.T51f9.geo_conj D hN T hreg hbase hup hTF σ ![4, 6, 14] ![4, 18, 2]
      (fun i => by fin_cases i <;> simp) hm (by simp [Fin.sum_univ_three]) (fun i => by fin_cases i <;> simp)
    have := Erdos634.Draft.LaczFormal.T51e.survivor_A D T hreg σ ρ _ hm ht hu hconj
    rw [hma, hmb, hml]
    exact T3_swap23 (t3_of_nat6 A _ 4 6 14 (fun j => by rw [hAρ, ht]) this)
  · have hmb := mx hn (hna b) (by omega : 24 * na b = 2 * n)
    have hml := mx hn (hna ℓ) (by omega : 24 * na ℓ = 18 * n)
    obtain ⟨σ, e0, e1, e2⟩ := exists_perm3 a b ℓ hab hal hbl
    have hm : ∀ i, D.model.angleAt (σ i) = (![4, 2, 18] : Fin 3 → ℕ) i * Real.pi / 24 := by
      intro i; fin_cases i
      · simpa [e0] using hma
      · simpa [e1] using hmb
      · simpa [e2] using hml
    obtain ⟨ht, hu⟩ := hAt 4 2 hma hmb
    have hconj := Erdos634.Draft.LaczFormal.T51f9.geo_conj D hN T hreg hbase hup hTF σ ![4, 2, 18] ![4, 14, 6]
      (fun i => by fin_cases i <;> simp) hm (by simp [Fin.sum_univ_three]) (fun i => by fin_cases i <;> simp)
    have := Erdos634.Draft.LaczFormal.T51e.survivor_B D T hreg σ ρ _ hm ht hu hconj
    rw [hma, hmb, hml]
    exact t3_of_nat6 A _ 4 2 18 (fun j => by rw [hAρ, ht]) this
  · have hmb := mx hn (hna b) (by omega : 24 * na b = 18 * n)
    have hml := mx hn (hna ℓ) (by omega : 24 * na ℓ = 2 * n)
    obtain ⟨σ, e0, e1, e2⟩ := exists_perm3 a ℓ b hal hab hbl.symm
    have hm : ∀ i, D.model.angleAt (σ i) = (![4, 2, 18] : Fin 3 → ℕ) i * Real.pi / 24 := by
      intro i; fin_cases i
      · simpa [e0] using hma
      · simpa [e1] using hml
      · simpa [e2] using hmb
    obtain ⟨ht, hu⟩ := hAt 4 18 hma hmb
    have hconj := Erdos634.Draft.LaczFormal.T51f9.geo_conj D hN T hreg hbase hup hTF σ ![4, 2, 18] ![4, 14, 6]
      (fun i => by fin_cases i <;> simp) hm (by simp [Fin.sum_univ_three]) (fun i => by fin_cases i <;> simp)
    have := Erdos634.Draft.LaczFormal.T51e.survivor_B D T hreg σ ρ _ hm ht hu hconj
    rw [hma, hmb, hml]
    exact T3_swap23 (t3_of_nat6 A _ 4 2 18 (fun j => by rw [hAρ, ht]) this)
  · have hmb := mx hn (hna b) (by omega : 24 * na b = 10 * n)
    have hml := mx hn (hna ℓ) (by omega : 24 * na ℓ = 10 * n)
    obtain ⟨σ, e0, e1, e2⟩ := exists_perm3 a b ℓ hab hal hbl
    have hm : ∀ i, D.model.angleAt (σ i) = (![4, 10, 10] : Fin 3 → ℕ) i * Real.pi / 24 := by
      intro i; fin_cases i
      · simpa [e0] using hma
      · simpa [e1] using hmb
      · simpa [e2] using hml
    obtain ⟨ht, hu⟩ := hAt 4 10 hma hmb
    have hconj := Erdos634.Draft.LaczFormal.T51h3.geo_conj_b D hN T hreg hbase hup hTF σ ![4, 10, 10] ![20, 2, 2]
      (fun i => by fin_cases i <;> simp) hm (by simp [Fin.sum_univ_three]) (fun i => by fin_cases i <;> simp)
    have := Erdos634.Draft.LaczFormal.T51g.kill_4_10_10 D T hreg σ ρ _ hm ht hu hconj
    rw [hma, hmb, hml]
    have hA' : ∀ j, A j = ((c j a * 4 + c j b * 10 : ℕ) : ℝ) * Real.pi / 24 := fun j => by rw [hAρ, ht]
    rcases this with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
    · exact t3_0 ⟨by rw [hA', h0], by rw [hA', h1], by rw [hA', h2]⟩
    · exact t3_2 ⟨by rw [hA', h0], by rw [hA', h1], by rw [hA', h2]⟩
    · exact t3_3 ⟨by rw [hA', h0], by rw [hA', h1], by rw [hA', h2]⟩

end Erdos634.Draft.LaczFormal.T51i3

#print axioms Erdos634.Draft.LaczFormal.T51i3.hkill_geo
