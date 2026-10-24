-- Draft/LaczFormalDM140T51i2.lean -- Laczkovich (Discrete Math. 140 (1995)) Thm 5.1, wiring part 2: `ConjTile` is DERIVED from the geometry.
--   `conjTile_geo`: for a similar dissection of a triangle (normalised target, `T51f8.triConjData_of_geometry`), every prime-to-`2n` `k` gives the conjugate
--   data `ConjTile` (conjugate numerators `{k a/n}` or `1 - {k a/n}`, conjugate corner total `n`, conjugate vertex sums `n` or `2n` for the non-corner vertices).
--   The multiplier `m` of the geometry theorem (`m = 1 mod 4`) is `k` or `k (4n - 1)` (`= -k mod n`).
-- NOTE, UNAUDITED.  Credit: Laczkovich (Discrete Math. 140 (1995) Thm 5.1), Beeson-Zhang.
import Erdos634.Draft.LaczFormalDM140T51i1
import Erdos634.Draft.LaczFormalDM140T51d9
import Erdos634.Draft.LaczFormalDM140T51f8

open scoped Classical
open Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal.RG Erdos634.TilePlacement
open Erdos634.Laczkovich.L1990H (modelAngles)
open Erdos634.Laczkovich.L23W (cotFieldS)
open Erdos634.Draft.LaczFormal4 (sum3)
open Erdos634.Draft.LaczFormal4.T51d (ConjTile cj)

namespace Erdos634.Draft.LaczFormal.T51i2

variable {N : ℕ}

theorem mod_neg {n u : ℕ} (hn : 0 < n) (hu : u % n ≠ 0) : (u * (4 * n - 1)) % n = n - u % n := by
  have hX : u * (4 * n - 1) + u = n * (4 * u) := by
    obtain ⟨j, hj⟩ : ∃ j, 4 * n = j + 1 := ⟨4 * n - 1, by omega⟩
    have : 4 * n - 1 = j := by omega
    rw [this]
    calc u * j + u = u * (j + 1) := by ring
      _ = u * (4 * n) := by rw [hj]
      _ = n * (4 * u) := by ring
  have h1 : ((u * (4 * n - 1)) % n + u % n) % n = 0 := by
    rw [← Nat.add_mod, hX, Nat.mul_mod_right]
  have hx := Nat.mod_lt (u * (4 * n - 1)) hn
  have hy := Nat.mod_lt u hn
  have hy0 : 0 < u % n := Nat.pos_of_ne_zero hu
  obtain ⟨j, hj⟩ := Nat.dvd_of_mod_eq_zero h1
  rcases j with _ | _ | j
  · simp at hj; omega
  · simp at hj; omega
  · exfalso; nlinarith

theorem exists_m {n k : ℕ} (hn : 0 < n) (hk : Nat.Coprime k (2 * n)) :
    ∃ m : ℕ, Nat.Coprime m (4 * n) ∧ m % 4 = 1 ∧
      ((∀ s, (s * m) % n = (s * k) % n) ∨ (∀ s, (s * k) % n ≠ 0 → (s * m) % n = n - (s * k) % n)) := by
  have hk2 : Nat.Coprime k 2 := Nat.Coprime.coprime_dvd_right (dvd_mul_right 2 n) hk
  have hkn : Nat.Coprime k n := Nat.Coprime.coprime_dvd_right (dvd_mul_left n 2) hk
  have hk4 : Nat.Coprime k (4 * n) := by
    have h4 : Nat.Coprime k 4 := by
      have := Nat.Coprime.pow_right 2 hk2
      simpa using this
    exact Nat.Coprime.mul_right h4 hkn
  have hodd : k % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one k with h | h
    · exfalso
      have : 2 ∣ k := Nat.dvd_of_mod_eq_zero h
      have := Nat.Coprime.eq_one_of_dvd hk2.symm this
      omega
    · exact h
  by_cases h1 : k % 4 = 1
  · exact ⟨k, hk4, h1, Or.inl (fun s => rfl)⟩
  · have h3 : k % 4 = 3 := by omega
    refine ⟨k * (4 * n - 1), ?_, ?_, Or.inr ?_⟩
    · have hc : Nat.Coprime (4 * n - 1) (4 * n) := by
        obtain ⟨j, hj⟩ : ∃ j, 4 * n = j + 1 := ⟨4 * n - 1, by omega⟩
        have : 4 * n - 1 = j := by omega
        rw [this, hj]; simp
      exact Nat.Coprime.mul hk4 hc
    · have h4 : (4 * n - 1) % 4 = 3 := by omega
      rw [Nat.mul_mod, h3, h4]
    · intro s hs
      have := mod_neg (u := s * k) hn hs
      calc s * (k * (4 * n - 1)) % n = (s * k) * (4 * n - 1) % n := by rw [mul_assoc]
        _ = n - (s * k) % n := this

theorem cj_pos {n k a : ℕ} (hn : 0 < n) (hk : Nat.Coprime k n) (ha : 0 < a) (han : a < n) (η : Bool) :
    0 < cj n k a η ∧ cj n k a η < n + 1 := by
  have hr : (k * a) % n ≠ 0 := by
    intro h
    have hd : n ∣ k * a := Nat.dvd_of_mod_eq_zero h
    have : n ∣ a := (Nat.Coprime.dvd_of_dvd_mul_left hk.symm hd)
    have := Nat.le_of_dvd ha this
    omega
  have hlt := Nat.mod_lt (k * a) hn
  cases η <;> simp [cj] <;> omega

theorem conjTile_geo (D : SimRD N) (hN : 0 < N) (T : Tri) (hreg : D.region = T.carrier)
    (hbase : (T.pts 1 - T.pts 0) 1 = 0) (hup : T.pts 0 1 ≤ T.pts 2 1)
    (hTF : ∀ k v, T.pts k v ∈ cotFieldS (modelAngles D.model))
    {n : ℕ} (hn : 0 < n) (na : Fin 3 → ℕ) (hlt : ∀ l, 0 < na l ∧ na l < n)
    (haA : ∀ l, D.model.angleAt l = Real.pi * na l / n)
    (idx : Fin N → Equiv.Perm (Fin 3)) (hidxA : ∀ i v, D.model.angleAt (idx i v) = (D.tile i).angleAt v)
    (c : Fin 3 → Fin 3 → ℕ) (ρ : Equiv.Perm (Fin 3)) (hc : ∀ i l, c i l = scnt D idx (T.pts (ρ i)) l)
    (a b ℓ : Fin 3) (hab : a ≠ b) (hal : a ≠ ℓ) (hbl : b ≠ ℓ) (hzero : ∀ i, c i ℓ = 0)
    (Rz : (Fin 3 → ℕ) → Prop)
    (hRz : ∀ x, Rz x → ∃ X, (∃ j k, (D.tile j).pts k = X) ∧ (∀ j, X ≠ T.pts j) ∧ ∀ l, x l = scnt D idx X l) :
    ConjTile n (na a) (na b) (na ℓ) (∑ i, c i a) (∑ i, c i b) (fun w => ∃ x, Rz x ∧ w = (x a, x b, x ℓ)) := by
  intro k hk
  have hkn : Nat.Coprime k n := Nat.Coprime.coprime_dvd_right (dvd_mul_left n 2) hk
  obtain ⟨m, hm4n, hm4, hmk⟩ := exists_m hn hk
  obtain ⟨t, hts, hsum, hTC⟩ := Erdos634.Draft.LaczFormal.T51f8.triConjData_of_geometry D hN T hreg hbase hup hTF
    (n := n) (A := na) hn hlt haA m hm4n hm4 (Equiv.refl _)
  have hrne : ∀ l, (na l * k) % n ≠ 0 := by
    intro l h
    have hd : n ∣ na l * k := Nat.dvd_of_mod_eq_zero h
    have : n ∣ na l := (Nat.Coprime.dvd_of_dvd_mul_right hkn.symm hd)
    have := Nat.le_of_dvd (hlt l).1 this
    have := (hlt l).2
    omega
  have hcjt : ∀ l, cj n k (na l) true = (na l * k) % n := fun l => by simp [cj, mul_comm]
  have hcjf : ∀ l, cj n k (na l) false = n - (na l * k) % n := fun l => by simp [cj, mul_comm]
  have hu : ∃ η : Bool, ∀ l, t l = cj n k (na l) η := by
    rcases hts with h | h <;> rcases hmk with hm | hm
    · refine ⟨true, fun l => ?_⟩
      rw [h l, hm (na l), hcjt]
    · refine ⟨false, fun l => ?_⟩
      rw [h l, hm (na l) (hrne l), hcjf]
    · refine ⟨false, fun l => ?_⟩
      rw [h l, hm (na l), hcjf]
    · refine ⟨true, fun l => ?_⟩
      have hr := hrne l
      have hl := Nat.mod_lt (na l * k) hn
      rw [h l, hm (na l) hr, hcjt]; omega
  obtain ⟨η, hη⟩ := hu
  refine ⟨η, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (cj_pos hn hkn (hlt a).1 (hlt a).2 η).1
  · exact (cj_pos hn hkn (hlt b).1 (hlt b).2 η).1
  · exact (cj_pos hn hkn (hlt ℓ).1 (hlt ℓ).2 η).1
  · rw [← hη a, ← hη b, ← hη ℓ, ← sum3 t a b ℓ hab hal hbl]; exact hsum
  · -- corner total
    have hT' := hTC idx hidxA
    obtain ⟨hV, u'', hu1, hu2⟩ := hT'
    have e1 : ∑ j, ∑ i, t i * scnt D idx (T.pts j) i = n := by
      have : ∀ j, ∑ i, (fun i => t ((Equiv.refl (Fin 3)) i)) i * scnt D idx (T.pts j) ((Equiv.refl (Fin 3)) i) = u'' j := hu2
      simp only [Equiv.refl_apply] at this
      rw [Finset.sum_congr rfl (fun j _ => this j)]; simpa using hu1
    have e2 : ∑ j, ∑ i, t i * scnt D idx (T.pts (ρ j)) i = n := by
      rw [Equiv.sum_comp ρ (fun j => ∑ i, t i * scnt D idx (T.pts j) i)]; exact e1
    have e3 : ∑ j, ∑ i, t i * c j i = n := by
      rw [← e2]; exact Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun i _ => by rw [hc]))
    have e4 : ∑ j, ∑ i, t i * c j i = ∑ i, t i * ∑ j, c j i := by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl (fun i _ => by rw [Finset.mul_sum])
    rw [e4, sum3 (fun i => t i * ∑ j, c j i) a b ℓ hab hal hbl] at e3
    have hl0 : ∑ j, c j ℓ = 0 := Finset.sum_eq_zero (fun j _ => hzero j)
    rw [hl0, hη a, hη b] at e3
    simpa [mul_comm] using e3
  · intro w ⟨x, hx, hw⟩
    obtain ⟨X, hXv, hXn, hXx⟩ := hRz x hx
    have := (hTC idx hidxA).1 X hXv hXn
    have hs : ∑ i, t i * scnt D idx X i = x a * t a + x b * t b + x ℓ * t ℓ := by
      rw [sum3 (fun i => t i * scnt D idx X i) a b ℓ hab hal hbl, hXx a, hXx b, hXx ℓ]; ring
    simp only [Equiv.refl_apply] at this
    rw [hs] at this
    subst hw
    simp only [hη a, hη b, hη ℓ] at this
    simpa using this

end Erdos634.Draft.LaczFormal.T51i2

#print axioms Erdos634.Draft.LaczFormal.T51i2.conjTile_geo
