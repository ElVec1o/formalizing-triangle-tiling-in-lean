import Mathlib
import Erdos634.Draft.LaczFormal23Z
import Erdos634.Draft.LaczFormalDM140T51f6

/-!
# Laczkovich, Discrete Math. 140 (1995) Thm 5.1, ingredient C4 (angles): the conjugate dissection of a triangle by similar tiles

NOTE, UNAUDITED.  Credit: Miklos Laczkovich (Combinatorica 10 (1990), Lemma 12 and Thm 23 proof; DM 140 (1995) Thm 5.1), Beeson-Zhang.

`conj_angles_tri`: `C` a `SimilarRegionDissection` of a triangle `T` standing on the x-axis (`T.pts 0, T.pts 1` horizontal, third vertex above) whose
vertex coordinates lie in the cotangent field of the model (`T51f4.coords_tri` then puts all tile coordinates there).  Model angles `pi A_l / n`.
For `m` prime to `4 n`, `m = 1 (mod 4)` (the automorphism `exists_cot_hom`) there is a `RegionDissection` `R'` of a triangle `T'`
(the `psi`-image of `T`) with the same combinatorics (`hinj`), tile corners `psi(c)`, and tile angles `pi t_l / n`, where
`t_l = (m A_l) mod n` for all `l` or `n - (m A_l) mod n` for all `l`, `sum t = n`; the corners of `T'` are the images of the corners of `T`.
This is the triangle analogue of the first half of `L23Z.conj_data_S` with `conj_tri_full_S` (part f5) in place of `conj_signed_S`.
-/

open Erdos634.Geometry Erdos634.TilePlacement Erdos634.KMoment Erdos634.RegionDissection
open Erdos634.Laczkovich.L1990A (lcot)

namespace Erdos634.Draft.LaczFormal.T51f7

open Erdos634.Laczkovich.L1990H (modelAngles)
open Erdos634.Laczkovich.L23B (cotQ exists_cot_hom)
open Erdos634.Laczkovich.L23I (angleAt_mem sign_sq)
open Erdos634.Laczkovich.L23L
open Erdos634.Laczkovich.L23K (lcot_conj_s)
open Erdos634.Laczkovich.L23O (eq_iff_coords)
open Erdos634.Laczkovich.L23W (cotFieldS)
open Erdos634.Laczkovich.L23Y
open Erdos634.Laczkovich.L23Z (exists_p)
open Erdos634.Draft.LaczFormal.T51f4 (coords_tri vertex_is_tile_vertex)
open Erdos634.Draft.LaczFormal.T51f5 (conj_tri_full_S)

theorem conj_angles_tri {N : ℕ} (C : SimilarRegionDissection N) (hN : 0 < N) (T : Tri) (hreg : C.region = T.carrier)
    (hbase : (T.pts 1 - T.pts 0) 1 = 0) (hup : T.pts 0 1 ≤ T.pts 2 1)
    (hTF : ∀ k v, T.pts k v ∈ cotFieldS (modelAngles C.model))
    {n : ℕ} {A : Fin 3 → ℕ} (hn : 0 < n) (hA : ∀ l, 0 < A l ∧ A l < n)
    (haA : ∀ l, angleAt C.model l = Real.pi * A l / n) (m : ℕ) (hm : m.Coprime (4 * n)) (hm4 : m % 4 = 1) :
    ∃ (R' : RegionDissection N) (t : Fin 3 → ℕ) (T' : Tri),
      ((∀ l, t l = (A l * m) % n) ∨ (∀ l, t l = n - (A l * m) % n)) ∧ ∑ l, t l = n ∧
      (∀ i k, angleAt (R'.tile i) k = Real.pi * t (labOf C i k) / n) ∧ R'.region = T'.carrier ∧
      (∀ i k i' k', (R'.tile i).pts k = (R'.tile i').pts k' ↔ (C.tile i).pts k = (C.tile i').pts k') ∧
      (∀ j, ∃ i k, (C.tile i).pts k = T.pts j ∧ (R'.tile i).pts k = T'.pts j) := by
  classical
  have hpi := Real.pi_pos
  have hpos : ∀ l, 0 < angleAt C.model l := fun l => (angleAt_mem _ l).1
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hcoord : ∀ i k v, (C.tile i).pts k v ∈ cotFieldS (modelAngles C.model) :=
    coords_tri C.toRegionDissection (modelAngles C.model) (hS_similar C) T hreg hbase hup hTF
  have hnd : ∀ l, ¬ (n : ℤ) ∣ (A l : ℤ) := by
    intro l h
    have h1 : n ∣ A l := by exact_mod_cast h
    exact absurd (Nat.le_of_dvd (hA l).1 h1) (not_le.mpr (hA l).2)
  have hcotA : ∀ l, lcot (angleAt C.model l) = lcot (((A l : ℤ) : ℝ) * Real.pi / n) := by
    intro l; rw [haA l]; congr 1; push_cast; ring
  have hF : cotFieldS (modelAngles C.model) ≤ cotQ n := by
    unfold cotFieldS cotQ
    rw [Subfield.closure_le]
    rintro _ ⟨x, ⟨k, hk⟩, rfl⟩
    apply Subfield.subset_closure
    refine ⟨(A k : ℤ), hnd k, ?_⟩
    have : x = angleAt C.model k := hk
    rw [this]; exact hcotA k
  obtain ⟨Ψ, hΨ⟩ := exists_cot_hom hn hm hm4
  let ψ : cotFieldS (modelAngles C.model) →+* ℝ := Ψ.comp (Subfield.inclusion hF)
  let ι : cotFieldS (modelAngles C.model) →+* ℝ := (cotFieldS (modelAngles C.model)).subtype
  let c : Fin N → Fin 3 → Fin 2 → cotFieldS (modelAngles C.model) := fun i k v => ⟨(C.tile i).pts k v, hcoord i k v⟩
  have hc : ∀ i k v, (C.tile i).pts k v = ι (c i k v) := fun _ _ _ => rfl
  let d : Fin 3 → Fin 2 → cotFieldS (modelAngles C.model) := fun k v => ⟨T.pts k v, hTF k v⟩
  have hd : ∀ k v, T.pts k v = ι (d k v) := fun _ _ => rfl
  have hmemF : ∀ l, lcot (angleAt C.model l) ∈ cotFieldS (modelAngles C.model) := fun l =>
    Subfield.subset_closure ⟨angleAt C.model l, ⟨l, rfl⟩, rfl⟩
  obtain ⟨p, hpι, hrel⟩ := exists_p C.toRegionDissection ι c hc
  have hp_pos : ∀ i, 0 < ι (p i) := fun i => by rw [hpι i]; exact abs_pos.mpr (C.tile i).det_ne_zero
  have hdet_ne : ∀ i, Erdos634.KMoment.detc (c i) ≠ 0 := fun i =>
    Erdos634.H1hCT.detc_ne_of_coords ι _ _ (hc i)
  have hψ : (∀ i, 0 < ψ (p i)) ∨ (∀ i, ψ (p i) < 0) := by
    refine sign_uniform ι ψ (fun i => C.tile i) (fun i => Erdos634.H1hCT.conjTri ψ (c i) (hdet_ne i)) c
      (fun i k v => hc i k v) (fun i k v => Erdos634.H1hCT.conjTri_pts ψ (c i) (hdet_ne i) k v) p hp_pos hrel
      (labOf C) (fun l => ⟨lcot (angleAt C.model l), hmemF l⟩) ?_
    intro i k
    show lcot (angleAt C.model (labOf C i k)) = _
    rw [labOf_spec C i k]
  obtain ⟨R', hpts, hreg'⟩ := conj_tri_full_S hN C.toRegionDissection ι ψ c hc T d hd hreg p hpι hψ
  obtain ⟨ε, hε, hεi⟩ : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∀ i, ψ (p i) / |ψ (p i)| = ε := by
    rcases hψ with h | h
    · exact ⟨1, Or.inl rfl, fun i => by rw [abs_of_pos (h i)]; exact div_self (h i).ne'⟩
    · exact ⟨-1, Or.inr rfl, fun i => by rw [abs_of_neg (h i), div_neg, div_self (h i).ne]⟩
  set r : Fin 3 → ℕ := fun l => (A l * m) % n with hrdef
  have hr : ∀ l, 0 < r l ∧ r l < n := by
    intro l
    refine ⟨Nat.pos_of_ne_zero fun h0 => ?_, Nat.mod_lt _ hn⟩
    have h1 : n ∣ A l * m := Nat.dvd_of_mod_eq_zero h0
    have h2 : n ∣ A l := (Nat.Coprime.dvd_of_dvd_mul_right
      (Nat.Coprime.coprime_mul_left_right hm).symm h1)
    exact absurd (Nat.le_of_dvd (hA l).1 h2) (not_le.mpr (hA l).2)
  have hψe : ∀ l, ψ ⟨lcot (angleAt C.model l), hmemF l⟩ = lcot (Real.pi * r l / n) := by
    intro l
    have hmemQ : lcot (((A l : ℤ) : ℝ) * Real.pi / n) ∈ cotQ n :=
      Subfield.subset_closure ⟨(A l : ℤ), hnd l, rfl⟩
    have hsub : Subfield.inclusion hF ⟨lcot (angleAt C.model l), hmemF l⟩ =
        ⟨lcot (((A l : ℤ) : ℝ) * Real.pi / n), hmemQ⟩ := Subtype.ext (hcotA l)
    show Ψ (Subfield.inclusion hF ⟨lcot (angleAt C.model l), hmemF l⟩) = _
    rw [hsub, hΨ (A l : ℤ) (hnd l) hmemQ]
    have hdm : n * ((A l * m) / n) + r l = A l * m := Nat.div_add_mod (A l * m) n
    have hx : (((A l : ℤ) * (m : ℤ) : ℤ) : ℝ) * Real.pi / n
        = Real.pi * r l / n + ((A l * m) / n : ℕ) * Real.pi := by
      have : (((A l : ℤ) * (m : ℤ) : ℤ) : ℝ) = ((A l * m : ℕ) : ℝ) := by push_cast; ring
      have hcast : ((A l * m : ℕ) : ℝ) = n * ((A l * m / n : ℕ) : ℝ) + r l := by exact_mod_cast hdm.symm
      rw [this, hcast]
      field_simp
      ring
    rw [hx, lcot_add_nat_pi]
  let t : Fin 3 → ℕ := fun l => if ε = 1 then r l else n - r l
  have hang : ∀ i k, angleAt (R'.tile i) k = Real.pi * t (labOf C i k) / n := by
    intro i k
    set l := labOf C i k with hl
    have he : (ι ⟨lcot (angleAt C.model l), hmemF l⟩) = lcot (angleAt (C.tile i) k) := by
      show lcot (angleAt C.model l) = _
      rw [labOf_spec C i k]
    have h1 := lcot_conj_s ι ψ (C.tile i) (R'.tile i) (c i) (fun k v => hc i k v) 1 (Or.inl rfl)
      (fun k => ⟨hpts i k 0, by rw [one_mul]; exact hpts i k 1⟩) (p i) (hp_pos i) (hrel i) k _ he
    rw [hψe, hεi i] at h1
    have h2 := conj_angle_formula (hr l).1 (hr l).2 hε (angleAt_mem _ _) (by rw [h1]; ring)
    rcases h2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · simp only [t, if_pos h3]; exact h4
    · have : ¬ (ε = 1) := by rw [h3]; norm_num
      simp only [t, if_neg this]; exact h4
  have htsum : ∑ l, t l = n := by
    have hi0 : Fin N := ⟨0, hN⟩
    have h1 := Erdos634.Laczkovich.L23L.angleAt_sum (R'.tile hi0)
    simp only [hang] at h1
    have h2 : ∑ k, Real.pi * (t (labOf C hi0 k) : ℝ) / n = ∑ l, Real.pi * (t l : ℝ) / n :=
      Equiv.sum_comp (labOf C hi0) (fun l => Real.pi * (t l : ℝ) / n)
    rw [h2, ← Finset.sum_div, ← Finset.mul_sum] at h1
    have h3 : ((∑ l, t l : ℕ) : ℝ) = n := by
      push_cast
      field_simp at h1
      nlinarith
    exact_mod_cast h3
  have hdT : detc d ≠ 0 := Erdos634.H1hCT.detc_ne_of_coords ι T d hd
  refine ⟨R', t, Erdos634.H1hCT.conjTri ψ d hdT, ?_, htsum, hang, hreg', ?_, ?_⟩
  · rcases hε with h | h
    · left; intro l; simp only [t, if_pos h]; rfl
    · right; intro l
      have : ¬ (ε = 1) := by rw [h]; norm_num
      simp only [t, if_neg this]; rfl
  · intro i k i' k'
    exact eq_iff_coords ι ψ 1 (Or.inl rfl) _ _ _ _ (c i k) (c i' k') (fun v => hc i k v) (fun v => hc i' k' v)
      (hpts i k 0) (by rw [one_mul]; exact hpts i k 1) (hpts i' k' 0) (by rw [one_mul]; exact hpts i' k' 1)
  · intro j
    obtain ⟨i, k, hik⟩ := vertex_is_tile_vertex C.toRegionDissection T hreg j
    refine ⟨i, k, hik, ?_⟩
    have hcd : ∀ v, c i k v = d j v := fun v => ι.injective (by rw [← hc i k v, hik]; exact hd j v)
    ext v; fin_cases v
    · show (R'.tile i).pts k 0 = _
      rw [hpts i k 0, hcd 0, Erdos634.H1hCT.conjTri_pts]; rfl
    · show (R'.tile i).pts k 1 = _
      rw [hpts i k 1, hcd 1, Erdos634.H1hCT.conjTri_pts]; rfl

end Erdos634.Draft.LaczFormal.T51f7
