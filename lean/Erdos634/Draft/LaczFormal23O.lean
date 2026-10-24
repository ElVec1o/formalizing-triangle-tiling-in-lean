import Mathlib
import Erdos634.Draft.LaczFormal23N

/-!
# Laczkovich, Combinatorica 10 (1990), Theorem 23 (B5), part O: the conjugate data theorem

NOTE, UNAUDITED.  Credit: Miklos Laczkovich (Combinatorica 10 (1990), proof of Theorem 23, pp.296-297), Beeson-Zhang.

`conj_data` (statement in the header of part N): for a dissection `C` of `[0,1] x [0,H]` into congruent copies of a model with no
right angle, `n`, `A_l` with model angles `pi A_l / n`, and for each `m` prime to `4n`, `m = 1 mod 4`, numbers `t_l` (one sign for all
`l`: `(A_l m) mod n` or `n - (A_l m) mod n`) with `sum t_l = n`, the vertex equations `2 sum_l cnt V l t_l in {n, 2n, 4n}` at every tile
vertex of `C` and `2 sum_l cnt 0 l t_l = n` at the origin, the multiplicities `cnt V l` being those of `C` itself.
-/

open Erdos634.Geometry Erdos634.TilePlacement Erdos634.KMoment Erdos634.RegionDissection
open Erdos634.Laczkovich.L1990A (lcot)

namespace Erdos634.Laczkovich.L23O

open Erdos634.Laczkovich.L1990N (Rect)
open Erdos634.Laczkovich.L1990L (cotFieldOf)
open Erdos634.Laczkovich.L1990S (tauOf tauOf_spec)
open Erdos634.Laczkovich.L23B (cotQ exists_cot_hom)
open Erdos634.Laczkovich.L23F (vtx cnt vertex_sum_mem origin_vertex)
open Erdos634.Laczkovich.L23I (angleAt_mem sign_sq)
open Erdos634.Laczkovich.L23L
open Erdos634.Laczkovich.L23K (lcot_conj_s)
open Erdos634.Laczkovich.L23M (conj_signed cnt_transport)
open Erdos634.Laczkovich.L23N

theorem eq_iff_coords {F : Type*} [Field F] (ι ψ : F →+* ℝ) (s : ℝ) (hs : s = 1 ∨ s = -1)
    (a b : Plane) (a' b' : Plane) (ca cb : Fin 2 → F)
    (ha : ∀ v, a v = ι (ca v)) (hb : ∀ v, b v = ι (cb v))
    (ha0 : a' 0 = ψ (ca 0)) (ha1 : a' 1 = s * ψ (ca 1))
    (hb0 : b' 0 = ψ (cb 0)) (hb1 : b' 1 = s * ψ (cb 1)) :
    a' = b' ↔ a = b := by
  have hs0 : s ≠ 0 := by rcases hs with h | h <;> rw [h] <;> norm_num
  have key : ∀ (x y : Plane), x = y ↔ (x 0 = y 0 ∧ x 1 = y 1) := by
    intro x y
    constructor
    · rintro rfl; exact ⟨rfl, rfl⟩
    · rintro ⟨h0, h1⟩; ext i; fin_cases i <;> assumption
  rw [key, key, ha0, ha1, hb0, hb1, ha 0, ha 1, hb 0, hb 1]
  constructor
  · rintro ⟨h0, h1⟩
    exact ⟨by rw [ψ.injective h0], by rw [ψ.injective (mul_left_cancel₀ hs0 h1)]⟩
  · rintro ⟨h0, h1⟩
    exact ⟨by rw [ι.injective h0], by rw [ι.injective h1]⟩

theorem conj_data {N : ℕ} (C : CongruentRegionDissection N) {H : ℝ} (hH : 0 < H) (hreg : C.region = Rect 1 H)
    (hnr : ∀ l, angleAt C.model l ≠ Real.pi / 2) :
    ∃ (n : ℕ) (A : Fin 3 → ℕ), 0 < n ∧ (∀ l, 0 < A l ∧ A l < n) ∧
      (∀ l, angleAt C.model l = Real.pi * A l / n) ∧
      ∀ m : ℕ, m.Coprime (4 * n) → m % 4 = 1 →
        ∃ t : Fin 3 → ℕ, ((∀ l, t l = (A l * m) % n) ∨ (∀ l, t l = n - (A l * m) % n)) ∧
          ∑ l, t l = n ∧
          (∀ V ∈ vtx C.toRegionDissection,
            2 * ∑ l, cnt C.toRegionDissection (tauOf C) V l * t l = n ∨
            2 * ∑ l, cnt C.toRegionDissection (tauOf C) V l * t l = 2 * n ∨
            2 * ∑ l, cnt C.toRegionDissection (tauOf C) V l * t l = 4 * n) ∧
          2 * ∑ l, cnt C.toRegionDissection (tauOf C) 0 l * t l = n := by
  classical
  obtain ⟨n, A, hn, hA, haA⟩ := rat_angles C hH hreg hnr
  refine ⟨n, A, hn, hA, haA, ?_⟩
  intro m hm hm4
  have hpi := Real.pi_pos
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hN := exists_tile C.toRegionDissection one_pos hH hreg
  -- the field and the coordinates
  have hWF : (1 : ℝ) ∈ cotFieldOf C.model := one_mem _
  have hcoord : ∀ i k v, (C.tile i).pts k v ∈ cotFieldOf C.model :=
    Erdos634.Laczkovich.L1990R.coords_in_cotField C one_pos hH hreg hWF
  have hHF : H ∈ cotFieldOf C.model := Erdos634.Laczkovich.L1990R.H_mem C one_pos hH hreg hWF
  -- cotFieldOf ≤ cotQ n
  have hnd : ∀ l, ¬ (n : ℤ) ∣ (A l : ℤ) := by
    intro l h
    have h1 : n ∣ A l := by exact_mod_cast h
    exact absurd (Nat.le_of_dvd (hA l).1 h1) (not_le.mpr (hA l).2)
  have hcotA : ∀ l, lcot (angleAt C.model l) = lcot (((A l : ℤ) : ℝ) * Real.pi / n) := by
    intro l; rw [haA l]; congr 1; push_cast; ring
  have hF : cotFieldOf C.model ≤ cotQ n := by
    unfold cotFieldOf cotQ
    rw [Subfield.closure_le]
    rintro _ ⟨x, ⟨k, hk⟩, rfl⟩
    apply Subfield.subset_closure
    refine ⟨(A k : ℤ), hnd k, ?_⟩
    have : x = angleAt C.model k := hk
    rw [this]; exact hcotA k
  obtain ⟨Ψ, hΨ⟩ := exists_cot_hom hn hm hm4
  let ψ : cotFieldOf C.model →+* ℝ := Ψ.comp (Subfield.inclusion hF)
  let ι : cotFieldOf C.model →+* ℝ := (cotFieldOf C.model).subtype
  let c : Fin N → Fin 3 → Fin 2 → cotFieldOf C.model := fun i k v => ⟨(C.tile i).pts k v, hcoord i k v⟩
  have hc : ∀ i k v, (C.tile i).pts k v = ι (c i k v) := fun _ _ _ => rfl
  let Hf : cotFieldOf C.model := ⟨H, hHF⟩
  have hιH : ι Hf = H := rfl
  let P : ℝ := |C.model.det|
  have hP : ∀ i, |(C.tile i).det| = P := fun i => Erdos634.KConj.abs_det_congr (C.tiles_congruent i)
  have hPpos : 0 < P := abs_pos.mpr C.model.det_ne_zero
  obtain ⟨s, R', hs, hpts, hreg', hpos'⟩ := conj_signed hN C.toRegionDissection ι ψ c hc Hf
    (by rw [hιH]; exact hH) (by rw [hιH]; exact hreg) P hP
  obtain ⟨p, hpP, hrel⟩ := common_det hN C.toRegionDissection ι c hc P hP
  have hp_pos : 0 < ι p := by rw [hpP]; exact hPpos
  have hψp : ψ p ≠ 0 := by
    intro h0
    have : p = 0 := ψ.injective (by rw [h0, map_zero])
    rw [this, map_zero] at hp_pos; exact lt_irrefl _ hp_pos
  set ε : ℝ := ψ p / |ψ p| with hεdef
  have hε : ε = 1 ∨ ε = -1 := sign_sq _ hψp
  -- the remainders
  set r : Fin 3 → ℕ := fun l => (A l * m) % n with hrdef
  have hr : ∀ l, 0 < r l ∧ r l < n := by
    intro l
    refine ⟨Nat.pos_of_ne_zero fun h0 => ?_, Nat.mod_lt _ hn⟩
    have h1 : n ∣ A l * m := Nat.dvd_of_mod_eq_zero h0
    have h2 : n ∣ A l := (Nat.Coprime.dvd_of_dvd_mul_right
      (Nat.Coprime.coprime_mul_left_right hm).symm h1)
    exact absurd (Nat.le_of_dvd (hA l).1 h2) (not_le.mpr (hA l).2)
  -- psi of the model cotangents
  have hmemF : ∀ l, lcot (angleAt C.model l) ∈ cotFieldOf C.model := fun l =>
    Subfield.subset_closure ⟨angleAt C.model l, ⟨l, rfl⟩, rfl⟩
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
  -- the angles of the conjugate tiles
  let t : Fin 3 → ℕ := fun l => if ε = 1 then r l else n - r l
  have hang : ∀ i k, angleAt (R'.tile i) k = Real.pi * t (tauOf C i k) / n := by
    intro i k
    set l := tauOf C i k with hl
    have he : (ι ⟨lcot (angleAt C.model l), hmemF l⟩) = lcot (angleAt (C.tile i) k) := by
      show lcot (angleAt C.model l) = _
      rw [(tauOf_spec C i k).1]
    have h1 := lcot_conj_s ι ψ (C.tile i) (R'.tile i) (c i) (fun k v => hc i k v) s hs (hpts i) p hp_pos
      (hrel i) k _ he
    rw [hψe] at h1
    have h2 := conj_angle_formula (hr l).1 (hr l).2 hε (angleAt_mem _ _) (by rw [h1]; ring)
    rcases h2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · simp only [t, if_pos h3]; exact h4
    · have : ¬ (ε = 1) := by rw [h3]; norm_num
      simp only [t, if_neg this]; exact h4
  -- sum of the t's
  have htsum : ∑ l, t l = n := by
    have hi0 : Fin N := ⟨0, hN⟩
    have h1 := angleAt_sum (R'.tile hi0)
    simp only [hang] at h1
    have h2 : ∑ k, Real.pi * (t (tauOf C hi0 k) : ℝ) / n = ∑ l, Real.pi * (t l : ℝ) / n :=
      Equiv.sum_comp (tauOf C hi0) (fun l => Real.pi * (t l : ℝ) / n)
    rw [h2, ← Finset.sum_div, ← Finset.mul_sum] at h1
    have h3 : ((∑ l, t l : ℕ) : ℝ) = n := by
      push_cast
      field_simp at h1
      nlinarith
    exact_mod_cast h3
  refine ⟨t, ?_, htsum, ?_, ?_⟩
  · rcases hε with h | h
    · left; intro l; simp only [t, if_pos h]; rfl
    · right; intro l
      have : ¬ (ε = 1) := by rw [h]; norm_num
      simp only [t, if_neg this]; rfl
  · -- vertex equations
    have hlab' : ∀ i k, angleAt (R'.tile i) k = (fun l => Real.pi * t l / n) (tauOf C i k) := hang
    have hinj : ∀ i k i' k', (R'.tile i).pts k = (R'.tile i').pts k' ↔
        (C.tile i).pts k = (C.tile i').pts k' := by
      intro i k i' k'
      exact eq_iff_coords ι ψ s hs _ _ _ _ (c i k) (c i' k') (fun v => hc i k v) (fun v => hc i' k' v)
        (hpts i k).1 (hpts i k).2 (hpts i' k').1 (hpts i' k').2
    intro V hV
    obtain ⟨⟨i0, k0⟩, _, rfl⟩ := Finset.mem_image.mp hV
    have hV' : (R'.tile i0).pts k0 ∈ vtx R' :=
      Finset.mem_image.mpr ⟨(i0, k0), Finset.mem_univ _, rfl⟩
    have h := vertex_sum_mem (R := R') (lab := tauOf C) (a := fun l => Real.pi * t l / n)
      one_pos hpos' hreg' hlab' hV'
    have hcn : ∀ l, cnt R' (tauOf C) ((R'.tile i0).pts k0) l =
        cnt C.toRegionDissection (tauOf C) ((C.tile i0).pts k0) l :=
      fun l => cnt_transport C.toRegionDissection R' (tauOf C) hinj i0 k0 l
    simp only [hcn] at h
    have hsumR : ∑ l, (cnt C.toRegionDissection (tauOf C) ((C.tile i0).pts k0) l : ℝ) * (Real.pi * t l / n)
        = Real.pi / n * ((∑ l, cnt C.toRegionDissection (tauOf C) ((C.tile i0).pts k0) l * t l : ℕ) : ℝ) := by
      push_cast
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun l _ => by ring)
    rw [hsumR] at h
    set S : ℕ := ∑ l, cnt C.toRegionDissection (tauOf C) ((C.tile i0).pts k0) l * t l with hS
    have hpn : 0 < Real.pi / n := by positivity
    rcases h with h | h | h
    · left
      have : (2 * S : ℝ) = n := by
        field_simp at h; nlinarith
      exact_mod_cast this
    · right; left
      have : (2 * S : ℝ) = 2 * n := by
        field_simp at h; nlinarith
      exact_mod_cast this
    · right; right
      have : (2 * S : ℝ) = 4 * n := by
        field_simp at h; nlinarith
      exact_mod_cast this
  · -- the origin
    have hlab' : ∀ i k, angleAt (R'.tile i) k = (fun l => Real.pi * t l / n) (tauOf C i k) := hang
    have hinj : ∀ i k i' k', (R'.tile i).pts k = (R'.tile i').pts k' ↔
        (C.tile i).pts k = (C.tile i').pts k' := by
      intro i k i' k'
      exact eq_iff_coords ι ψ s hs _ _ _ _ (c i k) (c i' k') (fun v => hc i k v) (fun v => hc i' k' v)
        (hpts i k).1 (hpts i k).2 (hpts i' k').1 (hpts i' k').2
    obtain ⟨h0, _⟩ := origin_vertex (R := C.toRegionDissection) (lab := tauOf C)
      (a := fun l => angleAt C.model l) one_pos hH hreg (fun i k => (tauOf_spec C i k).1)
    obtain ⟨⟨i0, k0⟩, _, hik⟩ := Finset.mem_image.mp h0
    have hz : (C.tile i0).pts k0 = 0 := hik
    have hz' : (R'.tile i0).pts k0 = 0 := by
      have hc0 : c i0 k0 0 = 0 := ι.injective (by rw [← hc i0 k0 0, hz]; simp)
      have hc1 : c i0 k0 1 = 0 := ι.injective (by rw [← hc i0 k0 1, hz]; simp)
      ext i; fin_cases i
      · show (R'.tile i0).pts k0 0 = 0
        rw [(hpts i0 k0).1, hc0, map_zero]
      · show (R'.tile i0).pts k0 1 = 0
        rw [(hpts i0 k0).2, hc1, map_zero]; simp
    obtain ⟨_, h⟩ := origin_vertex (R := R') (lab := tauOf C) (a := fun l => Real.pi * t l / n)
      one_pos hpos' hreg' hlab'
    have hcn : ∀ l, cnt R' (tauOf C) 0 l = cnt C.toRegionDissection (tauOf C) 0 l := by
      intro l
      have := cnt_transport C.toRegionDissection R' (tauOf C) hinj i0 k0 l
      rwa [hz, hz'] at this
    simp only [hcn] at h
    have hsumR : ∑ l, (cnt C.toRegionDissection (tauOf C) 0 l : ℝ) * (Real.pi * t l / n)
        = Real.pi / n * ((∑ l, cnt C.toRegionDissection (tauOf C) 0 l * t l : ℕ) : ℝ) := by
      push_cast
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun l _ => by ring)
    rw [hsumR] at h
    have : (2 * (∑ l, cnt C.toRegionDissection (tauOf C) 0 l * t l : ℕ) : ℝ) = n := by
      field_simp at h; nlinarith
    exact_mod_cast this

end Erdos634.Laczkovich.L23O
