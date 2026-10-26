import Mathlib
import Erdos634.Draft.LaczFormal23Y
import Erdos634.Draft.LaczFormal23V
import Erdos634.Draft.LaczFormal23O
import Erdos634.Draft.LaczFormal1990Z

/-!
# Laczkovich, Combinatorica 10 (1990), Theorem 23 (B5), part Z: Theorem 23 for tiles that are merely SIMILAR

NOTE, UNAUDITED.  Credit: Miklos Laczkovich (Combinatorica 10 (1990), Theorem 23, p.300; Lemmas 6, 12, 22), Beeson-Zhang.

(Audit CH3 N2, 2026-10-26: this file proves `exists_p`, `rat_angles_S`, `conj_data_S`; `thm23_similar_unit` and `thm23_similar` are assembled in part ZA, `LaczFormal23ZA`.)

`thm23_similar_unit`: a `SimilarRegionDissection` of `[0,1] x [0,H]` (tiles equiangular to a model, arbitrary scales): the model has a
right angle or its angles are, in some order, `(pi/12, pi/4, 2pi/3)`, `(pi/8, pi/4, 5pi/8)`, `(pi/6, pi/6, 2pi/3)`, `(pi/4, pi/3, 5pi/12)`.
`thm23_similar`: the same for an arbitrary rectangle.  This is the full printed Theorem 23 (a triangle tiles a rectangle by similar pieces).
Route: the congruent proof (parts A-V) with (i) coordinates in the cotangent field from part W (the proofs only use the within-tile
relation of directions), (ii) the conjugate dissection with tile areas `iota(p_i)` of part X, (iii) the uniform orientation of the conjugate
(`sign_uniform`, part Y), and the unchanged arithmetic `thm23_arith`.
-/

open Erdos634.Geometry Erdos634.TilePlacement Erdos634.KMoment Erdos634.RegionDissection
open Erdos634.Laczkovich.L1990A (lcot)

namespace Erdos634.Laczkovich.L23Z

open Erdos634.Laczkovich.L1990N (Rect)
open Erdos634.Laczkovich.L1990H (modelAngles)
open Erdos634.Laczkovich.L23B (cotQ exists_cot_hom)
open Erdos634.Laczkovich.L23F (vtx cnt vertex_sum_mem origin_vertex total_cnt)
open Erdos634.Laczkovich.L23G (lemma22_labelled)
open Erdos634.Laczkovich.L23I (angleAt_mem sign_sq)
open Erdos634.Laczkovich.L23L
open Erdos634.Laczkovich.L23K (lcot_conj_s)
open Erdos634.Laczkovich.L23M (cnt_transport)
open Erdos634.Laczkovich.L23N (exists_tile)
open Erdos634.Laczkovich.L23O (eq_iff_coords)
open Erdos634.Laczkovich.L23W (cotFieldS coords_S H_mem_S)
open Erdos634.Laczkovich.L23Y
open Erdos634.Laczkovich.L23V (T4pi sumA_of nrA_of T4pi_of)
open Erdos634.Laczkovich.L23U (thm23_arith)

theorem exists_p {F : Type*} [Field F] [CharZero F] {N : ℕ} (R : RegionDissection N) (ι : F →+* ℝ)
    (c : Fin N → Fin 3 → Fin 2 → F) (hc : ∀ i k v, (R.tile i).pts k v = ι (c i k v)) :
    ∃ p : Fin N → F, (∀ i, ι (p i) = |(R.tile i).det|) ∧
      ∀ i, detc (c i) = p i ∨ detc (c i) = -p i := by
  classical
  refine ⟨fun i => if 0 < ι (detc (c i)) then detc (c i) else -detc (c i), fun i => ?_, fun i => ?_⟩
  · have h := Erdos634.H1hCT.det_of_coords ι (R.tile i) (c i) (hc i)
    by_cases hq : 0 < ι (detc (c i))
    · beta_reduce; rw [if_pos hq, h, abs_of_pos hq]
    · beta_reduce; rw [if_neg hq, map_neg, h]
      have : ι (detc (c i)) ≤ 0 := not_lt.mp hq
      rw [abs_of_nonpos this]
  · by_cases hq : 0 < ι (detc (c i))
    · left; simp [hq]
    · right; simp [hq]

theorem rat_angles_S {N : ℕ} (C : SimilarRegionDissection N) {H : ℝ} (hH : 0 < H) (hreg : C.region = Rect 1 H)
    (hnr : ∀ l, angleAt C.model l ≠ Real.pi / 2) :
    ∃ (n : ℕ) (A : Fin 3 → ℕ), 0 < n ∧ (∀ l, 0 < A l ∧ A l < n) ∧
      (∀ l, angleAt C.model l = Real.pi * A l / n) := by
  have hpi := Real.pi_pos
  have hpos : ∀ l, 0 < angleAt C.model l := fun l => (angleAt_mem _ l).1
  have hsum : ∑ l, angleAt C.model l = Real.pi := angleAt_sum C.model
  have hlab : ∀ i k, angleAt (C.tile i) k = angleAt C.model (labOf C i k) := fun i k => labOf_spec C i k
  have rat := lemma22_labelled C.toRegionDissection (labOf C) (fun l => angleAt C.model l) one_pos hH hreg
    hlab hpos hsum hnr
  choose q hq using rat
  replace hq : ∀ l, angleAt C.model l = (q l : ℝ) * Real.pi := fun l => hq l
  have hqpos : ∀ l, 0 < q l := by
    intro l
    have h1 := hpos l
    rw [hq l] at h1
    have : (0 : ℝ) < (q l : ℝ) := by
      by_contra hh; push Not at hh; nlinarith
    exact_mod_cast this
  obtain ⟨n, hn, A, hA⟩ := exists_common_den q hqpos
  have haA : ∀ l, angleAt C.model l = Real.pi * A l / n := by
    intro l
    rw [hq l, hA l]; push_cast; ring
  refine ⟨n, A, hn, fun l => ⟨?_, ?_⟩, haA⟩
  · have h1 := hpos l
    rw [haA l] at h1
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have : (0 : ℝ) < A l := by
      by_contra hh; push Not at hh
      have : Real.pi * A l ≤ 0 := by nlinarith
      have : Real.pi * A l / n ≤ 0 := div_nonpos_of_nonpos_of_nonneg this hn'.le
      linarith
    exact_mod_cast this
  · have h1 := (angleAt_mem C.model l).2
    rw [haA l] at h1
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [div_lt_iff₀ hn'] at h1
    have : (A l : ℝ) < n := by nlinarith
    exact_mod_cast this


theorem conj_data_S {N : ℕ} (C : SimilarRegionDissection N) {H : ℝ} (hH : 0 < H) (hreg : C.region = Rect 1 H)
    (hnr : ∀ l, angleAt C.model l ≠ Real.pi / 2) :
    ∃ (n : ℕ) (A : Fin 3 → ℕ), 0 < n ∧ (∀ l, 0 < A l ∧ A l < n) ∧
      (∀ l, angleAt C.model l = Real.pi * A l / n) ∧
      ∀ m : ℕ, m.Coprime (4 * n) → m % 4 = 1 →
        ∃ t : Fin 3 → ℕ, ((∀ l, t l = (A l * m) % n) ∨ (∀ l, t l = n - (A l * m) % n)) ∧
          ∑ l, t l = n ∧
          (∀ V ∈ vtx C.toRegionDissection,
            2 * ∑ l, cnt C.toRegionDissection (labOf C) V l * t l = n ∨
            2 * ∑ l, cnt C.toRegionDissection (labOf C) V l * t l = 2 * n ∨
            2 * ∑ l, cnt C.toRegionDissection (labOf C) V l * t l = 4 * n) ∧
          2 * ∑ l, cnt C.toRegionDissection (labOf C) 0 l * t l = n := by
  classical
  obtain ⟨n, A, hn, hA, haA⟩ := rat_angles_S C hH hreg hnr
  refine ⟨n, A, hn, hA, haA, ?_⟩
  intro m hm hm4
  have hpi := Real.pi_pos
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hN := exists_tile C.toRegionDissection one_pos hH hreg
  -- the field and the coordinates
  have hWF : (1 : ℝ) ∈ cotFieldS (modelAngles C.model) := one_mem _
  have hcoord : ∀ i k v, (C.tile i).pts k v ∈ cotFieldS (modelAngles C.model) :=
    coords_S C.toRegionDissection (modelAngles C.model) (hS_similar C) one_pos hH hreg hWF
  have hHF : H ∈ cotFieldS (modelAngles C.model) := H_mem_S C.toRegionDissection (modelAngles C.model) (hS_similar C) one_pos hH hreg hWF
  -- cotFieldOf ≤ cotQ n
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
  let Hf : cotFieldS (modelAngles C.model) := ⟨H, hHF⟩
  have hιH : ι Hf = H := rfl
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
  obtain ⟨s, R', hs, hpts, hreg', hpos'⟩ := conj_signed_S hN C.toRegionDissection ι ψ c hc Hf
    (by rw [hιH]; exact hH) (by rw [hιH]; exact hreg) p hpι hψ
  obtain ⟨ε, hε, hεi⟩ : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∀ i, ψ (p i) / |ψ (p i)| = ε := by
    rcases hψ with h | h
    · exact ⟨1, Or.inl rfl, fun i => by rw [abs_of_pos (h i)]; exact div_self (h i).ne'⟩
    · exact ⟨-1, Or.inr rfl, fun i => by rw [abs_of_neg (h i), div_neg, div_self (h i).ne]⟩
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
  have hang : ∀ i k, angleAt (R'.tile i) k = Real.pi * t (labOf C i k) / n := by
    intro i k
    set l := labOf C i k with hl
    have he : (ι ⟨lcot (angleAt C.model l), hmemF l⟩) = lcot (angleAt (C.tile i) k) := by
      show lcot (angleAt C.model l) = _
      rw [labOf_spec C i k]
    have h1 := lcot_conj_s ι ψ (C.tile i) (R'.tile i) (c i) (fun k v => hc i k v) s hs (hpts i) (p i) (hp_pos i)
      (hrel i) k _ he
    rw [hψe, hεi i] at h1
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
    have h2 : ∑ k, Real.pi * (t (labOf C hi0 k) : ℝ) / n = ∑ l, Real.pi * (t l : ℝ) / n :=
      Equiv.sum_comp (labOf C hi0) (fun l => Real.pi * (t l : ℝ) / n)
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
    have hlab' : ∀ i k, angleAt (R'.tile i) k = (fun l => Real.pi * t l / n) (labOf C i k) := hang
    have hinj : ∀ i k i' k', (R'.tile i).pts k = (R'.tile i').pts k' ↔
        (C.tile i).pts k = (C.tile i').pts k' := by
      intro i k i' k'
      exact eq_iff_coords ι ψ s hs _ _ _ _ (c i k) (c i' k') (fun v => hc i k v) (fun v => hc i' k' v)
        (hpts i k).1 (hpts i k).2 (hpts i' k').1 (hpts i' k').2
    intro V hV
    obtain ⟨⟨i0, k0⟩, _, rfl⟩ := Finset.mem_image.mp hV
    have hV' : (R'.tile i0).pts k0 ∈ vtx R' :=
      Finset.mem_image.mpr ⟨(i0, k0), Finset.mem_univ _, rfl⟩
    have h := vertex_sum_mem (R := R') (lab := labOf C) (a := fun l => Real.pi * t l / n)
      one_pos hpos' hreg' hlab' hV'
    have hcn : ∀ l, cnt R' (labOf C) ((R'.tile i0).pts k0) l =
        cnt C.toRegionDissection (labOf C) ((C.tile i0).pts k0) l :=
      fun l => cnt_transport C.toRegionDissection R' (labOf C) hinj i0 k0 l
    simp only [hcn] at h
    have hsumR : ∑ l, (cnt C.toRegionDissection (labOf C) ((C.tile i0).pts k0) l : ℝ) * (Real.pi * t l / n)
        = Real.pi / n * ((∑ l, cnt C.toRegionDissection (labOf C) ((C.tile i0).pts k0) l * t l : ℕ) : ℝ) := by
      push_cast
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun l _ => by ring)
    rw [hsumR] at h
    set S : ℕ := ∑ l, cnt C.toRegionDissection (labOf C) ((C.tile i0).pts k0) l * t l with hS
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
    have hlab' : ∀ i k, angleAt (R'.tile i) k = (fun l => Real.pi * t l / n) (labOf C i k) := hang
    have hinj : ∀ i k i' k', (R'.tile i).pts k = (R'.tile i').pts k' ↔
        (C.tile i).pts k = (C.tile i').pts k' := by
      intro i k i' k'
      exact eq_iff_coords ι ψ s hs _ _ _ _ (c i k) (c i' k') (fun v => hc i k v) (fun v => hc i' k' v)
        (hpts i k).1 (hpts i k).2 (hpts i' k').1 (hpts i' k').2
    obtain ⟨h0, _⟩ := origin_vertex (R := C.toRegionDissection) (lab := labOf C)
      (a := fun l => angleAt C.model l) one_pos hH hreg (fun i k => labOf_spec C i k)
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
    obtain ⟨_, h⟩ := origin_vertex (R := R') (lab := labOf C) (a := fun l => Real.pi * t l / n)
      one_pos hpos' hreg' hlab'
    have hcn : ∀ l, cnt R' (labOf C) 0 l = cnt C.toRegionDissection (labOf C) 0 l := by
      intro l
      have := cnt_transport C.toRegionDissection R' (labOf C) hinj i0 k0 l
      rwa [hz, hz'] at this
    simp only [hcn] at h
    have hsumR : ∑ l, (cnt C.toRegionDissection (labOf C) 0 l : ℝ) * (Real.pi * t l / n)
        = Real.pi / n * ((∑ l, cnt C.toRegionDissection (labOf C) 0 l * t l : ℕ) : ℝ) := by
      push_cast
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun l _ => by ring)
    rw [hsumR] at h
    have : (2 * (∑ l, cnt C.toRegionDissection (labOf C) 0 l * t l : ℕ) : ℝ) = n := by
      field_simp at h; nlinarith
    exact_mod_cast this


end Erdos634.Laczkovich.L23Z
