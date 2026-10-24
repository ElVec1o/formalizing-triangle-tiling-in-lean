import Mathlib
import Erdos634.Draft.LaczFormalDM140T51f7
import Erdos634.Draft.LaczFormalDM140T51e

/-!
# Laczkovich, Discrete Math. 140 (1995) Thm 5.1, ingredient C4/C5: `TriConjData` from the conjugate dissection

NOTE, UNAUDITED.  Credit: Miklos Laczkovich (Combinatorica 10 (1990) pp.289-300; DM 140 (1995) Thm 5.1), Beeson-Zhang.

`triConjData_of_geometry`: the hypothesis `T51e.TriConjData` (conjugate vertex data of a similar dissection of a triangle) is DERIVED, under the
geometric normalisation (target on the x-axis, vertex coordinates in the model's cotangent field) and `m` prime to `4n`, `m = 1 (mod 4)`.
Route: `T51f7.conj_angles_tri` gives the conjugate dissection `R'` of `T'` with tile angles `pi t_l/n`; `R'` is made a `SimRD` (model = one conjugate
tile) and `svertex_A`/`scorner_A` (part `LaczFormal4a`) give: every non-corner vertex of `R'` has angle sum `pi` or `2 pi`, and the corners of `T'` sum to `pi`;
`hinj` (same combinatorics) and the corner correspondence transfer this to the vertices of `D`.  The conjugate numerators are `a' i = t (sigma i)`.
-/

open Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal.RG Erdos634.TilePlacement Erdos634.KMoment
open Erdos634.Laczkovich.L23Y (SimilarRegionDissection labOf labOf_spec)
open Erdos634.Laczkovich.L1990H (modelAngles)
open Erdos634.Laczkovich.L23W (cotFieldS)
open Erdos634.Draft.LaczFormal.T51e (TriConjData)

namespace Erdos634.Draft.LaczFormal.T51f8

variable {N : ℕ}

theorem triConjData_of_geometry (D : SimRD N) (hN : 0 < N) (T : Tri) (hreg : D.region = T.carrier)
    (hbase : (T.pts 1 - T.pts 0) 1 = 0) (hup : T.pts 0 1 ≤ T.pts 2 1)
    (hTF : ∀ k v, T.pts k v ∈ cotFieldS (modelAngles D.model))
    {n : ℕ} {A : Fin 3 → ℕ} (hn : 0 < n) (hA : ∀ l, 0 < A l ∧ A l < n)
    (haA : ∀ l, D.model.angleAt l = Real.pi * A l / n) (m : ℕ) (hm : m.Coprime (4 * n)) (hm4 : m % 4 = 1)
    (σ : Equiv.Perm (Fin 3)) :
    ∃ t : Fin 3 → ℕ, ((∀ l, t l = (A l * m) % n) ∨ (∀ l, t l = n - (A l * m) % n)) ∧ ∑ l, t l = n ∧
      TriConjData D T σ n (fun i => t (σ i)) := by
  classical
  have hpi := Real.pi_pos
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  let C : SimilarRegionDissection N :=
    { toRegionDissection := D.toRegionDissection, model := D.model,
      tiles_similar := fun i => by
        obtain ⟨τ, hτ⟩ := D.angles_match i
        exact ⟨τ, fun k => (hτ k).symm⟩ }
  have hCreg : C.region = T.carrier := hreg
  obtain ⟨R', t, T', hts, htsum, hang, hreg', hinj, hcorner⟩ :=
    Erdos634.Draft.LaczFormal.T51f7.conj_angles_tri C hN T hCreg hbase hup hTF hn hA haA m hm hm4
  refine ⟨t, hts, htsum, ?_⟩
  intro idx hidx
  -- t depends only on the model angle
  have htA : ∀ l l', D.model.angleAt l = D.model.angleAt l' → t l = t l' := by
    intro l l' h
    rw [haA l, haA l'] at h
    have h1 : (A l : ℝ) = A l' := by
      field_simp at h
      nlinarith
    have : A l = A l' := by exact_mod_cast h1
    rcases hts with h | h <;> simp [h, this]
  have htidx : ∀ i v, t (idx i v) = t (labOf C i v) := fun i v => htA _ _ (by
    rw [hidx i v]; exact labOf_spec C i v)
  -- the conjugate polygon and the conjugate SimRD
  obtain ⟨P', hP'c, τ', hτ'A, hτ'v⟩ := exists_convpoly_of_tri' T'
  have hreg'' : R'.region = P'.carrier := hreg'.trans hP'c.symm
  haveI : HasFansC R' := hasFansC_poly _ P' hreg''
  let i0 : Fin N := ⟨0, hN⟩
  let idx' : Fin N → Equiv.Perm (Fin 3) := fun i => (labOf C i).trans (labOf C i0).symm
  let D' : SimRD N :=
    { toRegionDissection := R', model := R'.tile i0,
      angles_match := fun i => ⟨idx' i, fun v => by
        have h1 := hang i0 ((labOf C i0).symm (labOf C i v))
        rw [Equiv.apply_symm_apply] at h1
        show angleAt (R'.tile i0) ((labOf C i0).symm (labOf C i v)) = angleAt (R'.tile i) v
        rw [h1, hang i v]⟩ }
  have hidx' : ∀ i v, D'.model.angleAt (idx' i v) = (D'.tile i).angleAt v := fun i v => by
    show angleAt (R'.tile i0) ((labOf C i0).symm (labOf C i v)) = angleAt (R'.tile i) v
    rw [hang i0 _, Equiv.apply_symm_apply, hang i v]
  -- key formula: conjugate angle sum at the image of a tile vertex
  have key : ∀ i1 k1, sAsum D' idx' ((R'.tile i1).pts k1) =
      Real.pi / n * ((∑ l, t l * scnt D idx ((C.tile i1).pts k1) l : ℕ) : ℝ) := by
    intro i1 k1
    unfold sAsum
    rw [← sfiber_sum_P D' idx' ((R'.tile i1).pts k1) (fun l => D'.model.angleAt l)]
    have h2 := sfiber_sum_P D idx ((C.tile i1).pts k1) (fun l => (t l : ℝ))
    have h3 : ∀ i v, ((D'.tile i).pts v = (R'.tile i1).pts k1) ↔ ((C.tile i).pts v = (C.tile i1).pts k1) :=
      fun i v => hinj i v i1 k1
    have h4 : (((∑ l, t l * scnt D idx ((C.tile i1).pts k1) l : ℕ)) : ℝ) =
        ∑ i, ∑ v, (if (D.tile i).pts v = (C.tile i1).pts k1 then (t (idx i v) : ℝ) else 0) := by
      rw [h2]; push_cast; exact Finset.sum_congr rfl (fun l _ => mul_comm _ _)
    rw [h4, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    by_cases h : (C.tile i).pts v = (C.tile i1).pts k1
    · rw [if_pos ((h3 i v).2 h), if_pos h, hidx' i v]
      show angleAt (R'.tile i) v = _
      rw [hang i v, htidx i v]; ring
    · rw [if_neg (fun h' => h ((h3 i v).1 h')), if_neg h]; simp
  have hconvS : ∀ X : Plane, (∑ i, t (σ i) * scnt D idx X (σ i)) = ∑ l, t l * scnt D idx X l :=
    fun X => Equiv.sum_comp σ (fun l => t l * scnt D idx X l)
  refine ⟨?_, ?_⟩
  · intro X hX hXnc
    obtain ⟨j, k, hXjk⟩ := hX
    have hk := key j k
    have hXC : (C.tile j).pts k = X := hXjk
    rw [hXC] at hk
    show (∑ i, t (σ i) * scnt D idx X (σ i)) = n ∨ (∑ i, t (σ i) * scnt D idx X (σ i)) = 2 * n
    rw [hconvS]
    have hnc : sAsum D' idx' ((R'.tile j).pts k) = Real.pi ∨ sAsum D' idx' ((R'.tile j).pts k) = 2 * Real.pi := by
      rcases svertex_A D' P' hreg'' idx' hidx' (X := (R'.tile j).pts k) ⟨j, k, rfl⟩ with ⟨_, h | h⟩ | ⟨_, h | ⟨kk, hX, _⟩⟩
      · exact Or.inr h
      · exact Or.inl h
      · exact Or.inl h
      · exfalso
        obtain ⟨i, k_, h1, h2⟩ := hcorner (τ' (kk + 1))
        have h3 : (R'.tile i).pts k_ = (R'.tile j).pts k := by rw [h2, hX, hτ'v]
        have h4 := (hinj i k_ j k).1 h3
        exact hXnc (τ' (kk + 1)) (by rw [← hXC, ← h4, h1])
    rw [hk] at hnc
    have hpn : Real.pi / n ≠ 0 := by positivity
    rcases hnc with h | h
    · left
      have : ((∑ l, t l * scnt D idx X l : ℕ) : ℝ) = n := by
        field_simp at h; nlinarith
      exact_mod_cast this
    · right
      have : ((∑ l, t l * scnt D idx X l : ℕ) : ℝ) = 2 * n := by
        field_simp at h; nlinarith
      exact_mod_cast this
  · refine ⟨fun j => ∑ i, t (σ i) * scnt D idx (T.pts j) (σ i), ?_, fun j => rfl⟩
    have hcj : ∀ j, sAsum D' idx' (T'.pts j) = Real.pi / n * ((∑ l, t l * scnt D idx (T.pts j) l : ℕ) : ℝ) := by
      intro j
      obtain ⟨i, k, h1, h2⟩ := hcorner j
      have := key i k
      rw [h2, h1] at this
      exact this
    have hcA : ∀ j, sAsum D' idx' (T'.pts j) = T'.angleAt j := by
      intro j
      set k : Fin 3 := τ'.symm j - 1 with hk
      have hk1 : k + 1 = τ'.symm j := by rw [hk]; exact sub_add_cancel _ _
      have hv := poly_vertex_is_tile_vertex R' P' hreg'' (k + 1)
      have := scorner_A D' P' hreg'' idx' hidx' k hv
      rw [hk1, hτ'v, Equiv.apply_symm_apply, hτ'A, Equiv.apply_symm_apply] at this
      exact this
    have hsum : ∑ j, Real.pi / n * ((∑ l, t l * scnt D idx (T.pts j) l : ℕ) : ℝ) = Real.pi := by
      rw [← Finset.sum_congr rfl (fun j _ => hcj j)]
      rw [Finset.sum_congr rfl (fun j _ => hcA j)]
      rw [Fin.sum_univ_three]
      exact Erdos634.Draft.LaczFormal.angleAt_sum T'
    rw [← Finset.mul_sum] at hsum
    have : ((∑ j, ∑ l, t l * scnt D idx (T.pts j) l : ℕ) : ℝ) = n := by
      push_cast
      have hpn : Real.pi / n ≠ 0 := by positivity
      push_cast at hsum
      field_simp at hsum; linarith
    have h' : ∑ j, ∑ l, t l * scnt D idx (T.pts j) l = n := by exact_mod_cast this
    rw [← h']
    exact Finset.sum_congr rfl (fun j _ => hconvS (T.pts j))

end Erdos634.Draft.LaczFormal.T51f8
