import Mathlib
import Erdos634.Draft.Wk65E

/-!
# Wk65F: T3-0, the tiling-data bridge: the labelled data `(p_j, r_j)`, `(pp_i, rr_i, vv_i)` of a regular tiling of a counterclockwise simple polygon

NOTE / UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  Credit: M. Laczkovich (DCG 19 (1998), p. 414-417, equations (1)-(4) and the first paragraph of the proof of Theorem 3).
`t30_data`: for a counterclockwise `SimpleLoop (m + 3)` with proper corners and a similar-triangle dissection `D` of `loopRegion P` with `not Irregular D idx` there are `gamma in (0, pi)`
(an angle of the model triangle) and labels such that
* `intAngle P.v j = pA j (pi - gamma) + rA j gamma`, `pA j != rA j`, `1 <= pA j + rA j`
  (at a corner with a tile side through it, `pA = p + 1`, `rA = r + 1`: `delta_i = (p alpha + q beta + r gamma) + pi` and `pi = (pi - gamma) + gamma`: the print's equation (1) read for such a corner);
* the other tile vertices `i : Fin m'` satisfy `pp i (pi - gamma) + rr i gamma = vv i * pi` with `vv i in {1, 2}` (equations (2), (3));
* equation (4) (both sides): `sum pA + sum pp = sum rA + sum rr`.
-/

namespace Erdos634.Draft.Wk65

open scoped Classical Fin.NatCast
open MeasureTheory
open Erdos634.Geometry Erdos634.RegionDissection Erdos634.TilePlacement
open Erdos634.Draft.LaczFormal4 Erdos634.Draft.LaczFormal4E Erdos634.Draft.Wk48
open Erdos634.Draft.LaczFormal.RG
open Erdos634.Draft.Wk25Shoe (shoe)

theorem label_ne_of_bounds {θ γ : ℝ} {p r : ℕ} (hγ : γ ∈ Set.univ)
    (hθ : θ = (p : ℝ) * (Real.pi - γ) + (r : ℝ) * γ) (h0 : 0 < θ) (h1 : θ < 2 * Real.pi) (h2 : θ ≠ Real.pi) :
    p ≠ r ∧ 1 ≤ p + r := by
  have hpi := Real.pi_pos
  constructor
  · intro hpr
    subst hpr
    have : θ = (p : ℝ) * Real.pi := by rw [hθ]; ring
    rw [this] at h0 h1 h2
    have a : (0 : ℝ) < p := by by_contra h; push Not at h; nlinarith
    have b : (p : ℝ) < 2 := by by_contra h; push Not at h; nlinarith
    have a' : 0 < p := by exact_mod_cast a
    have b' : p < 2 := by exact_mod_cast b
    have : p = 1 := by omega
    subst this
    simp at h2
  · by_contra h
    have hp : p = 0 := by omega
    have hr : r = 0 := by omega
    subst hp; subst hr
    simp at hθ
    linarith

theorem t30_data {m N : ℕ} (P : SimpleLoop (m + 3)) (hs : 0 < shoe P.v)
    (hcorner : ∀ i : Fin (m + 3), oriP (P.v (i - 1)) (P.v i) (P.v (i + 1)) ≠ 0)
    (D : SimRD N) (hreg : D.region = loopRegion P)
    (idx : Fin N → Equiv.Perm (Fin 3)) (hidxA : ∀ i v, D.model.angleAt (idx i v) = (D.tile i).angleAt v)
    (hirr : ¬ Irregular D idx) :
    ∃ (γ : ℝ) (pA rA : Fin (m + 3) → ℕ) (m' : ℕ) (pp rr vv : Fin m' → ℕ),
      0 < γ ∧ γ < Real.pi ∧
      (∀ j, intAngle P.v j = (pA j : ℝ) * (Real.pi - γ) + (rA j : ℝ) * γ) ∧
      (∀ j, pA j ≠ rA j) ∧ (∀ j, 1 ≤ pA j + rA j) ∧
      (∀ i, vv i = 1 ∨ vv i = 2) ∧
      (∀ i, (pp i : ℝ) * (Real.pi - γ) + (rr i : ℝ) * γ = (vv i : ℝ) * Real.pi) ∧
      ∑ j, pA j + ∑ i, pp i = ∑ j, rA j + ∑ i, rr i := by
  have hpi := Real.pi_pos
  have hinj : Function.Injective P.v := Erdos634.Draft.Wk47I.inj_of_corner P hcorner
  obtain ⟨hN0, hvtx, hcor, hoth⟩ := tile_vertex_data P hs hcorner D hreg idx hidxA
  obtain ⟨l, l', l'', h1, h2, h3, hX⟩ := regular_pair D idx hirr
  obtain ⟨hγ0, hγ1⟩ := gamma_bounds D l l' l'' h1 h2 h3
  choose nj hnj using hcor
  have hang : ∀ j, intAngle P.v j =
      ((scnt D idx (P.v j) l + nj j : ℕ) : ℝ) * (Real.pi - D.model.angleAt l'') +
      ((scnt D idx (P.v j) l'' + nj j : ℕ) : ℝ) * D.model.angleAt l'' := by
    intro j
    rw [← hnj j, sAsum_reg D idx l l' l'' h1 h2 h3 _ (hX _ (hvtx j))]
    push_cast
    ring
  set O : Finset Plane := vtxSet D.toRegionDissection \ Finset.univ.image P.v with hO
  have hOmem : ∀ i : Fin O.card, (O.equivFin.symm i).1 ∈ vtxSet D.toRegionDissection ∧
      (O.equivFin.symm i).1 ∉ Set.range P.v := by
    intro i
    have h : (O.equivFin.symm i).1 ∈ vtxSet D.toRegionDissection \ Finset.univ.image P.v := (O.equivFin.symm i).2
    rw [Finset.mem_sdiff] at h
    refine ⟨h.1, fun hr => h.2 ?_⟩
    obtain ⟨j, hj⟩ := hr
    exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hj⟩
  refine ⟨D.model.angleAt l'', fun j => scnt D idx (P.v j) l + nj j, fun j => scnt D idx (P.v j) l'' + nj j,
    O.card, fun i => scnt D idx (O.equivFin.symm i).1 l, fun i => scnt D idx (O.equivFin.symm i).1 l'',
    fun i => if sAsum D idx (O.equivFin.symm i).1 = Real.pi then 1 else 2, hγ0, hγ1, hang, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    obtain ⟨b0, b1, b2⟩ := intAngle_bounds P.v j (hcorner j)
    exact (label_ne_of_bounds (Set.mem_univ _) (hang j) b0 b1 b2).1
  · intro j
    obtain ⟨b0, b1, b2⟩ := intAngle_bounds P.v j (hcorner j)
    exact (label_ne_of_bounds (Set.mem_univ _) (hang j) b0 b1 b2).2
  · intro i
    by_cases h : sAsum D idx (O.equivFin.symm i).1 = Real.pi <;> simp [h]
  · intro i
    obtain ⟨hv, hn⟩ := hOmem i
    have hsr := sAsum_reg D idx l l' l'' h1 h2 h3 _ (hX _ hv)
    rcases hoth _ hv hn with h | h
    · simp only [h, if_true]; push_cast; rw [← hsr, h]; try ring
    · have hne : sAsum D idx (O.equivFin.symm i).1 ≠ Real.pi := by rw [h]; intro h2; linarith
      simp only [hne, if_false]; push_cast
      rw [← hsr, h]; try ring
  · -- equation (4)
    have e1 := ssum_cnt_vtx D idx l
    have e2 := ssum_cnt_vtx D idx l''
    rw [sum_split P hinj _ hvtx (fun X => scnt D idx X l), sum_enum O (fun X => scnt D idx X l)] at e1
    rw [sum_split P hinj _ hvtx (fun X => scnt D idx X l''), sum_enum O (fun X => scnt D idx X l'')] at e2
    simp only [Finset.sum_add_distrib]
    omega

end Erdos634.Draft.Wk65

#print axioms Erdos634.Draft.Wk65.t30_data
