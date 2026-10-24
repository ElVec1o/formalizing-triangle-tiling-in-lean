import Erdos634.Draft.BeesonMap21b
import Erdos634.Draft.BeesonFan2Corner

/-!
# VertexFan 2, part 2: Beeson Lemma 10.5 on a REAL boundary vertex (bridge to `l10_5_local`)

NOTE, UNAUDITED.  Credit: Michael Beeson (arXiv 1206.1974 v7, Lemma 10.5), Roșu, Beeson-Zhang, Laczkovich (DCG 48 (2012), Sect. 4),
Herdt, Paliy.  Formalization debt, not progress on the /goal outcomes.

`l10_5_real`: let `Q` be a tiling vertex of a congruent region dissection lying on a straight side (`F : ExtFan D Q Unit` with the one
exterior straight sector `(-pT, pT)`).  The tiles at `Q` are linearly ordered from the ray `pT` to the ray `-pT`
(`fan_linear`); each carries an angle type (`idx` of its corner at `Q`) and the side types of its two edges at `Q`.  If `beta = pi - 3 alpha`,
`gamma = 2 alpha`, `alpha` is not a rational multiple of `pi`, the sides `a`, `b` differ from `c`, the tile adjacent to the ray `pT` has its
`c` edge on that ray and the tile adjacent to `-pT` has an `a` or `b` edge on it, then an interior ray at `Q` carries a `c` edge on one
side and an `a` or `b` edge on the other (`BFanEdge`).
-/

open scoped Classical
open Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal.Graph Erdos634.Draft.LaczFormal.Thm21 Erdos634.TilePlacement
  Erdos634.KConj

namespace Erdos634.Draft.LaczFormal.RG

variable {N : ℕ}

/-- A "`u/v` edge" at `X` in a fan `F` of any shape (generalizing `FanEdge`, which is for centre fans). -/
def BFanEdge {κ : Type} [Fintype κ] (D : CongruentRegionDissection N) (X : Plane) (F : ExtFan D.toRegionDissection X κ) (u v : Fin 3) : Prop :=
  ∃ x y : AtV D.toRegionDissection X, Par (F.p y) (F.q x) ∧
    nsq (F.q x) = slen D u ^ 2 ∧ nsq (F.p y) = slen D v ^ 2

theorem vc_pts (T : Tri) (k : Fin 3) : vc T (T.pts k) = T.angleAt k := by
  unfold vc
  rw [Finset.sum_eq_single k]
  · simp
  · intro v _ hv
    have : T.pts v ≠ T.pts k := fun h => hv (T.indep.injective h)
    simp [this]
  · intro h; exact absurd (Finset.mem_univ k) h

/-- **Linear order of the tiles of a boundary fan.**  If `F` has one virtual sector, the `m` tiles at `Q` are `t 0, ..., t (m-1)`:
`t 0` starts on the ray `qe ()`, consecutive tiles share a ray, `t (m-1)` ends on the ray `pe ()`, and `t` is a bijection from `Fin m`. -/
theorem fan_linear {Q : Plane} (D : RegionDissection N) (F : ExtFan D Q Unit) [Nonempty (AtV D Q)] :
    ∃ t : ℕ → AtV D Q, Par (F.p (t 0)) (F.qe ()) ∧
      (∀ k, k + 1 < Fintype.card (AtV D Q) → Par (F.p (t (k + 1))) (F.q (t k))) ∧
      Par (F.pe ()) (F.q (t (Fintype.card (AtV D Q) - 1))) ∧
      (∀ x : AtV D Q, ∃ k < Fintype.card (AtV D Q), t k = x) := by
  classical
  obtain ⟨j0, hj0, hej0⟩ := F.hsurj (Sum.inr ())
  set m := Fintype.card (AtV D Q) with hm
  set L := Fintype.card (AtV D Q ⊕ Unit) with hLdef
  have hLcard : L = m + 1 := by rw [hLdef, Fintype.card_sum, Fintype.card_unit]
  have hmpos : 0 < m := Fintype.card_pos
  obtain ⟨x0⟩ := ‹Nonempty (AtV D Q)›
  obtain ⟨t, ht⟩ : ∃ t : ℕ → AtV D Q, ∀ k, k < m → F.e (j0 + 1 + k) = Sum.inl (t k) := by
    refine ⟨fun k => Sum.elim id (fun _ => x0) (F.e (j0 + 1 + k)), fun k hk => ?_⟩
    rcases h : F.e (j0 + 1 + k) with x | u
    · simp [h]
    · exfalso
      have h' : F.e (j0 + (1 + k)) = F.e (j0 + 0) := by
        rw [← add_assoc, h, add_zero, hej0]
      have := e_inj_shift F j0 (by omega : 1 + k < L) (by omega : 0 < L) h'
      omega
  have hP := F.hP
  refine ⟨t, ?_, ?_, ?_, ?_⟩
  · have h1 := hP j0
    rw [hej0, show j0 + 1 = j0 + 1 + 0 by rfl, ht 0 hmpos] at h1
    simpa using h1
  · intro k hk
    have h1 := hP (j0 + 1 + k)
    rw [ht k (by omega), show j0 + 1 + k + 1 = j0 + 1 + (k + 1) by ring, ht (k + 1) hk] at h1
    simpa using h1
  · have h1 := hP (j0 + 1 + (m - 1))
    have hE : F.e (j0 + 1 + (m - 1) + 1) = Sum.inr () := by
      rw [show j0 + 1 + (m - 1) + 1 = j0 + L by omega]
      exact (F.hper j0).trans hej0
    rw [hE, ht (m - 1) (by omega)] at h1
    simpa using h1
  · intro x
    have hinj : Function.Injective (fun k : Fin m => t k) := by
      intro a b hab
      have h1 : F.e (j0 + (1 + a)) = F.e (j0 + (1 + b)) := by
        rw [← add_assoc, ← add_assoc, ht a a.2, ht b b.2]
        exact congrArg _ hab
      have := e_inj_shift F j0 (by omega : 1 + (a : ℕ) < L) (by omega : 1 + (b : ℕ) < L) h1
      exact Fin.ext (by omega)
    have hbij : Function.Bijective (fun k : Fin m => t k) :=
      (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, by simp [hm]⟩
    obtain ⟨k, hk⟩ := hbij.2 x
    exact ⟨k, k.2, hk⟩


set_option maxHeartbeats 1600000 in
/-- **Lemma 10.5 (Beeson) on a real boundary vertex.**  See the module header. -/
theorem l10_5_real (D : CongruentRegionDissection N) (idx : Fin N → Equiv.Perm (Fin 3))
    (hidx : ∀ i k k', dist ((D.tile i).pts k) ((D.tile i).pts k') = dist (D.model.pts (idx i k)) (D.model.pts (idx i k')))
    (hidxA : ∀ i v, D.model.angleAt (idx i v) = (D.tile i).angleAt v)
    (hβ : D.model.angleAt 1 = Real.pi - 3 * D.model.angleAt 0) (hγ : D.model.angleAt 2 = 2 * D.model.angleAt 0)
    (hα : ¬ ∃ q : ℚ, D.model.angleAt 0 = (q : ℝ) * Real.pi)
    (hac : slen D 0 ≠ slen D 2) (hbc : slen D 1 ≠ slen D 2)
    {Q : Plane} (hvert : ∃ j k, (D.tile j).pts k = Q) (pT : V2) (hpT : pT ≠ 0)
    (F : ExtFan D.toRegionDissection Q Unit) (hpe : F.pe () = (-pT.1, -pT.2)) (hqe : F.qe () = pT)
    (hfirst : ∀ x, Par (F.p x) pT → nsq (F.p x) = slen D 2 ^ 2)
    (hlast : ∀ x, Par (F.q x) (-pT.1, -pT.2) → nsq (F.q x) = slen D 0 ^ 2 ∨ nsq (F.q x) = slen D 1 ^ 2) :
    BFanEdge D Q F 2 0 ∨ BFanEdge D Q F 2 1 ∨ BFanEdge D Q F 0 2 ∨ BFanEdge D Q F 1 2 := by
  classical
  obtain ⟨jv, kv, hkv⟩ := hvert
  have hvmem : Q ∈ (D.tile jv).carrier := vertex_mem hkv
  set y0 : AtV D.toRegionDissection Q := ⟨jv, hvmem⟩ with hy0
  haveI : Nonempty (AtV D.toRegionDissection Q) := ⟨y0⟩
  have hvirt : ∑ j : Unit, wd (F.pe j) (F.qe j) = Real.pi := by
    rw [Fintype.sum_unique]
    show wd (F.pe ()) (F.qe ()) = Real.pi
    rw [hpe, hqe, wd_ext hpT]
  have hreal : ∑ s : AtV D.toRegionDissection Q, wd (F.p s) (F.q s) = Real.pi := by
    have := F.hsum
    linarith
  have hcrs : ∀ x : AtV D.toRegionDissection Q, 0 < crs (F.p x) (F.q x) := by
    intro x
    rcases F.hspec x with ⟨k, hk, -⟩ | ⟨hnv, m', -, -, hq, -⟩
    · exact crs_pos_of_corner (F.hok x) (F.hspec x) ⟨k, hk⟩
    · exfalso
      have hxw : wd (F.p x) (F.q x) = Real.pi := by rw [hq]; exact wd_straight (F.hok x).ne_p
      have hx_ne : x ≠ y0 := by
        intro h
        apply hnv kv
        have : x.1 = jv := congrArg Subtype.val h
        rw [this]; exact hkv
      have hpair : ∑ s ∈ ({x, y0} : Finset (AtV D.toRegionDissection Q)), wd (F.p s) (F.q s) ≤ ∑ s : AtV D.toRegionDissection Q, wd (F.p s) (F.q s) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun s _ _ => (wd_pos (F.hok s)).le)
      rw [Finset.sum_pair hx_ne, hxw, hreal] at hpair
      have := wd_pos (F.hok y0)
      linarith
  -- types and arms
  let ty0 : AtV D.toRegionDissection Q → Fin 3 := fun x => idx x.1 (cd D F hcrs x).1
  have hwdty : ∀ x, wd (F.p x) (F.q x) = D.model.angleAt (ty0 x) := by
    intro x
    obtain ⟨hk, -, -⟩ := cd_spec D F hcrs x
    have e1 := vc_of_vertex (D.tile x.1) (cd D F hcrs x).1
    rw [hk] at e1
    rw [F.hwd x, ← e1]
    have e2 := vc_pts (D.tile x.1) (cd D F hcrs x).1
    rw [hk] at e2
    rw [e2]
    exact (hidxA _ _).symm
  obtain ⟨t, h0, hadj, hlastp, hsurj⟩ := fan_linear D.toRegionDissection F
  set m := Fintype.card (AtV D.toRegionDissection Q) with hm
  have hmpos : 0 < m := Fintype.card_pos
  obtain ⟨m', hm'⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  -- arm labels
  let ty : ℕ → Fin 3 := fun i => ty0 (t i)
  let l : ℕ → Fin 3 := fun i => idx (t i).1 (armQ (cd D F hcrs (t i)).1 (cd D F hcrs (t i)).2)
  let r : ℕ → Fin 3 := fun i => idx (t i).1 (armP (cd D F hcrs (t i)).1 (cd D F hcrs (t i)).2)
  have hl : ∀ i, l i ≠ ty i := fun i h => armQ_ne _ _ ((idx _).injective h)
  have hr : ∀ i, r i ≠ ty i := fun i h => armP_ne _ _ ((idx _).injective h)
  have hlr : ∀ i, l i ≠ r i := fun i h => armPQ_ne _ _ ((idx _).injective h).symm
  have hlen_p : ∀ x : AtV D.toRegionDissection Q,
      nsq (F.p x) = slen D (idx x.1 (armQ (cd D F hcrs x).1 (cd D F hcrs x).2)) ^ 2 := by
    intro x
    obtain ⟨hk, hp, -⟩ := cd_spec D F hcrs x
    have := (arm_lens D idx hidx x.1 (cd D F hcrs x).1 (cd D F hcrs x).2).1
    rw [hk] at this
    rw [hp]; exact this
  have hlen_q : ∀ x : AtV D.toRegionDissection Q,
      nsq (F.q x) = slen D (idx x.1 (armP (cd D F hcrs x).1 (cd D F hcrs x).2)) ^ 2 := by
    intro x
    obtain ⟨hk, -, hq⟩ := cd_spec D F hcrs x
    have := (arm_lens D idx hidx x.1 (cd D F hcrs x).1 (cd D F hcrs x).2).2
    rw [hk] at this
    rw [hq]; exact this
  have hsq : ∀ (u v : Fin 3), slen D u ^ 2 = slen D v ^ 2 → slen D u = slen D v := by
    intro u v h
    have h1 := slen_pos D u
    have h2 := slen_pos D v
    nlinarith [sq_nonneg (slen D u - slen D v), sq_nonneg (slen D u + slen D v)]
  have hlab_c : ∀ u : Fin 3, slen D u ^ 2 = slen D 2 ^ 2 → u = 2 := by
    intro u h
    have := hsq _ _ h
    fin_cases u
    · exact absurd this hac
    · exact absurd this hbc
    · rfl
  have hlab_ab : ∀ u : Fin 3, (slen D u ^ 2 = slen D 0 ^ 2 ∨ slen D u ^ 2 = slen D 1 ^ 2) → u ≠ 2 := by
    intro u h hu
    subst hu
    rcases h with h | h
    · exact hac (hsq _ _ h).symm
    · exact hbc (hsq _ _ h).symm
  have hf : ∀ j : Fin 3, (if j = 0 then D.model.angleAt 0 else if j = 1 then Real.pi - 3 * D.model.angleAt 0
      else 2 * D.model.angleAt 0) = D.model.angleAt j := by
    intro j
    fin_cases j <;> simp [hβ, hγ]
  have hsum : ∑ i ∈ Finset.range (m' + 1), (if ty i = 0 then D.model.angleAt 0 else if ty i = 1 then Real.pi - 3 * D.model.angleAt 0
      else 2 * D.model.angleAt 0) = Real.pi := by
    simp_rw [hf]
    rw [← hm', Finset.sum_range (fun i => D.model.angleAt (ty i))]
    have hbij : Function.Bijective (fun k : Fin m => t k) := by
      refine (Fintype.bijective_iff_surjective_and_card _).mpr ⟨?_, by simp [hm]⟩
      intro x
      obtain ⟨k, hk, hkx⟩ := hsurj x
      exact ⟨⟨k, hk⟩, hkx⟩
    have := Fintype.sum_bijective (fun k : Fin m => t k) hbij (fun k => D.model.angleAt (ty0 (t k)))
      (fun x => D.model.angleAt (ty0 x)) (fun _ => rfl)
    show ∑ k : Fin m, D.model.angleAt (ty0 (t k)) = _
    rw [this, ← hreal]
    exact Finset.sum_congr rfl (fun x _ => (hwdty x).symm)
  have hl0 : l 0 = 2 := by
    have h1 : Par (F.p (t 0)) pT := by simpa [hqe] using h0
    have h2 := hfirst _ h1
    rw [hlen_p (t 0)] at h2
    exact hlab_c _ h2
  have hrm : r m' ≠ 2 := by
    have h1 : Par (F.q (t m')) (-pT.1, -pT.2) := by
      have := hlastp
      rw [hpe, show m - 1 = m' by omega] at this
      exact this.symm
    have h2 := hlast _ h1
    rw [hlen_q (t m')] at h2
    exact hlab_ab _ h2
  obtain ⟨j, hjm, hne, hor⟩ := l10_5_local hα m' ty l r hl hr hlr hsum hl0 hrm
  have hray : ∀ u v : Fin 3, r j = u → l (j + 1) = v → BFanEdge D Q F u v := by
    intro u v hu hv
    refine ⟨t j, t (j + 1), hadj j (by omega), ?_, ?_⟩
    · rw [hlen_q (t j)]; subst hu; rfl
    · rw [hlen_p (t (j + 1))]; subst hv; rfl
  have h3 : ∀ v : Fin 3, v ≠ 2 → v = 0 ∨ v = 1 := by decide
  rcases hor with h | h
  · rcases h3 (l (j + 1)) (fun h' => hne (h.trans h'.symm)) with h' | h'
    · exact Or.inl (hray _ _ h h')
    · exact Or.inr (Or.inl (hray _ _ h h'))
  · rcases h3 (r j) (fun h' => hne (h'.trans h.symm)) with h' | h'
    · exact Or.inr (Or.inr (Or.inl (hray _ _ h' h)))
    · exact Or.inr (Or.inr (Or.inr (hray _ _ h' h)))

/-- With `beta = pi - 3 alpha`, `gamma = 2 alpha` and `alpha` not a rational multiple of `pi`, the side `c` differs from `a` and from `b`
(law of sines: `c = a` forces `alpha = pi/3`, `c = b` forces `alpha = pi/5`). -/
theorem slen_ne_c (D : CongruentRegionDissection N)
    (hβ : D.model.angleAt 1 = Real.pi - 3 * D.model.angleAt 0) (hγ : D.model.angleAt 2 = 2 * D.model.angleAt 0)
    (hα : ¬ ∃ q : ℚ, D.model.angleAt 0 = (q : ℝ) * Real.pi) :
    slen D 0 ≠ slen D 2 ∧ slen D 1 ≠ slen D 2 := by
  obtain ⟨r1, r2⟩ := slen_sin_rel' D
  have hpi := Real.pi_pos
  set α := D.model.angleAt 0 with hαd
  have hα0 : 0 < α := model_angle_pos' D 0
  have hβ0 : 0 < Real.pi - 3 * α := by rw [← hβ]; exact model_angle_pos' D 1
  have hsα : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα0 (by linarith)
  have ha := slen_pos D 0
  rw [hβ, hγ] at *
  constructor
  · intro h
    rw [← h] at r2
    have h1 : Real.sin α = Real.sin (2 * α) := mul_right_cancel₀ ha.ne' r2
    rw [Real.sin_two_mul] at h1
    have h2 : Real.cos α = Real.cos (Real.pi / 3) := by
      rw [Real.cos_pi_div_three]
      have := mul_left_cancel₀ hsα.ne' (show Real.sin α * 1 = Real.sin α * (2 * Real.cos α) by linarith)
      linarith
    have h3 := Real.injOn_cos ⟨hα0.le, by linarith⟩ ⟨by positivity, by linarith⟩ h2
    exact hα ⟨1 / 3, by rw [h3]; push_cast; ring⟩
  · intro h
    rw [h] at r1
    have h1 : Real.sin (Real.pi - 3 * α) = Real.sin (2 * α) := mul_right_cancel₀ ha.ne' (by linarith)
    rw [Real.sin_pi_sub] at h1
    have h2 := Real.sin_sub_sin (3 * α) (2 * α)
    rw [h1, sub_self] at h2
    have hs2 : 0 < Real.sin (α / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have h3 : Real.cos ((3 * α + 2 * α) / 2) = 0 := by
      have := h2.symm
      rcases mul_eq_zero.mp this with h4 | h4
      · rcases mul_eq_zero.mp h4 with h5 | h5
        · norm_num at h5
        · rw [show (3 * α - 2 * α) / 2 = α / 2 by ring] at h5; exact absurd h5 hs2.ne'
      · exact h4
    have h4 : Real.cos ((3 * α + 2 * α) / 2) = Real.cos (Real.pi / 2) := by rw [h3, Real.cos_pi_div_two]
    have h5 := Real.injOn_cos ⟨by linarith, by linarith⟩ ⟨by positivity, by linarith⟩ h4
    exact hα ⟨1 / 5, by push_cast; linarith⟩

/-- `l10_5_real` without the two side-length distinctness hypotheses (they follow from `hα`). -/
theorem l10_5_real' (D : CongruentRegionDissection N) (idx : Fin N → Equiv.Perm (Fin 3))
    (hidx : ∀ i k k', dist ((D.tile i).pts k) ((D.tile i).pts k') = dist (D.model.pts (idx i k)) (D.model.pts (idx i k')))
    (hidxA : ∀ i v, D.model.angleAt (idx i v) = (D.tile i).angleAt v)
    (hβ : D.model.angleAt 1 = Real.pi - 3 * D.model.angleAt 0) (hγ : D.model.angleAt 2 = 2 * D.model.angleAt 0)
    (hα : ¬ ∃ q : ℚ, D.model.angleAt 0 = (q : ℝ) * Real.pi)
    {Q : Plane} (hvert : ∃ j k, (D.tile j).pts k = Q) (pT : V2) (hpT : pT ≠ 0)
    (F : ExtFan D.toRegionDissection Q Unit) (hpe : F.pe () = (-pT.1, -pT.2)) (hqe : F.qe () = pT)
    (hfirst : ∀ x, Par (F.p x) pT → nsq (F.p x) = slen D 2 ^ 2)
    (hlast : ∀ x, Par (F.q x) (-pT.1, -pT.2) → nsq (F.q x) = slen D 0 ^ 2 ∨ nsq (F.q x) = slen D 1 ^ 2) :
    BFanEdge D Q F 2 0 ∨ BFanEdge D Q F 2 1 ∨ BFanEdge D Q F 0 2 ∨ BFanEdge D Q F 1 2 :=
  l10_5_real D idx hidx hidxA hβ hγ hα (slen_ne_c D hβ hγ hα).1 (slen_ne_c D hβ hγ hα).2 hvert pT hpT F hpe hqe hfirst hlast

end Erdos634.Draft.LaczFormal.RG

#print axioms Erdos634.Draft.LaczFormal.RG.fan_linear
#print axioms Erdos634.Draft.LaczFormal.RG.l10_5_real
#print axioms Erdos634.Draft.LaczFormal.RG.slen_ne_c
#print axioms Erdos634.Draft.LaczFormal.RG.l10_5_real'
