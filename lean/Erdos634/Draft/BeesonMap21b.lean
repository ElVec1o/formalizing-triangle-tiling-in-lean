import Erdos634.Draft.LaczFormalBZL7h15

/-!
# Beeson map, batch 21b: I-L10.3 (centre has an a/b edge, or both an a/c and a b/c edge), I-L10.5 (c/a or c/b edge at Q)

NOTE, UNAUDITED.  Credit: Michael Beeson (arXiv 1206.1974 v7, Lemmas 10.1, 10.3, 10.5), Roșu, Beeson-Zhang, Laczkovich
(DCG 48 (2012), Sect. 4, 8.1), Herdt, Paliy.  Formalization debt, not progress on the /goal outcomes.

* `l10_3_real`: printed Lemma 10.3 on the REAL cyclic fan of five corner sectors at a centre `X` of a congruent region
  dissection (angle multiset `0,2,3`).  Side index `0 = a`, `1 = b`, `2 = c` (side `u` opposite the model angle `u`).  An
  "`u/v` edge at `X`" is a ray shared by two adjacent fan tiles `x`, `y` (`Par (F.p y) (F.q x)`) such that `x` has its edge
  of length `slen D u` on the ray and `y` has its edge of length `slen D v`.  The proof is the parity core
  `centre_ab_or_ac_bc` run on the fan of `g1_of_centre`.  (Hypothesis `hα` is the printed "alpha not a rational multiple of pi".)
* `l10_5_local`: printed Lemma 10.5 as a LOCAL FAN MODEL at the boundary vertex `Q`: tiles `0..m` in order on the one side of
  the straight line `PQR`, each with a type (`0 = alpha, 1 = beta, 2 = gamma`) and the two side labels of its edges at `Q`
  (never the opposite side).  Angles at `Q` add to `pi` with `beta = pi - 3 alpha`, `gamma = 2 alpha`, `alpha` irrational
  multiple of `pi` (Lemma 10.1 is derived inside: types `{alpha,beta,gamma}` or `{alpha,alpha,alpha,beta}`).  First tile has
  its `c` edge on `PQ`, last tile an `a` or `b` edge on `QR`.  Conclusion: an interior ray with `c` on one side and `a` or
  `b` on the other.  NOT included: the bridge from a real boundary vertex to these local data (printed text of the
  hypothesis "the tile supported by QR ... has an a or b edge on PQ" is read as in the proof: the last tile has an a or b
  edge on QR, the first has a c edge on PQ).
-/

open scoped Classical
open Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal.Graph Erdos634.Draft.LaczFormal.Thm21 Erdos634.TilePlacement
namespace Erdos634.Draft.LaczFormal.RG

variable {N M : ℕ} [NeZero M]

/-- A "`u/v` edge" in the fan `F` at `X`: adjacent fan tiles `x`, `y` sharing a ray, `x` with its edge of side-type `u` on it
and `y` with its edge of side-type `v`. -/
def FanEdge (D : CongruentRegionDissection N) (X : Plane) (F : ExtFan D.toRegionDissection X Empty) (u v : Fin 3) : Prop :=
  ∃ x y : AtV D.toRegionDissection X, Par (F.p y) (F.q x) ∧
    nsq (F.q x) = slen D u ^ 2 ∧ nsq (F.p y) = slen D v ^ 2

set_option maxHeartbeats 1600000 in
/-- **Lemma 10.3 (Beeson), real fan.** -/
theorem l10_3_real (D : CongruentRegionDissection N) [HasFansC D.toRegionDissection] (P : ConvPoly M) (hreg : D.region = P.carrier)
    (idx : Fin N → Equiv.Perm (Fin 3))
    (hidx : ∀ i k k', dist ((D.tile i).pts k) ((D.tile i).pts k') = dist (D.model.pts (idx i k)) (D.model.pts (idx i k')))
    (hidxA : ∀ i v, D.model.angleAt (idx i v) = (D.tile i).angleAt v)
    (hβ : D.model.angleAt 1 = Real.pi - 3 * D.model.angleAt 0) (hγ : D.model.angleAt 2 = 2 * D.model.angleAt 0)
    {X : Plane} (hX : ∃ i k, (D.tile i).pts k = X)
    (hc0 : cnt D idx X 0 = 0) (hc1 : cnt D idx X 1 = 2) (hc2 : cnt D idx X 2 = 3) :
    ∃ F : ExtFan D.toRegionDissection X Empty, Fintype.card (AtV D.toRegionDissection X) = 5 ∧
      (FanEdge D X F 0 1 ∨ FanEdge D X F 1 0 ∨
        ((FanEdge D X F 0 2 ∨ FanEdge D X F 2 0) ∧ (FanEdge D X F 1 2 ∨ FanEdge D X F 2 1))) := by
  classical
  obtain ⟨F, hcor, hcard⟩ := centre_fan D P hreg idx hidxA hβ hγ hX hc0 hc1 hc2
  refine ⟨F, hcard, ?_⟩
  haveI hemp : IsEmpty Empty := inferInstance
  set m := Fintype.card (AtV D.toRegionDissection X) with hm
  have hmpos : 0 < m := card_pos_atV F hemp
  haveI : NeZero m := ⟨hmpos.ne'⟩
  let s : Fin m → AtV D.toRegionDissection X := fun i => tl F hemp i.val
  have hs_inj : Function.Injective s := by
    intro i j h; apply Fin.ext; exact tl_inj F hemp i.isLt j.isLt h
  have hs_surj : Function.Surjective s := by
    intro x; obtain ⟨j, hj, hjx⟩ := tl_surj F hemp x; exact ⟨⟨j, hj⟩, hjx⟩
  let ty : Fin m → Fin 3 := fun i => idx (s i).1 (cd D F hcor (s i)).1
  let l : Fin m → Fin 3 := fun i => idx (s i).1 (armQ (cd D F hcor (s i)).1 (cd D F hcor (s i)).2)
  let r : Fin m → Fin 3 := fun i => idx (s i).1 (armP (cd D F hcor (s i)).1 (cd D F hcor (s i)).2)
  have hl : ∀ i, l i ≠ ty i := fun i h => armQ_ne _ _ ((idx _).injective h)
  have hr : ∀ i, r i ≠ ty i := fun i h => armP_ne _ _ ((idx _).injective h)
  have hlr : ∀ i, l i ≠ r i := fun i h => armPQ_ne _ _ ((idx _).injective h).symm
  have hcount : ∀ j : Fin 3, (Finset.univ.filter (fun i : Fin m => ty i = j)).card = cnt D idx X j := by
    intro j
    rw [cnt_atv D idx (fun x => (cd D F hcor x).1) (fun x => (cd_spec D F hcor x).1) j]
    refine Finset.card_bij (fun i _ => s i) ?_ ?_ ?_
    · intro i hi; simpa [ty] using hi
    · intro i _ i' _ h; exact hs_inj h
    · intro x hx
      obtain ⟨i, hi⟩ := hs_surj x
      refine ⟨i, ?_, hi⟩
      subst hi
      simpa [ty] using hx
  have hcen := centre_ab_or_ac_bc ty l r hl hr hlr (by rw [hcount, hc0]) (by rw [hcount, hc1]) (by rw [hcount, hc2])
  -- a mismatched ray (u,v) at index i gives a FanEdge
  have hval : ∀ i : Fin m, (i + 1 : Fin m).val = (i.val + 1) % m := by
    intro i
    rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < m)]
  have ray : ∀ (i : Fin m) (u v : Fin 3), r i = u → l (i + 1) = v → FanEdge D X F u v := by
    intro i u v hu hv
    refine ⟨s i, s (i + 1), ?_, ?_, ?_⟩
    · have hyl : s (i + 1) = tl F hemp (i.val + 1) := by
        show tl F hemp (i + 1 : Fin m).val = _
        rw [hval, ← tl_mod F hemp]
      rw [hyl]; exact tl_adj F hemp i.val
    · obtain ⟨hk, -, hq⟩ := cd_spec D F hcor (s i)
      have := (arm_lens D idx hidx (s i).1 (cd D F hcor (s i)).1 (cd D F hcor (s i)).2).2
      rw [hk] at this
      rw [hq]; subst hu; exact this
    · obtain ⟨hk, hp, -⟩ := cd_spec D F hcor (s (i + 1))
      have := (arm_lens D idx hidx (s (i + 1)).1 (cd D F hcor (s (i + 1))).1 (cd D F hcor (s (i + 1))).2).1
      rw [hk] at this
      rw [hp]; subst hv; exact this
  rcases hcen with ⟨i, hi⟩ | ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
  · rcases hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl (ray i _ _ h1 h2)
    · exact Or.inr (Or.inl (ray i _ _ h1 h2))
  · refine Or.inr (Or.inr ⟨?_, ?_⟩)
    · rcases hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl (ray i _ _ h1 h2)
      · exact Or.inr (ray i _ _ h1 h2)
    · rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl (ray j _ _ h1 h2)
      · exact Or.inr (ray j _ _ h1 h2)

/-- Lemma 10.1 (the relevant part): at a boundary vertex with angles `n0 alpha + n1 beta + n2 gamma = pi`,
`beta = pi - 3 alpha`, `gamma = 2 alpha`, `alpha` an irrational multiple of `pi`: `(n0,n1,n2) = (1,1,1)` or `(3,1,0)`. -/
theorem l10_1_boundary {α : ℝ} (hα : ¬ ∃ q : ℚ, α = (q : ℝ) * Real.pi) (n0 n1 n2 : ℕ)
    (h : (n0 : ℝ) * α + n1 * (Real.pi - 3 * α) + n2 * (2 * α) = Real.pi) :
    n1 = 1 ∧ (n0 = 1 ∧ n2 = 1 ∨ n0 = 3 ∧ n2 = 0) := by
  have hpi := Real.pi_pos
  have key : ((n0 : ℝ) + 2 * n2 - 3 * n1) * α = (1 - (n1 : ℝ)) * Real.pi := by linarith
  have hn1 : n1 = 1 := by
    by_contra hne
    have hd : ((n0 : ℝ) + 2 * n2 - 3 * n1) ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at key
      have : (1 - (n1 : ℝ)) = 0 := by
        rcases mul_eq_zero.mp key.symm with h1 | h1
        · exact h1
        · exact absurd h1 hpi.ne'
      apply hne
      have : (n1 : ℝ) = 1 := by linarith
      exact_mod_cast this
    apply hα
    refine ⟨((1 - (n1 : ℚ)) / ((n0 : ℚ) + 2 * n2 - 3 * n1)), ?_⟩
    push_cast
    rw [div_mul_eq_mul_div, eq_div_iff hd]
    linarith
  subst hn1
  push_cast at h key
  have h2 : (n0 : ℝ) + 2 * n2 = 3 ∨ ((n0 : ℝ) + 2 * n2 - 3 * 1) = 0 := by
    right
    by_contra hd
    have : α * ((n0 : ℝ) + 2 * n2 - 3 * 1) = 0 := by linarith
    rcases mul_eq_zero.mp this with h1 | h1
    · apply hα; exact ⟨0, by simp [h1]⟩
    · exact hd h1
  have h3 : n0 + 2 * n2 = 3 := by
    rcases h2 with h2 | h2
    · exact_mod_cast h2
    · have : (n0 : ℝ) + 2 * n2 = 3 := by linarith
      exact_mod_cast this
  refine ⟨rfl, ?_⟩
  omega

/-- **Lemma 10.5 (Beeson), local fan model at `Q`.** -/
theorem l10_5_local {α : ℝ} (hα : ¬ ∃ q : ℚ, α = (q : ℝ) * Real.pi)
    (m : ℕ) (ty l r : ℕ → Fin 3)
    (hl : ∀ i, l i ≠ ty i) (hr : ∀ i, r i ≠ ty i) (hlr : ∀ i, l i ≠ r i)
    (hsum : ∑ i ∈ Finset.range (m + 1),
        (if ty i = 0 then α else if ty i = 1 then Real.pi - 3 * α else 2 * α) = Real.pi)
    (h0 : l 0 = 2) (hm : r m ≠ 2) :
    ∃ j, j < m ∧ r j ≠ l (j + 1) ∧ (r j = 2 ∨ l (j + 1) = 2) := by
  -- type counts
  set S := Finset.range (m + 1)
  set n0 := (S.filter fun i => ty i = 0).card
  set n1 := (S.filter fun i => ty i = 1).card
  set n2 := (S.filter fun i => ty i = 2).card
  have hpt : ∀ i, (if ty i = 0 then α else if ty i = 1 then Real.pi - 3 * α else 2 * α) =
      (if ty i = 0 then α else 0) + (if ty i = 1 then Real.pi - 3 * α else 0) + (if ty i = 2 then 2 * α else 0) := by
    intro i
    generalize ty i = t
    fin_cases t <;> simp
  have hs : ∑ i ∈ S, (if ty i = 0 then α else if ty i = 1 then Real.pi - 3 * α else 2 * α) =
      (n0 : ℝ) * α + n1 * (Real.pi - 3 * α) + n2 * (2 * α) := by
    simp_rw [hpt]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter, ← Finset.sum_filter]
    simp [n0, n1, n2]
    ring
  have hcls := l10_1_boundary hα n0 n1 n2 (by rw [← hs]; exact hsum)
  have hend : ∀ i, ind (l i = 2) + ind (r i = 2) = ind (ty i = 0) + ind (ty i = 1) := by
    intro i
    have a1 := hl i; have a2 := hr i; have a3 := hlr i
    unfold ind
    revert a1 a2 a3
    generalize l i = u; generalize r i = v; generalize ty i = t
    revert u v t
    intro u v t
    fin_cases u <;> fin_cases v <;> fin_cases t <;> simp
  have hev : (∑ i ∈ Finset.range (m + 1), (ind (l i = 2) + ind (r i = 2))) % 2 = 0 := by
    have : ∑ i ∈ Finset.range (m + 1), (ind (l i = 2) + ind (r i = 2)) = n0 + n1 := by
      rw [Finset.sum_congr rfl (fun i _ => hend i), Finset.sum_add_distrib]
      simp only [ind, Finset.card_filter, n0, n1, S]
      first | rfl | (congr 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;> simp)
    rw [this]
    omega
  exact lin_parity l r 2 m h0 hm hev

/-- Non-vacuity of `l10_5_local`: `alpha = 1` radian (irrational multiple of `pi`), the fan `alpha, beta, gamma` with
labels `(l,r) = (c,b), (a,c), (a,b)`; every hypothesis holds, and the conclusion is the ray between tiles 1 and 2. -/
theorem l10_5_local_witness :
    ∃ (α : ℝ) (_ : ¬ ∃ q : ℚ, α = (q : ℝ) * Real.pi) (m : ℕ) (ty l r : ℕ → Fin 3),
      (∀ i, l i ≠ ty i) ∧ (∀ i, r i ≠ ty i) ∧ (∀ i, l i ≠ r i) ∧
      ∑ i ∈ Finset.range (m + 1), (if ty i = 0 then α else if ty i = 1 then Real.pi - 3 * α else 2 * α) = Real.pi ∧
      l 0 = 2 ∧ r m ≠ 2 ∧ ∃ j, j < m ∧ r j ≠ l (j + 1) ∧ (r j = 2 ∨ l (j + 1) = 2) := by
  have hirr : ¬ ∃ q : ℚ, (1 : ℝ) = (q : ℝ) * Real.pi := by
    rintro ⟨q, hq⟩
    have hq0 : (q : ℝ) ≠ 0 := by rintro h; rw [h] at hq; norm_num at hq
    have : Real.pi = ((q⁻¹ : ℚ) : ℝ) := by push_cast; field_simp; linarith
    exact irrational_pi ⟨q⁻¹, this.symm⟩
  let ty : ℕ → Fin 3 := fun i => if i = 0 then 0 else if i = 1 then 1 else 2
  let l : ℕ → Fin 3 := fun i => if i = 0 then 2 else if i = 1 then 0 else 1
  let r : ℕ → Fin 3 := fun i => if i = 0 then 1 else if i = 1 then 2 else 0
  refine ⟨1, hirr, 2, ty, l, r, ?_, ?_, ?_, ?_, ?_, ?_, ⟨1, by norm_num, ?_, ?_⟩⟩
  · intro i; simp only [ty, l]; split_ifs <;> decide
  · intro i; simp only [ty, r]; split_ifs <;> decide
  · intro i; simp only [l, r]; split_ifs <;> decide
  · simp [Finset.sum_range_succ, ty]; ring
  · simp [l]
  · simp [r]
  · simp [r, l]
  · simp [r]

end Erdos634.Draft.LaczFormal.RG

#print axioms Erdos634.Draft.LaczFormal.RG.l10_3_real
#print axioms Erdos634.Draft.LaczFormal.RG.l10_5_local
#print axioms Erdos634.Draft.LaczFormal.RG.l10_5_local_witness
#print axioms Erdos634.Draft.LaczFormal.RG.l10_1_boundary
