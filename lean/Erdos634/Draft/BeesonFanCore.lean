import Erdos634.Draft.LaczFormalGraphGen

/-!
# VertexFan, part 1: the abstract ray count of a cyclic fan

NOTE, UNAUDITED.  Credit: Laczkovich (DCG 48 (2012), Sect. 4, the half-lines `h_i` and the angular domains), Beeson
(arXiv 1206.2229 Lemma 12: "edges at `v` = tiles at `v` (+ 1)"), Beeson-Zhang.  Formalization debt, not progress on the /goal outcomes.

Built on the existing cyclic fan of `LaczFormalGraphFan.fan_cycle`.  Here: `dirOf` (unit direction of a ray), the distinct directions
(`spokes`) of the edge rays of a family of sectors, and the abstract theorem: for a cyclic fan of `k` sectors (`fan_cycle` output
plus `Disjoint'`) the number of distinct rays is exactly `k` (`cyc_spokes_card`).  Geometric instances: `BeesonFanVertex`.
-/

open scoped Classical

namespace Erdos634.Draft.BeesonFan

open Erdos634.Draft.LaczFormal.Graph

/-- Unit direction of a nonzero plane vector. -/
noncomputable def dirOf (u : V2) : V2 := (u.1 / Real.sqrt (nsq u), u.2 / Real.sqrt (nsq u))

theorem dirOf_eq_of_par {u v : V2} (h : Par u v) : dirOf u = dirOf v := by
  have hv := h.ne_right
  obtain ⟨c, hc, hu⟩ := h.smul
  have hn : nsq u = c ^ 2 * nsq v := by rw [hu]; unfold nsq; ring
  have hs : Real.sqrt (nsq u) = c * Real.sqrt (nsq v) := by
    rw [hn, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le]
  have hpos : 0 < Real.sqrt (nsq v) := Real.sqrt_pos.mpr (nsq_pos hv)
  unfold dirOf
  rw [hs, hu]
  ext <;> simp <;> field_simp

theorem par_of_dirOf_eq {u v : V2} (hu : u ≠ 0) (hv : v ≠ 0) (h : dirOf u = dirOf v) : Par u v := by
  have hpu : 0 < Real.sqrt (nsq u) := Real.sqrt_pos.mpr (nsq_pos hu)
  have hpv : 0 < Real.sqrt (nsq v) := Real.sqrt_pos.mpr (nsq_pos hv)
  have h1 : u.1 / Real.sqrt (nsq u) = v.1 / Real.sqrt (nsq v) := congrArg Prod.fst h
  have h2 : u.2 / Real.sqrt (nsq u) = v.2 / Real.sqrt (nsq v) := congrArg Prod.snd h
  rw [div_eq_div_iff hpu.ne' hpv.ne'] at h1 h2
  refine smul_par (c := Real.sqrt (nsq u) / Real.sqrt (nsq v)) (by positivity) hv ?_
  ext
  · show u.1 = Real.sqrt (nsq u) / Real.sqrt (nsq v) * v.1
    field_simp; linarith
  · show u.2 = Real.sqrt (nsq u) / Real.sqrt (nsq v) * v.2
    field_simp; linarith

section Abstract

variable {ι : Type*} [Fintype ι] (p q : ι → V2)

/-- The distinct edge-ray directions of a family of sectors. -/
noncomputable def spokes : Finset V2 :=
  Finset.univ.image (fun s => dirOf (p s)) ∪ Finset.univ.image (fun s => dirOf (q s))

variable {p q}
variable (e : ℕ → ι)

theorem e_mod (hper : ∀ n, e (n + Fintype.card ι) = e n) (hk : 0 < Fintype.card ι) (j : ℕ) :
    e j = e (j % Fintype.card ι) := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    by_cases hj : j < Fintype.card ι
    · rw [Nat.mod_eq_of_lt hj]
    · push_neg at hj
      obtain ⟨i, rfl⟩ : ∃ i, j = i + Fintype.card ι := ⟨j - Fintype.card ι, by omega⟩
      rw [hper, ih i (by omega), Nat.add_mod_right]

/-- Predecessor index: `e` of `n` is the successor of `e (n + k - 1)`. -/
theorem e_pred (hper : ∀ n, e (n + Fintype.card ι) = e n) (hk : 0 < Fintype.card ι) (n : ℕ) :
    e (n + Fintype.card ι - 1 + 1) = e n := by
  rw [show n + Fintype.card ι - 1 + 1 = n + Fintype.card ι by omega, hper]

theorem p_par_inj (hok : AllOK p q) (hdis : Disjoint' p q)
    (hpar : ∀ n, Par (p (e (n + 1))) (q (e n))) (hper : ∀ n, e (n + Fintype.card ι) = e n)
    (hinj : Set.InjOn e (Set.Iio (Fintype.card ι))) (hsurj : ∀ s, ∃ j < Fintype.card ι, e j = s)
    (hk : 0 < Fintype.card ι) {a b : ι} (hab : Par (p a) (p b)) : a = b := by
  obtain ⟨m, hm, rfl⟩ := hsurj a
  obtain ⟨n, hn, rfl⟩ := hsurj b
  set m1 := m + Fintype.card ι - 1
  set n1 := n + Fintype.card ι - 1
  have h1 : Par (p (e m)) (q (e m1)) := by
    have := hpar m1; rwa [e_pred e hper hk m] at this
  have h2 : Par (p (e n)) (q (e n1)) := by
    have := hpar n1; rwa [e_pred e hper hk n] at this
  have h3 : Par (q (e n1)) (q (e m1)) := (h2.symm).trans (hab.symm.trans h1)
  have h4 : e m1 = e n1 := by
    by_contra hne
    exact end_inj p q hok hdis hne h3
  have h5 : m1 % Fintype.card ι = n1 % Fintype.card ι := by
    have a1 := e_mod e hper hk m1
    have a2 := e_mod e hper hk n1
    exact hinj (Nat.mod_lt _ hk) (Nat.mod_lt _ hk) (by rw [← a1, ← a2]; exact h4)
  have h6 : (m1 + 1) % Fintype.card ι = (n1 + 1) % Fintype.card ι := Nat.ModEq.add_right 1 h5
  rw [← e_pred e hper hk m, ← e_pred e hper hk n, e_mod e hper hk (m + Fintype.card ι - 1 + 1),
    e_mod e hper hk (n + Fintype.card ι - 1 + 1)]
  exact congrArg e h6

/-- **The number of distinct rays of a cyclic fan of `k` sectors is `k`.** -/
theorem cyc_spokes_card [Nonempty ι] (hok : AllOK p q) (hdis : Disjoint' p q)
    (hpar : ∀ n, Par (p (e (n + 1))) (q (e n))) (hper : ∀ n, e (n + Fintype.card ι) = e n)
    (hinj : Set.InjOn e (Set.Iio (Fintype.card ι))) (hsurj : ∀ s, ∃ j < Fintype.card ι, e j = s) :
    (spokes p q).card = Fintype.card ι ∧
      spokes p q = Finset.univ.image (fun s => dirOf (p s)) := by
  have hk : 0 < Fintype.card ι := Fintype.card_pos
  have hP : Function.Injective (fun s => dirOf (p s)) := by
    intro a b hab
    exact p_par_inj e hok hdis hpar hper hinj hsurj hk
      (par_of_dirOf_eq (hok a).ne_p (hok b).ne_p hab)
  have hQP : Finset.univ.image (fun s => dirOf (q s)) ⊆ Finset.univ.image (fun s => dirOf (p s)) := by
    intro d hd
    obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨m, -, rfl⟩ := hsurj s
    exact Finset.mem_image.mpr ⟨e (m + 1), Finset.mem_univ _, dirOf_eq_of_par (hpar m)⟩
  have hEq : spokes p q = Finset.univ.image (fun s => dirOf (p s)) := by
    unfold spokes
    exact Finset.union_eq_left.mpr hQP
  refine ⟨?_, hEq⟩
  rw [hEq, Finset.card_image_of_injective _ hP, Finset.card_univ]

/-- Every ray of the fan is the start ray of exactly one sector and the end ray of exactly one sector. -/
theorem q_spoke_mem [Nonempty ι] (hok : AllOK p q) (hdis : Disjoint' p q)
    (hpar : ∀ n, Par (p (e (n + 1))) (q (e n))) (hper : ∀ n, e (n + Fintype.card ι) = e n)
    (hinj : Set.InjOn e (Set.Iio (Fintype.card ι))) (hsurj : ∀ s, ∃ j < Fintype.card ι, e j = s) (s : ι) :
    ∃ t, Par (p t) (q s) := by
  obtain ⟨m, -, rfl⟩ := hsurj s
  exact ⟨e (m + 1), hpar m⟩

end Abstract

end Erdos634.Draft.BeesonFan

#print axioms Erdos634.Draft.BeesonFan.cyc_spokes_card
