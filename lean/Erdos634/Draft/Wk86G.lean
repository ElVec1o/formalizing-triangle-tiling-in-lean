import Mathlib
import Erdos634.Draft.Wk84Z31

/-!
# Wk86G: closing task C9 of the audit internal notes: Beeson-Zhang Lemma 3.1 at a BOUNDARY pi-vertex (2026-11-28)

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  No label is raised by this file.
Credit: Michael Beeson and Yan X Zhang (arXiv 2604.01314v1, Lemma 3.1, Table 2), Michael Beeson (1206.1974 v7, Lemma 12.2),
Beeson-Rosu, Laczkovich.  `half_fan_gen`, `fan_crs_pos_gen`, `lemma122_fan_gen` re-run the proofs of `BeesonL71.half_fan`,
`BeesonL84.fan_crs_pos`, `BeesonRF25.lemma122_fan_v` for a fan with external sectors, each of width at least `pi`; at a point in
the relative interior of a side of the target the single external sector has width exactly `pi`.

`z_l31_boundary`: the conclusion of `Wk84Z31.z_l31_interior` for `Q` in the relative interior of a side of the target.
With `Wk84Z31.z_l31_interior` (interior `Q`) this covers every non-corner point `Q` of the triangle target (the two cases are
two theorems; they are not merged into one statement).  Witness for the boundary case: `Wk86H.z_l31_boundary_witness`.
NOT covered: polygon targets other than triangles.  A target corner `Q` is excluded.
-/

open Erdos634.Geometry Erdos634.BeesonMap22a Erdos634.CertCoord Erdos634.Draft.LaczFormal.Graph Erdos634.Draft.BeesonFan
  Erdos634.BeesonL71 Erdos634.Draft.BeesonL71 Erdos634.Draft.BeesonL84 Erdos634.Draft.Wk84Z31

namespace Erdos634.Draft.Wk86G

variable {N : ℕ}

open scoped Classical in
/-- The half fan between two opposite spokes, when every external sector has width at least `pi`: the angle sum is `pi` and all
sectors in it are tiles. -/
theorem half_fan_gen (D : Dissection N) {V : Plane} {κ : Type} [Fintype κ] (F : ExtFan D V κ)
    (hext : ∀ j, Real.pi ≤ wd (F.pe j) (F.qe j)) (s t : AtV D V) {u : V2}
    (hs : Par (F.p s) u) (ht : Par (F.q t) (-u.1, -u.2)) :
    ∃ a r : ℕ, F.e a = Sum.inl s ∧ F.e (a + r) = Sum.inl t ∧
      ∑ i ∈ Finset.range (r + 1), fanW F (a + i) = Real.pi ∧ ∀ i, i ≤ r → ∃ y : AtV D V, F.e (a + i) = Sum.inl y := by
  set C := Fintype.card (AtV D V ⊕ κ) with hC
  obtain ⟨a0, ha0, hea0⟩ := F.hsurj (Sum.inl s)
  obtain ⟨b0, hb0, heb0⟩ := F.hsurj (Sum.inl t)
  have hCpos : 0 < C := lt_of_le_of_lt (Nat.zero_le _) ha0
  have hperiod : ∀ n, F.e (n + C) = F.e n := F.hper
  have hperk : ∀ k n, F.e (n + k * C) = F.e n := by
    intro k; induction k with
    | zero => intro n; simp
    | succ k ih => intro n; rw [Nat.succ_mul, ← add_assoc, hperiod, ih]
  obtain ⟨b, hb1, hb2, heb⟩ : ∃ b, a0 ≤ b ∧ b < a0 + C ∧ F.e b = Sum.inl t := by
    by_cases h : a0 ≤ b0
    · exact ⟨b0, h, by omega, heb0⟩
    · exact ⟨b0 + C, by omega, by omega, by rw [hperiod]; exact heb0⟩
  obtain ⟨r, rfl⟩ : ∃ r, b = a0 + r := ⟨b - a0, by omega⟩
  set w : AtV D V ⊕ κ → ℝ := fun o => wd (Sum.elim F.p F.pe o) (Sum.elim F.q F.qe o) with hw
  have hwfan : ∀ n, fanW F n = w (F.e n) := fun n => rfl
  have hwpos : ∀ o, 0 < w o := fun o => by
    rcases o with s' | j
    · exact wd_pos (F.hok s')
    · exact wd_pos (F.hokE j)
  have htot : ∑ o, w o = 2 * Real.pi := by
    rw [Fintype.sum_sum_type]
    simpa [hw] using F.hsum
  have hmod : ∀ n, F.e n = F.e (n % C) := by
    intro n
    have : n = n % C + (n / C) * C := by rw [mul_comm]; exact (Nat.mod_add_div n C).symm
    conv_lhs => rw [this]
    exact hperk _ _
  have hinjr : Set.InjOn (fun i => F.e (a0 + i)) (Set.Iio (r + 1)) := by
    intro i hi j hj hij
    simp only [Set.mem_Iio] at hi hj
    simp only at hij
    rw [hmod (a0 + i), hmod (a0 + j)] at hij
    have hi1 : (a0 + i) % C < C := Nat.mod_lt _ hCpos
    have hj1 : (a0 + j) % C < C := Nat.mod_lt _ hCpos
    have := F.hinj (Set.mem_Iio.mpr hi1) (Set.mem_Iio.mpr hj1) hij
    have h2 : (a0 + i) % C = (a0 + j) % C := this
    have h3 : i < C := by omega
    have h4 : j < C := by omega
    rcases lt_trichotomy i j with h | h | h
    · exfalso
      have := (Nat.modEq_iff_dvd' (by omega : a0 + i ≤ a0 + j)).mp h2
      have hd : (j - i) < C := by omega
      have : C ∣ (a0 + j - (a0 + i)) := this
      have h5 : a0 + j - (a0 + i) = j - i := by omega
      rw [h5] at this
      exact absurd (Nat.le_of_dvd (by omega) this) (by omega)
    · exact h
    · exfalso
      have := (Nat.modEq_iff_dvd' (by omega : a0 + j ≤ a0 + i)).mp h2.symm
      have : C ∣ (a0 + i - (a0 + j)) := this
      have h5 : a0 + i - (a0 + j) = i - j := by omega
      rw [h5] at this
      exact absurd (Nat.le_of_dvd (by omega) this) (by omega)
  have hle : ∑ i ∈ Finset.range (r + 1), fanW F (a0 + i) ≤ 2 * Real.pi := by
    have : ∑ i ∈ Finset.range (r + 1), fanW F (a0 + i) =
        ∑ o ∈ (Finset.range (r + 1)).image (fun i => F.e (a0 + i)), w o := by
      rw [Finset.sum_image (fun i hi j hj hij => hinjr (Set.mem_Iio.mpr (Finset.mem_range.mp hi)) (Set.mem_Iio.mpr (Finset.mem_range.mp hj)) hij)]
      exact Finset.sum_congr rfl fun i _ => hwfan _
    rw [this, ← htot]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun o _ _ => (hwpos o).le)
  have hpos : 0 < ∑ i ∈ Finset.range (r + 1), fanW F (a0 + i) :=
    Finset.sum_pos (fun i _ => fanW_pos F _) ⟨0, by simp⟩
  have hP : fanP F a0 = F.p s := by unfold fanP; rw [hea0]; rfl
  have hQ : fanQ F (a0 + r) = F.q t := by unfold fanQ; rw [heb]; rfl
  obtain ⟨h1, h2⟩ := opposite_of_par hs ht
  have hpi : wd (fanP F a0) (fanQ F (a0 + r)) = Real.pi := by
    rw [hP, hQ]; exact wd_opposite h1 h2
  have hch := fan_angle_chain F a0 r
  rw [hpi] at hch
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp hch
  have hpi0 := Real.pi_pos
  have hk1 : (k : ℝ) < 1 := by
    by_contra h; rw [not_lt] at h
    nlinarith
  have hk2 : (-1 : ℝ) < k := by
    by_contra h; rw [not_lt] at h
    nlinarith
  have : k = 0 := by
    have a1 : k < 1 := by exact_mod_cast hk1
    have a2 : -1 < k := by exact_mod_cast hk2
    omega
  subst this
  simp at hk
  have hsum : ∑ i ∈ Finset.range (r + 1), fanW F (a0 + i) = Real.pi := by linarith
  refine ⟨a0, r, hea0, heb, hsum, fun i hi => ?_⟩
  rcases h : F.e (a0 + i) with y | j
  · exact ⟨y, rfl⟩
  · exfalso
    have hi0 : i ≠ 0 := by
      intro h0
      subst h0
      rw [add_zero, hea0] at h
      cases h
    have hsub : ({0, i} : Finset ℕ) ⊆ Finset.range (r + 1) := by
      intro m hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl <;> simp <;> omega
    have h2' := Finset.sum_le_sum_of_subset_of_nonneg (f := fun m => fanW F (a0 + m)) hsub
      (fun m _ _ => (fanW_pos F _).le)
    rw [Finset.sum_pair (Ne.symm hi0), hsum] at h2'
    have h3 : Real.pi ≤ fanW F (a0 + i) := by
      have : fanW F (a0 + i) = wd (F.pe j) (F.qe j) := by
        unfold fanW fanP fanQ; rw [h]; rfl
      rw [this]; exact hext j
    have := fanW_pos F (a0 + 0)
    linarith

theorem fan_crs_pos_gen {D : Dissection N} {V : Plane} {κ : Type} [Fintype κ] (F : ExtFan D V κ) (a r j : ℕ) (hj : j < r)
    (hsum : ∑ i ∈ Finset.range (r + 1), fanW F (a + i) = Real.pi) : 0 < crs (fanP F a) (fanQ F (a + j)) := by
  have hch := fan_angle_chain F a j
  set S : ℝ := ∑ i ∈ Finset.range (j + 1), fanW F (a + i) with hS
  have hSpos : 0 < S := Finset.sum_pos (fun i _ => fanW_pos F _) ⟨0, by simp⟩
  have hSlt : S < Real.pi := by
    have hsub : Finset.range (j + 2) ⊆ Finset.range (r + 1) := Finset.range_subset_range.mpr (by omega)
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun i => fanW F (a + i)) hsub (fun i _ _ => (fanW_pos F _).le)
    rw [hsum, Finset.sum_range_succ] at h1
    have := fanW_pos F (a + (j + 1))
    linarith
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp hch
  have hpi0 := Real.pi_pos
  have hle := wd_le_pi (fanP F a) (fanQ F (a + j))
  have hlo : -Real.pi < wd (fanP F a) (fanQ F (a + j)) := Complex.neg_pi_lt_arg _
  have hk1 : (k : ℝ) < 1 := by by_contra h; rw [not_lt] at h; nlinarith
  have hk2 : (-1 : ℝ) < k := by by_contra h; rw [not_lt] at h; nlinarith
  have hk0 : k = 0 := by
    have a1 : k < 1 := by exact_mod_cast hk1
    have a2 : -1 < k := by exact_mod_cast hk2
    omega
  subst hk0
  simp at hk
  have hw : wd (fanP F a) (fanQ F (a + j)) = S := by linarith
  exact crs_pos_of_wd (by rw [hw]; exact hSpos) (by rw [hw]; exact hSlt)

set_option maxHeartbeats 1600000 in
open scoped Classical in
/-- `BeesonRF25.lemma122_fan_v` for a fan whose external sectors all have width at least `pi`. -/
theorem lemma122_fan_gen (D : CongruentDissection N) {V : Plane} {κ : Type} [Fintype κ] (F : ExtFan D.toDissection V κ)
    (hext : ∀ j, Real.pi ≤ wd (F.pe j) (F.qe j)) (kR : Fin 3)
    (hR : mA D kR = 2 * Real.pi / 3)
    (hirr : ¬ ∃ q : ℚ, mA D (kR + 1) = (q : ℝ) * Real.pi) {c : ℝ}
    (hc : c = dist (D.model.pts (kR + 1)) (D.model.pts (kR + 2)))
    (s t : AtV D.toDissection V) {u : V2} (hs : Par (F.p s) u) (ht : Par (F.q t) (-u.1, -u.2))
    (hvs : ∃ k, (D.tile s.1).pts k = V)
    (hend : (nsq (F.p s) ≠ c ^ 2 ∧ nsq (F.q t) = c ^ 2) ∨ (nsq (F.p s) = c ^ 2 ∧ nsq (F.q t) ≠ c ^ 2)) :
    ∃ a r j : ℕ, j < r ∧ ∃ y z : AtV D.toDissection V, F.e (a + j) = Sum.inl y ∧ F.e (a + j + 1) = Sum.inl z ∧
      ((nsq (F.q y) = c ^ 2 ∧ nsq (F.p z) ≠ c ^ 2) ∨ (nsq (F.q y) ≠ c ^ 2 ∧ nsq (F.p z) = c ^ 2)) ∧
      (∃ k, (D.tile y.1).pts k = V) ∧ (∃ k, (D.tile z.1).pts k = V) ∧ 0 < crs (F.p s) (F.q y) := by
  obtain ⟨a, r, hea, her, hsum, htile⟩ := half_fan_gen D.toDissection F hext s t hs ht
  have hxs' : ∀ i, ∃ y : AtV D.toDissection V, i ≤ r → F.e (a + i) = Sum.inl y := by
    intro i
    by_cases hi : i ≤ r
    · obtain ⟨y, hy⟩ := htile i hi
      exact ⟨y, fun _ => hy⟩
    · exact ⟨s, fun h => absurd h hi⟩
  choose xs hxs using hxs'
  have hxs0 : xs 0 = s := by
    have := hxs 0 (Nat.zero_le _)
    rw [add_zero, hea] at this
    exact (Sum.inl.inj this).symm
  have hxsr : xs r = t := by
    have := hxs r le_rfl
    rw [her] at this
    exact (Sum.inl.inj this).symm
  have hw : ∀ i, i ≤ r → fanW F (a + i) = (D.tile (xs i).1).localAngle V := by
    intro i hi
    unfold fanW fanP fanQ
    rw [hxs i hi]
    exact F.hwd (xs i)
  have hwpos : ∀ i, 0 < fanW F (a + i) := fun i => fanW_pos F _
  have hwle : ∀ i, fanW F (a + i) ≤ Real.pi := fun i => wd_le_pi _ _
  obtain ⟨k0, hk0⟩ := hvs
  have hs_lt : (D.tile s.1).localAngle V < Real.pi := by
    have := vertex_angle_lt D s.1 k0
    rwa [hk0] at this
  have hr1 : 1 ≤ r := by
    by_contra h
    have h0 : r = 0 := by omega
    subst h0
    have h0' : fanW F (a + 0) = Real.pi := by simpa using hsum
    rw [hw 0 le_rfl, hxs0] at h0'
    linarith
  have hlt : ∀ i, i ≤ r → fanW F (a + i) < Real.pi := by
    intro i hi
    obtain ⟨j, hj, hji⟩ : ∃ j, j ≤ r ∧ j ≠ i := by
      by_cases h : i = 0
      · exact ⟨1, hr1, by omega⟩
      · exact ⟨0, by omega, by omega⟩
    have hsub : ({i, j} : Finset ℕ) ⊆ Finset.range (r + 1) := by
      intro m hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl <;> simp <;> omega
    have := Finset.sum_le_sum_of_subset_of_nonneg (f := fun m => fanW F (a + m)) hsub (fun m _ _ => (hwpos m).le)
    rw [Finset.sum_pair (Ne.symm hji), hsum] at this
    linarith [hwpos j]
  have hcls : ∀ i, ∃ g : Fin 3, i ≤ r → (∃ k, (D.tile (xs i).1).pts k = V) ∧ (D.tile (xs i).1).localAngle V = mA D g := by
    intro i
    by_cases hi : i ≤ r
    · obtain ⟨hv, g, hg⟩ := tile_class D (xs i).1 V (by rw [← hw i hi]; exact hwpos i) (by rw [← hw i hi]; exact hlt i hi)
      exact ⟨g, fun _ => ⟨hv, hg⟩⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose g hg using hcls
  have hab : mA D (kR + 1) + mA D (kR + 2) = Real.pi / 3 := by
    have := mA_rot D kR; linarith
  have hS : ∀ i ∈ Finset.range (r + 1), i ≤ r := fun i hi => Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  obtain ⟨x, y, z, hsumx, hcount⟩ := counts (Finset.range (r + 1)) g kR (fun i => fanW F (a + i))
    (mA D (kR + 1)) (mA D (kR + 2)) (2 * Real.pi / 3)
    (fun i hi h => by simp only; rw [hw i (hS i hi), (hg i (hS i hi)).2, h])
    (fun i hi h => by simp only; rw [hw i (hS i hi), (hg i (hS i hi)).2, h])
    (fun i hi h => by simp only; rw [hw i (hS i hi), (hg i (hS i hi)).2, h, hR])
  have hev := Erdos634.Draft.BeesonL71.even_nonright_obt (mA D (kR + 1)) (mA D (kR + 2)) hab hirr x y z (by rw [← hsumx]; exact hsum)
  set nr : ℕ → Bool := fun i => decide (g i ≠ kR) with hnr
  set cp : ℕ → Bool := fun i => decide (nsq (F.p (xs i)) = c ^ 2) with hcp
  set cq : ℕ → Bool := fun i => decide (nsq (F.q (xs i)) = c ^ 2) with hcq
  have hpat : ∀ i, i ≤ r → (g i = kR → nsq (F.p (xs i)) ≠ c ^ 2 ∧ nsq (F.q (xs i)) ≠ c ^ 2) ∧
      (g i ≠ kR → (nsq (F.p (xs i)) = c ^ 2 ∧ nsq (F.q (xs i)) ≠ c ^ 2) ∨ (nsq (F.q (xs i)) = c ^ 2 ∧ nsq (F.p (xs i)) ≠ c ^ 2)) :=
    fun i hi => Erdos634.Draft.BeesonL71.vertex_pattern_obt D F (xs i) (hg i hi).1 kR hR (g i) (hg i hi).2 hc
  have hnr' : ∀ i, i ≤ r → nr i = true → (cq i = true ↔ cp i = false) := by
    intro i hi h
    have hne : g i ≠ kR := by simpa [hnr] using h
    rcases (hpat i hi).2 hne with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> simp [hcp, hcq, a1, a2]
  have hr' : ∀ i, i ≤ r → nr i = false → cp i = false ∧ cq i = false := by
    intro i hi h
    have heq : g i = kR := by simpa [hnr] using h
    obtain ⟨a1, a2⟩ := (hpat i hi).1 heq
    simp [hcp, hcq, a1, a2]
  have hev' : Even (∑ i ∈ Finset.range (r + 1), b2n (nr i)) := by rw [hcount]; exact hev
  have hcp0 : cp 0 = decide (nsq (F.p s) = c ^ 2) := by simp [hcp, hxs0]
  have hcqr : cq r = decide (nsq (F.q t) = c ^ 2) := by simp [hcq, hxsr]
  have key : ∃ j, j < r ∧ cq j ≠ cp (j + 1) := by
    rcases hend with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact fan_parity_fwd r nr cp cq hnr' hr' (by rw [hcp0]; simpa using e1) (by rw [hcqr]; simpa using e2) hev'
    · obtain ⟨i, hi, hne⟩ := fan_parity (r + 1) (Nat.succ_pos r) nr cp cq
        (fun i hi h => by
          have := hnr' i (by omega) h
          cases hp : cp i <;> cases hq : cq i <;> simp_all)
        (fun i hi h => hr' i (by omega) h)
        (by rw [hcp0]; simpa using e1) (by have h3 : r + 1 - 1 = r := by omega
                                           rw [h3, hcqr]; simpa using e2) hev'
      exact ⟨i, by omega, hne⟩
  obtain ⟨j, hj, hne⟩ := key
  have hcr : 0 < crs (F.p s) (F.q (xs j)) := by
    have h := fan_crs_pos_gen F a r j hj hsum
    have e1 : fanP F a = F.p s := by unfold fanP; rw [hea]; rfl
    have e2 : fanQ F (a + j) = F.q (xs j) := by unfold fanQ; rw [hxs j hj.le]; rfl
    rwa [e1, e2] at h
  refine ⟨a, r, j, hj, xs j, xs (j + 1), hxs j hj.le, by rw [add_assoc]; exact hxs (j + 1) hj, ?_,
    (hg j hj.le).1, (hg (j + 1) hj).1, hcr⟩
  by_cases h1 : nsq (F.q (xs j)) = c ^ 2 <;> by_cases h2 : nsq (F.p (xs (j + 1))) = c ^ 2 <;>
    simp [hcp, hcq, h1, h2] at hne ⊢

set_option maxHeartbeats 1600000 in
/-- The argument of `Wk84Z31.z_l31_interior` for any fan at `Q` whose external sectors have width at least `pi`. -/
theorem z_l31_of_fan (D : CongruentDissection N) {Q u : Plane} (hu : u ≠ 0) {κ : Type} [Fintype κ]
    (F : ExtFan D.toDissection Q κ) (hext : ∀ j, Real.pi ≤ wd (F.pe j) (F.qe j))
    (kR : Fin 3) (hR : mA D kR = 2 * Real.pi / 3) (hirr : ¬ ∃ q : ℚ, mA D (kR + 1) = (q : ℝ) * Real.pi) {c : ℝ}
    (hc : c = dist (D.model.pts (kR + 1)) (D.model.pts (kR + 2))) {s t : Fin N} {e : ℝ} (hs : EdgeAt D s Q u c 1)
    (ht : EdgeAt D t Q (-u) e (-1)) (he : e ≠ c) :
    ∃ w : Plane, 0 < cross u w ∧ ∃ y z : Fin N, y ≠ z ∧ ∃ ey ez : ℝ, EdgeAt D y Q w ey (-1) ∧ EdgeAt D z Q w ez 1 ∧
      ((ey = c ∧ ez ≠ c) ∨ (ey ≠ c ∧ ez = c)) := by
  obtain ⟨js, js', ms, a1, a2, a3, hsQ, ⟨ls, hls, hsu⟩, hsd, hsS⟩ := hs
  obtain ⟨jt, jt', mt, b1, b2, b3, htQ, ⟨lt', hlt, htu⟩, htd, htS⟩ := ht
  have hc0 : 0 ≤ c := by rw [hc]; exact dist_nonneg
  have he0 : 0 ≤ e := by rw [← htd]; exact dist_nonneg
  have mems : Q ∈ (D.tile s).carrier := by rw [← hsQ]; exact subset_convexHull ℝ _ ⟨js, rfl⟩
  have memt : Q ∈ (D.tile t).carrier := by rw [← htQ]; exact subset_convexHull ℝ _ ⟨jt, rfl⟩
  let S : AtV D.toDissection Q := ⟨s, mems⟩
  let T : AtV D.toDissection Q := ⟨t, memt⟩
  have hPs : Par (toV2 ((D.tile s).pts js' - Q)) (toV2 u) := par_of_smul hu hls hsu
  have hPt : Par (toV2 ((D.tile t).pts jt' - Q)) (toV2 (-u)) := par_of_smul (neg_ne_zero.mpr hu) hlt htu
  have ks := (edge_orient D.toDissection F S ⟨js, hsQ⟩ js js' ms hsQ a1 a2 a3 hPs).2 (by
    rw [crs_toV2]; simpa using hsS)
  have kt := (edge_orient D.toDissection F T ⟨jt, htQ⟩ jt jt' mt htQ b1 b2 b3 hPt).1 (by
    rw [crs_toV2]
    have : 0 < -1 * cross (-u) ((D.tile t).pts mt - Q) := htS
    linarith)
  have hneg : toV2 (-u) = (-(toV2 u).1, -(toV2 u).2) := by simp [toV2]
  have ns : nsq (F.p S) = c ^ 2 := by rw [ks.2]; show dist ((D.tile s).pts js') Q ^ 2 = c ^ 2; rw [hsd]
  have nt : nsq (F.q T) ≠ c ^ 2 := by
    rw [kt.2]
    show dist ((D.tile t).pts jt') Q ^ 2 ≠ c ^ 2
    rw [htd]
    intro h
    exact he ((sq_eq_sq₀ he0 hc0).mp h)
  have hqT : Par (F.q T) (-(toV2 u).1, -(toV2 u).2) := hneg ▸ kt.1
  obtain ⟨a, r, j, hj, y, z, hy, hz, hmis, hvy, hvz, hcr⟩ :=
    lemma122_fan_gen D F hext kR hR hirr hc S T ks.1 hqT ⟨js, hsQ⟩ (Or.inr ⟨ns, nt⟩)
  have hPar : Par (F.p z) (F.q y) := by
    have := F.hP (a + j)
    rw [hy, hz] at this
    exact this
  obtain ⟨ky, mpy, mqy, hky, y1, y2, y3, hpy, hqy, -, hnqy, hposy⟩ := spoke_data D F y hvy
  obtain ⟨kz, mpz, mqz, hkz, z1, z2, z3, hpz, hqz, hnpz, -, hposz⟩ := spoke_data D F z hvz
  obtain ⟨w, hw⟩ : ∃ w : Plane, w = (D.tile y.1).pts mqy - Q := ⟨_, rfl⟩
  have hwq : toV2 w = F.q y := by rw [hw]; exact hqy
  have hwpos : 0 < cross u w := by
    rw [← crs_toV2, hwq]
    exact crs_scale_left ks.1 hcr
  obtain ⟨lz, hlz, hzw⟩ : ∃ l : ℝ, 0 < l ∧ (D.tile z.1).pts mpz - Q = l • w := by
    obtain ⟨h1, h2⟩ := hPar
    rw [← hpz, ← hwq] at h1 h2
    obtain ⟨v, hv⟩ : ∃ v : Plane, v = (D.tile z.1).pts mpz - Q := ⟨_, rfl⟩
    rw [← hv] at h1 h2
    rw [← hv]
    have h1' : cross v w = 0 := by rw [← crs_toV2]; exact h1
    have hww : 0 < w 0 ^ 2 + w 1 ^ 2 := by
      have : w ≠ 0 := by
        intro h0
        rw [h0] at hwpos
        simp [cross] at hwpos
      by_contra hle
      have e0 : w 0 = 0 := by nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)]
      have e1 : w 1 = 0 := by nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)]
      exact this (by ext i; fin_cases i <;> simp [e0, e1])
    refine ⟨(v 0 * w 0 + v 1 * w 1) / (w 0 ^ 2 + w 1 ^ 2), div_pos (by simpa [dt, toV2] using h2) hww, ?_⟩
    have hx : v 0 * w 1 = v 1 * w 0 := by
      have := h1'; unfold cross at this; linarith
    ext i
    fin_cases i
    · simp only [PiLp.smul_apply, smul_eq_mul, Fin.zero_eta]
      rw [div_mul_eq_mul_div, eq_div_iff hww.ne']
      linear_combination (w 1) * hx
    · simp only [PiLp.smul_apply, smul_eq_mul, Fin.mk_one]
      rw [div_mul_eq_mul_div, eq_div_iff hww.ne']
      linear_combination (-(w 0)) * hx
  have sidey : 0 < -1 * cross w ((D.tile y.1).pts mpy - Q) := by
    have h : cross w ((D.tile y.1).pts mpy - Q) = - crs (F.p y) (F.q y) := by
      rw [← hpy, ← hwq, crs_toV2]; unfold cross; ring
    rw [h]; linarith
  have sidez : 0 < 1 * cross w ((D.tile z.1).pts mqz - Q) := by
    have h : crs (F.p z) (F.q z) = lz * cross w ((D.tile z.1).pts mqz - Q) := by
      rw [← hpz, ← hqz, crs_toV2, hzw]
      simp only [cross, PiLp.smul_apply, smul_eq_mul]; ring
    rw [h] at hposz
    rw [one_mul]
    exact pos_of_mul_pos_right hposz hlz.le
  have hyz : y.1 ≠ z.1 := by
    intro h
    have : y = z := Subtype.ext h
    subst this
    obtain ⟨h1, -⟩ := hPar
    have e : crs (F.p y) (F.q y) = 0 := h1
    linarith
  refine ⟨w, hwpos, y.1, z.1, hyz, dist ((D.tile y.1).pts mqy) Q, dist ((D.tile z.1).pts mpz) Q,
    ⟨ky, mqy, mpy, y2, y1, y3, hky, ⟨1, one_pos, by rw [one_smul]; exact hw.symm⟩, rfl, sidey⟩,
    ⟨kz, mpz, mqz, z1, z2, z3.symm, hkz, ⟨lz, hlz, hzw⟩, rfl, sidez⟩, ?_⟩
  have conv : ∀ d : ℝ, 0 ≤ d → ∀ n : ℝ, n = d ^ 2 → (n = c ^ 2 ↔ d = c) := by
    intro d hd n hn
    rw [hn]
    exact sq_eq_sq₀ hd hc0
  have cy := conv _ dist_nonneg _ hnqy
  have cz := conv _ dist_nonneg _ hnpz
  rcases hmis with ⟨m1, m2⟩ | ⟨m1, m2⟩
  · exact Or.inl ⟨cy.mp m1, fun h => m2 (cz.mpr h)⟩
  · exact Or.inr ⟨fun h => m1 (cy.mpr h), cz.mp m2⟩

/-- At a point in the relative interior of a side of the target, the external sectors of a `Unit` fan have width `pi`. -/
theorem side_ext_width (D : Dissection N) {V : Plane} (F : ExtFan D V Unit) (m : Fin 3)
    (h0 : D.target.basis.coord m V = 0) (hpos : ∀ j, j ≠ m → 0 < D.target.basis.coord j V) :
    ∀ j : Unit, Real.pi ≤ wd (F.pe j) (F.qe j) := by
  intro j
  have h1 : ∑ s, wd (F.p s) (F.q s) = Real.pi := by
    rw [tiles_angle_sum D V F.p F.q F.hwd, D.sum_localAngle_eq V]
    exact localAngle_of_edge_coords D.target m V h0 hpos
  have h2 := F.hsum
  rw [h1, Fintype.sum_unique] at h2
  have : j = default := Subsingleton.elim _ _
  rw [this]
  linarith

/-- **Beeson-Zhang Lemma 3.1 at a boundary pi-vertex**: `Q` in the relative interior of side `m` of the target. -/
theorem z_l31_boundary (D : CongruentDissection N) {Q u : Plane} (hu : u ≠ 0) (m : Fin 3)
    (h0 : D.target.basis.coord m Q = 0) (hpos : ∀ j, j ≠ m → 0 < D.target.basis.coord j Q)
    (kR : Fin 3) (hR : mA D kR = 2 * Real.pi / 3) (hirr : ¬ ∃ q : ℚ, mA D (kR + 1) = (q : ℝ) * Real.pi) {c : ℝ}
    (hc : c = dist (D.model.pts (kR + 1)) (D.model.pts (kR + 2))) {s t : Fin N} {e : ℝ} (hs : EdgeAt D s Q u c 1)
    (ht : EdgeAt D t Q (-u) e (-1)) (he : e ≠ c) :
    ∃ w : Plane, 0 < cross u w ∧ ∃ y z : Fin N, y ≠ z ∧ ∃ ey ez : ℝ, EdgeAt D y Q w ey (-1) ∧ EdgeAt D z Q w ez 1 ∧
      ((ey = c ∧ ez ≠ c) ∨ (ey ≠ c ∧ ez = c)) := by
  have hvert : ∃ i k, (D.tile i).pts k = Q := by
    obtain ⟨js, -, -, -, -, -, hsQ, -⟩ := id hs
    exact ⟨s, js, hsQ⟩
  obtain ⟨F⟩ := extFan_side D.toDissection Q m h0 hpos hvert
  exact z_l31_of_fan D hu F (side_ext_width D.toDissection F m h0 hpos) kR hR hirr hc hs ht he

end Erdos634.Draft.Wk86G

#print axioms Erdos634.Draft.Wk86G.z_l31_boundary
