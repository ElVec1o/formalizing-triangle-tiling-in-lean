import Erdos634.Draft.BeesonL71N

/-!
# Beeson 1206.1974 v7, Lemma 7.1, the case `alpha = beta` (isosceles right tile)

NOTE, UNAUDITED.  Credit: Michael Beeson (1206.1974 v7, Lemma 7.1), Beeson-Rosu, Zhang, Laczkovich, Paliy.
Formalization debt, not progress on the /goal outcomes.

`BeesonL71N.lemma71_real` assumes `alpha <> beta`.  The printed hypothesis (alpha an odd multiple of beta, `m = 1`) also allows `alpha = beta`,
the isosceles right tile (angles pi/4, pi/4, pi/2).  Here the same conclusion is proved in that case: `vertex_pattern_iso` (a tile at `V` with
local angle `pi/2` has two legs as spokes; one with local angle `pi/4` has exactly one `c` spoke, the hypotenuse), `lemma71_fan_iso`,
`lemma71_real_iso`, and the combined `lemma71_real_all` (no `alpha <> beta` hypothesis; `L71Hyp` is needed only when `alpha <> beta`).
Witness for the hypotheses: `iso_witness` (angle arithmetic: alpha = beta = pi/4 satisfies `L71Hyp` and fills a straight angle with an even number
of non-right tiles).  The `LinkC` non-emptiness on a real tiling remains open (as for `lemma71_real`; BM-D61).
-/

open Erdos634.Geometry Erdos634.BeesonMap22a Erdos634.CertCoord Erdos634.Draft.LaczFormal.Graph Erdos634.Draft.BeesonFan
  Erdos634.BeesonL71

namespace Erdos634.Draft.BeesonL71

variable {N : ℕ}

theorem legs_lt_c (D : CongruentDissection N) (kR : Fin 3) (hR : mA D kR = Real.pi / 2) :
    dist (D.model.pts kR) (D.model.pts (kR + 1)) < dist (D.model.pts (kR + 1)) (D.model.pts (kR + 2)) ∧
    dist (D.model.pts kR) (D.model.pts (kR + 2)) < dist (D.model.pts (kR + 1)) (D.model.pts (kR + 2)) := by
  have hang : EuclideanGeometry.angle (D.model.pts (kR + 1)) (D.model.pts kR) (D.model.pts (kR + 2)) = Real.pi / 2 := hR
  have hp := (EuclideanGeometry.dist_sq_eq_dist_sq_add_dist_sq_iff_angle_eq_pi_div_two _ _ _).mpr hang
  have hinj := D.model.indep.injective
  have h2 : 0 < dist (D.model.pts (kR + 2)) (D.model.pts kR) :=
    dist_pos.mpr fun h => (by decide : ∀ k : Fin 3, k + 2 ≠ k) kR (hinj h)
  have h1 : 0 < dist (D.model.pts (kR + 1)) (D.model.pts kR) :=
    dist_pos.mpr fun h => (by decide : ∀ k : Fin 3, k + 1 ≠ k) kR (hinj h)
  have hc0 := dist_nonneg (x := D.model.pts (kR + 1)) (y := D.model.pts (kR + 2))
  constructor
  · rw [dist_comm (D.model.pts kR)]; nlinarith
  · rw [dist_comm (D.model.pts kR)]; nlinarith

theorem vertex_edges_gen (D : CongruentDissection N) (i : Fin N) (j : Fin 3) :
    ∃ m : Fin 3, (D.tile i).localAngle ((D.tile i).pts j) = mA D m ∧
    ((dist ((D.tile i).pts j) ((D.tile i).pts (j + 1)) = dist (D.model.pts m) (D.model.pts (m + 1)) ∧
      dist ((D.tile i).pts j) ((D.tile i).pts (j + 2)) = dist (D.model.pts m) (D.model.pts (m + 2))) ∨
    (dist ((D.tile i).pts j) ((D.tile i).pts (j + 1)) = dist (D.model.pts m) (D.model.pts (m + 2)) ∧
      dist ((D.tile i).pts j) ((D.tile i).pts (j + 2)) = dist (D.model.pts m) (D.model.pts (m + 1)))) := by
  obtain ⟨σ, hang, hd⟩ := tile_sigma D i
  refine ⟨σ.symm j, ?_, ?_⟩
  · have h3 := hang (σ.symm j)
    rwa [Equiv.apply_symm_apply] at h3
  · set k0 := σ.symm j with hk0
    have hjσ : j = σ k0 := by rw [hk0]; simp
    have h1 : σ (k0 + 1) ≠ j := fun h => fin3_ne_one k0 (σ.injective (h.trans hjσ))
    have h2 : σ (k0 + 2) ≠ j := fun h => fin3_ne_two k0 (σ.injective (h.trans hjσ))
    have h12 : σ (k0 + 1) ≠ σ (k0 + 2) := fun h => fin3_add_ne k0 (σ.injective h)
    rcases fin3_pair _ _ _ h1 h2 h12 with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · left
      rw [← e1, ← e2, hjσ]
      exact ⟨(hd k0 (k0 + 1)).symm, (hd k0 (k0 + 2)).symm⟩
    · right
      rw [← e2, ← e1, hjσ]
      exact ⟨(hd k0 (k0 + 2)).symm, (hd k0 (k0 + 1)).symm⟩

theorem vertex_pattern_iso (D : CongruentDissection N) {V : Plane} {κ : Type} [Fintype κ] (F : ExtFan D.toDissection V κ)
    (x : AtV D.toDissection V) (hv : ∃ k, (D.tile x.1).pts k = V) (kR : Fin 3) (hR : mA D kR = Real.pi / 2)
    (hαβ : mA D (kR + 1) = mA D (kR + 2)) (g : Fin 3) (hang : (D.tile x.1).localAngle V = mA D g) {c : ℝ}
    (hc : c = dist (D.model.pts (kR + 1)) (D.model.pts (kR + 2))) :
    (g = kR → nsq (F.p x) ≠ c ^ 2 ∧ nsq (F.q x) ≠ c ^ 2) ∧
    (g ≠ kR → (nsq (F.p x) = c ^ 2 ∧ nsq (F.q x) ≠ c ^ 2) ∨ (nsq (F.q x) = c ^ 2 ∧ nsq (F.p x) ≠ c ^ 2)) := by
  have hpi := Real.pi_pos
  obtain ⟨hl1, hl2⟩ := legs_lt_c D kR hR
  rw [← hc] at hl1 hl2
  have hc0 : 0 ≤ c := by rw [hc]; exact dist_nonneg
  have hrot := mA_rot D kR
  have ha1 : mA D (kR + 1) = Real.pi / 4 := by linarith
  have ha2 : mA D (kR + 2) = Real.pi / 4 := by linarith
  have hk3 : ∀ k : Fin 3, k = kR ∨ k = kR + 1 ∨ k = kR + 2 :=
    (by decide : ∀ k kR : Fin 3, k = kR ∨ k = kR + 1 ∨ k = kR + 2) |> fun h k => h k kR
  have hA : ∀ j : Fin 3, (j = kR ∧ mA D j = Real.pi / 2) ∨ (j ≠ kR ∧ mA D j = Real.pi / 4) := by
    intro j
    rcases hk3 j with hj | hj | hj
    · left; exact ⟨hj, by rw [hj]; exact hR⟩
    · right; exact ⟨by rw [hj]; exact (by decide : ∀ k : Fin 3, k + 1 ≠ k) kR, by rw [hj]; exact ha1⟩
    · right; exact ⟨by rw [hj]; exact (by decide : ∀ k : Fin 3, k + 2 ≠ k) kR, by rw [hj]; exact ha2⟩
  obtain ⟨k, mp, mq, hk, hmp, hmq, hpq, -, -, hnp, hnq⟩ := tile_sector_edges F x hv
  obtain ⟨m, hmang, hve⟩ := vertex_edges_gen D x.1 k
  have hangm : mA D m = mA D g := by rw [← hmang, hk, hang]
  have hmg : (g = kR ↔ m = kR) := by
    rcases hA m with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hA g with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact ⟨fun _ => h1, fun _ => h3⟩
    · exfalso; rw [h2, h4] at hangm; linarith
    · exfalso; rw [h2, h4] at hangm; linarith
    · exact ⟨fun h => absurd h h3, fun h => absurd h h1⟩
  have hsq : ∀ d : ℝ, 0 ≤ d → (d ^ 2 = c ^ 2 ↔ d = c) := fun d hd => by
    constructor
    · intro h; nlinarith [sq_nonneg (d - c), sq_nonneg (d + c)]
    · rintro rfl; rfl
  have hlt : ∀ d : ℝ, 0 ≤ d → d < c → d ^ 2 ≠ c ^ 2 := fun d hd h => by
    intro h'; have := (hsq d hd).mp h'; linarith
  have e1 : dist ((D.tile x.1).pts (k + 1)) V = dist ((D.tile x.1).pts k) ((D.tile x.1).pts (k + 1)) := by
    rw [dist_comm]; exact congrArg (fun P => dist P _) hk.symm
  have e2 : dist ((D.tile x.1).pts (k + 2)) V = dist ((D.tile x.1).pts k) ((D.tile x.1).pts (k + 2)) := by
    rw [dist_comm]; exact congrArg (fun P => dist P _) hk.symm
  have hmq' : (mp = k + 1 ∧ mq = k + 2) ∨ (mp = k + 2 ∧ mq = k + 1) := fin3_pair _ _ _ hmp hmq hpq
  -- the two model distances at m
  have P : (m = kR → dist (D.model.pts m) (D.model.pts (m + 1)) < c ∧ dist (D.model.pts m) (D.model.pts (m + 2)) < c) ∧
      (m ≠ kR → (dist (D.model.pts m) (D.model.pts (m + 1)) = c ∧ dist (D.model.pts m) (D.model.pts (m + 2)) < c) ∨
        (dist (D.model.pts m) (D.model.pts (m + 2)) = c ∧ dist (D.model.pts m) (D.model.pts (m + 1)) < c)) := by
    have f1 : ∀ k : Fin 3, k + 1 + 1 = k + 2 := by decide
    have f2 : ∀ k : Fin 3, k + 1 + 2 = k := by decide
    have f3 : ∀ k : Fin 3, k + 2 + 1 = k := by decide
    have f4 : ∀ k : Fin 3, k + 2 + 2 = k + 1 := by decide
    refine ⟨fun h => ?_, fun h => ?_⟩
    · subst h; exact ⟨hl1, hl2⟩
    · rcases hk3 m with hm | hm | hm
      · exact absurd hm h
      · rw [hm, f1, f2]
        left
        refine ⟨hc.symm, ?_⟩
        rw [dist_comm]; exact hl1
      · rw [hm, f3, f4]
        right
        refine ⟨?_, ?_⟩
        · rw [hc, dist_comm]
        · rw [dist_comm]; exact hl2
  rw [hnp, hnq]
  refine ⟨fun hg => ?_, fun hg => ?_⟩
  · have hm := hmg.mp hg
    obtain ⟨hP1, hP2⟩ := (P.1 hm)
    rcases hmq' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rw [e1, e2] <;> rcases hve with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      rw [h1, h2] <;> exact ⟨hlt _ dist_nonneg (by assumption), hlt _ dist_nonneg (by assumption)⟩
  · have hm : m ≠ kR := fun h => hg (hmg.mpr h)
    have hP := P.2 hm
    have key : ∀ d1 d2 : ℝ, 0 ≤ d1 → 0 ≤ d2 → ((d1 = c ∧ d2 < c) ∨ (d2 = c ∧ d1 < c)) →
        (d1 ^ 2 = c ^ 2 ∧ d2 ^ 2 ≠ c ^ 2) ∨ (d2 ^ 2 = c ^ 2 ∧ d1 ^ 2 ≠ c ^ 2) := by
      intro d1 d2 h1 h2 h
      rcases h with ⟨a, b⟩ | ⟨a, b⟩
      · left; exact ⟨by rw [a], hlt _ h2 b⟩
      · right; exact ⟨by rw [a], hlt _ h1 b⟩
    have hP' : (dist (D.model.pts m) (D.model.pts (m + 2)) = c ∧ dist (D.model.pts m) (D.model.pts (m + 1)) < c) ∨
        (dist (D.model.pts m) (D.model.pts (m + 1)) = c ∧ dist (D.model.pts m) (D.model.pts (m + 2)) < c) := hP.symm
    rcases hmq' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rw [e1, e2] <;> rcases hve with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
    · exact key _ _ dist_nonneg dist_nonneg hP
    · exact key _ _ dist_nonneg dist_nonneg hP'
    · exact key _ _ dist_nonneg dist_nonneg hP'
    · exact key _ _ dist_nonneg dist_nonneg hP

open scoped Classical in
theorem lemma71_fan_iso (D : CongruentDissection N) {V : Plane} (F : ExtFan D.toDissection V Empty) (kR : Fin 3)
    (hR : mA D kR = Real.pi / 2) (hαβ : mA D (kR + 1) = mA D (kR + 2)) {c : ℝ}
    (hc : c = dist (D.model.pts (kR + 1)) (D.model.pts (kR + 2)))
    (s t : AtV D.toDissection V) {u : V2} (hs : Par (F.p s) u) (ht : Par (F.q t) (-u.1, -u.2))
    (hvs : ∃ k, (D.tile s.1).pts k = V)
    (hend : (nsq (F.p s) ≠ c ^ 2 ∧ nsq (F.q t) = c ^ 2) ∨ (nsq (F.p s) = c ^ 2 ∧ nsq (F.q t) ≠ c ^ 2)) :
    ∃ a r j : ℕ, j < r ∧ ∃ y z : AtV D.toDissection V, F.e (a + j) = Sum.inl y ∧ F.e (a + j + 1) = Sum.inl z ∧
      ((nsq (F.q y) = c ^ 2 ∧ nsq (F.p z) ≠ c ^ 2) ∨ (nsq (F.q y) ≠ c ^ 2 ∧ nsq (F.p z) = c ^ 2)) := by
  obtain ⟨a, r, hea, her, hrC, hsum⟩ := half_fan D.toDissection F s t hs ht
  -- the tile at position a + i
  have hxs : ∀ i, ∃ y : AtV D.toDissection V, F.e (a + i) = Sum.inl y := by
    intro i
    rcases h : F.e (a + i) with y | e
    · exact ⟨y, rfl⟩
    · exact e.elim
  choose xs hxs using hxs
  have hxs0 : xs 0 = s := by
    have := hxs 0
    rw [add_zero, hea] at this
    exact (Sum.inl.inj this).symm
  have hxsr : xs r = t := by
    have := hxs r
    rw [her] at this
    exact (Sum.inl.inj this).symm
  have hw : ∀ i, fanW F (a + i) = (D.tile (xs i).1).localAngle V := by
    intro i
    unfold fanW fanP fanQ
    rw [hxs i]
    exact F.hwd (xs i)
  have hwpos : ∀ i, 0 < fanW F (a + i) := fun i => fanW_pos F _
  have hwle : ∀ i, fanW F (a + i) ≤ Real.pi := fun i => wd_le_pi _ _
  -- r >= 1 and every angle < pi
  obtain ⟨k0, hk0⟩ := hvs
  have hs_lt : (D.tile s.1).localAngle V < Real.pi := by
    have := vertex_angle_lt D s.1 k0
    rwa [hk0] at this
  have hr1 : 1 ≤ r := by
    by_contra h
    have h0 : r = 0 := by omega
    subst h0
    have h0' : fanW F (a + 0) = Real.pi := by simpa using hsum
    rw [hw 0, hxs0] at h0'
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
  -- classification of the tiles
  have hcls : ∀ i, ∃ g : Fin 3, i ≤ r → (∃ k, (D.tile (xs i).1).pts k = V) ∧ (D.tile (xs i).1).localAngle V = mA D g := by
    intro i
    by_cases hi : i ≤ r
    · obtain ⟨hv, g, hg⟩ := tile_class D (xs i).1 V (by rw [← hw i]; exact hwpos i) (by rw [← hw i]; exact hlt i hi)
      exact ⟨g, fun _ => ⟨hv, hg⟩⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose g hg using hcls
  -- parity of the number of non-right tiles
  have hab : mA D (kR + 1) + mA D (kR + 2) = Real.pi / 2 := by
    have := mA_rot D kR; linarith
  have hS : ∀ i ∈ Finset.range (r + 1), i ≤ r := fun i hi => Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  obtain ⟨x, y, z, hsumx, hcount⟩ := counts (Finset.range (r + 1)) g kR (fun i => fanW F (a + i))
    (mA D (kR + 1)) (mA D (kR + 2)) (Real.pi / 2)
    (fun i hi h => by simp only; rw [hw i, (hg i (hS i hi)).2, h])
    (fun i hi h => by simp only; rw [hw i, (hg i (hS i hi)).2, h])
    (fun i hi h => by simp only; rw [hw i, (hg i (hS i hi)).2, h, hR])
  have hH : L71Hyp (mA D (kR + 1)) (mA D (kR + 2)) := Or.inr ⟨1, ⟨0, rfl⟩, by rw [hαβ]; push_cast; ring⟩
  have hev := even_nonright (mA D (kR + 1)) (mA D (kR + 2)) hab hH x y z (by rw [← hsumx]; exact hsum)
  -- the spoke pattern
  set nr : ℕ → Bool := fun i => decide (g i ≠ kR) with hnr
  set cp : ℕ → Bool := fun i => decide (nsq (F.p (xs i)) = c ^ 2) with hcp
  set cq : ℕ → Bool := fun i => decide (nsq (F.q (xs i)) = c ^ 2) with hcq
  have hpat : ∀ i, i ≤ r → (g i = kR → nsq (F.p (xs i)) ≠ c ^ 2 ∧ nsq (F.q (xs i)) ≠ c ^ 2) ∧
      (g i ≠ kR → (nsq (F.p (xs i)) = c ^ 2 ∧ nsq (F.q (xs i)) ≠ c ^ 2) ∨ (nsq (F.q (xs i)) = c ^ 2 ∧ nsq (F.p (xs i)) ≠ c ^ 2)) :=
    fun i hi => vertex_pattern_iso D F (xs i) (hg i hi).1 kR hR hαβ (g i) (hg i hi).2 hc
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
  refine ⟨a, r, j, hj, xs j, xs (j + 1), hxs j, by rw [add_assoc]; exact hxs (j + 1), ?_⟩
  by_cases h1 : nsq (F.q (xs j)) = c ^ 2 <;> by_cases h2 : nsq (F.p (xs (j + 1))) = c ^ 2 <;>
    simp [hcp, hcq, h1, h2] at hne ⊢


open scoped Classical in
theorem lemma71_real_iso (D : CongruentDissection N) (kR : Fin 3) (hR : mA D kR = Real.pi / 2)
    (hαβ : mA D (kR + 1) = mA D (kR + 2)) {c : ℝ}
    (hc : c = dist (D.model.pts (kR + 1)) (D.model.pts (kR + 2))) {X Y : Plane} (hL : LinkC D.toDissection c X Y) :
    ∃ F : ExtFan D.toDissection Y Empty, ∃ y z : AtV D.toDissection Y, Par (F.p z) (F.q y) ∧
      ((nsq (F.q y) = c ^ 2 ∧ nsq (F.p z) ≠ c ^ 2) ∨ (nsq (F.q y) ≠ c ^ 2 ∧ nsq (F.p z) = c ^ 2)) := by
  obtain ⟨⟨hXY, -, -, -, hopen⟩, -, σ, -, ⟨iΔ, mΔ, hSΔ, hOΔ, hendΔ⟩, hall, -, -, ⟨iE, mE, hOE, hnotc, hex⟩, -⟩ := hL
  have hc0 : 0 ≤ c := by rw [hc]; exact dist_nonneg
  -- Y is a vertex, and an interior point of the target
  have hvertE : ∃ k, (D.tile iE).pts k = Y := by
    rcases hex with ⟨h, -⟩ | ⟨h, -⟩
    · exact ⟨_, h⟩
    · exact ⟨_, h⟩
  have hvertΔ : ∃ k, (D.tile iΔ).pts k = Y := by
    rcases hendΔ with h | h
    · exact ⟨_, h⟩
    · exact ⟨_, h⟩
  have hintY : Y ∈ interior D.target.carrier := by
    rcases hex with ⟨-, t, ht, hW⟩ | ⟨-, t, ht, hW⟩
    · refine interior_of_link hXY hopen ht (W := (D.tile iE).pts (mE + 2)) hW ?_
      rw [← D.covers]
      exact Set.mem_iUnion.mpr ⟨iE, subset_convexHull ℝ _ ⟨_, rfl⟩⟩
    · refine interior_of_link hXY hopen ht (W := (D.tile iE).pts (mE + 1)) hW ?_
      rw [← D.covers]
      exact Set.mem_iUnion.mpr ⟨iE, subset_convexHull ℝ _ ⟨_, rfl⟩⟩
  have hvert : ∃ i k, (D.tile i).pts k = Y := by
    obtain ⟨k, hk⟩ := hvertΔ; exact ⟨iΔ, k, hk⟩
  obtain ⟨F⟩ := extFan_interior D.toDissection Y hvert hintY
  have memE : Y ∈ (D.tile iE).carrier := by
    obtain ⟨k, hk⟩ := hvertE; rw [← hk]; exact subset_convexHull ℝ _ ⟨k, rfl⟩
  have memΔ : Y ∈ (D.tile iΔ).carrier := by
    obtain ⟨k, hk⟩ := hvertΔ; rw [← hk]; exact subset_convexHull ℝ _ ⟨k, rfl⟩
  set sE : AtV D.toDissection Y := ⟨iE, memE⟩ with hsE
  set sΔ : AtV D.toDissection Y := ⟨iΔ, memΔ⟩ with hsΔ
  have hXY' : X ≠ Y := hXY
  -- c-ness of the two end edges
  have hcΔ : dist ((D.tile iΔ).pts (mΔ + 1)) ((D.tile iΔ).pts (mΔ + 2)) = c := hall iΔ mΔ hSΔ hOΔ
  have hncE : dist ((D.tile iE).pts (mE + 1)) ((D.tile iE).pts (mE + 2)) ≠ c := hnotc
  have hsqne : dist ((D.tile iE).pts (mE + 1)) ((D.tile iE).pts (mE + 2)) ^ 2 ≠ c ^ 2 := by
    have hd0 : 0 ≤ dist ((D.tile iE).pts (mE + 1)) ((D.tile iE).pts (mE + 2)) := dist_nonneg
    generalize dist ((D.tile iE).pts (mE + 1)) ((D.tile iE).pts (mE + 2)) = d at hncE hd0 ⊢
    intro h
    rcases lt_or_gt_of_ne hncE with h' | h' <;> nlinarith
  have hsΔend := supp_end D.toDissection F sΔ hXY' mΔ hSΔ hendΔ hvertΔ σ hOΔ
  have hsEend := ext_end D.toDissection F sE hXY' mE hvertE σ hOE hex
  have hnegXY : (-(toV2 (Y - X)).1, -(toV2 (Y - X)).2) = toV2 (X - Y) := by simp [toV2]
  have hnegYX : (-(toV2 (X - Y)).1, -(toV2 (X - Y)).2) = toV2 (Y - X) := by simp [toV2]
  cases σ
  · -- Side false: s = tile on XY (p-spoke along X - Y), t = extension tile (q-spoke along Y - X)
    obtain ⟨hP, hnP⟩ := hsΔend.2 rfl
    obtain ⟨hQ, hnQ⟩ := hsEend.2 rfl
    have key := lemma71_fan_iso D F kR hR hαβ hc sΔ sE (u := toV2 (X - Y)) hP (by rw [hnegYX]; exact hQ) hvertΔ
      (Or.inr ⟨by rw [hnP, hcΔ], by rw [hnQ]; exact hsqne⟩)
    obtain ⟨a, r, j, hj, y, z, hy, hz, hres⟩ := key
    refine ⟨F, y, z, ?_, hres⟩
    have := F.hP (a + j)
    rw [hy, hz] at this
    exact this
  · obtain ⟨hP, hnP⟩ := hsEend.1 rfl
    obtain ⟨hQ, hnQ⟩ := hsΔend.1 rfl
    have key := lemma71_fan_iso D F kR hR hαβ hc sE sΔ (u := toV2 (Y - X)) hP (by rw [hnegXY]; exact hQ) hvertE
      (Or.inl ⟨by rw [hnP]; exact hsqne, by rw [hnQ, hcΔ]⟩)
    obtain ⟨a, r, j, hj, y, z, hy, hz, hres⟩ := key
    refine ⟨F, y, z, ?_, hres⟩
    have := F.hP (a + j)
    rw [hy, hz] at this
    exact this


open scoped Classical in
/-- **Lemma 7.1 for every right tile with the printed hypothesis** (both `alpha <> beta` and `alpha = beta`). -/
theorem lemma71_real_all (D : CongruentDissection N) (kR : Fin 3) (hR : mA D kR = Real.pi / 2)
    (hH : L71Hyp (mA D (kR + 1)) (mA D (kR + 2))) {c : ℝ}
    (hc : c = dist (D.model.pts (kR + 1)) (D.model.pts (kR + 2))) {X Y : Plane} (hL : LinkC D.toDissection c X Y) :
    ∃ F : ExtFan D.toDissection Y Empty, ∃ y z : AtV D.toDissection Y, Par (F.p z) (F.q y) ∧
      ((nsq (F.q y) = c ^ 2 ∧ nsq (F.p z) ≠ c ^ 2) ∨ (nsq (F.q y) ≠ c ^ 2 ∧ nsq (F.p z) = c ^ 2)) := by
  by_cases h : mA D (kR + 1) = mA D (kR + 2)
  · exact lemma71_real_iso D kR hR h hc hL
  · exact lemma71_real D kR hR h hH hc hL

/-- Witness for the new hypothesis: alpha = beta = pi/4 satisfies `L71Hyp`, `alpha + beta = pi/2`, and 4 non-right tiles (even) fill a straight angle. -/
theorem iso_witness : L71Hyp (Real.pi / 4) (Real.pi / 4) ∧ Real.pi / 4 + Real.pi / 4 = Real.pi / 2 ∧
    ((4 : ℕ) : ℝ) * (Real.pi / 4) + ((0 : ℕ) : ℝ) * (Real.pi / 4) + ((0 : ℕ) : ℝ) * (Real.pi / 2) = Real.pi ∧ Even (4 + 0) := by
  refine ⟨Or.inr ⟨1, ⟨0, rfl⟩, by push_cast; ring⟩, by ring, by push_cast; ring, ⟨2, rfl⟩⟩

end Erdos634.Draft.BeesonL71

#print axioms Erdos634.Draft.BeesonL71.vertex_pattern_iso
#print axioms Erdos634.Draft.BeesonL71.lemma71_real_all
#print axioms Erdos634.Draft.BeesonL71.iso_witness
