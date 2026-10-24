import Erdos634.Draft.BeesonFan7Neighbor

/-!
# SpokeLabels, part 7: the tile edges on each spoke of a vertex fan, and the angle between two spokes

NOTE, UNAUDITED.  Credit: Michael Beeson (arXiv 1206.1974 v7), Beeson-Rosu, Zhang, Laczkovich, Paliy.
Formalization debt, not progress on the /goal outcomes.

For the uniform fan `F : ExtFan D V κ` (interior: `κ = Empty`; side: `Unit`; corner: `Bool`; `extFan_exists`):

* `tile_sector_edges`: a tile `x` of the fan that has `V` as a vertex `pts k` has its two fan rays `F.p x`, `F.q x` equal to the vectors to its other two
  vertices `pts mp`, `pts mq` (distinct), and `nsq` of the rays is the squared edge length.  This is the LABEL of the two spokes of the tile: the
  edge (tile index, endpoint index, length) lying on each.
* `consecutive_edges`: consecutive tiles of the fan with `V` as a vertex: the `q`-edge of the first and the `p`-edge of the second lie on one ray from
  `V`, `W_y - V = c (W_x - V)`, `c > 0` (nested initial segments; `c = 1` iff same endpoint).
* `fan_angle_chain` (mod `2 pi`, `Real.Angle`) and `fan_angle_sum` (real, when the partial sum is `<= pi`): the oriented angle from the first ray of the
  sector at position `n` to the second ray at position `n+k` is the sum of the corner angles of the `k+1` sectors in between.
* `fan_tiles_angle`: for tiles, the sum of the local angles of the tiles between two spokes.
-/

open Erdos634.Geometry Erdos634.CertCoord Erdos634.Draft.LaczFormal.Graph

namespace Erdos634.Draft.BeesonFan

variable {N : ℕ}

theorem wd_par_left {u v x : V2} (h : Par u v) : wd u x = wd v x := by
  obtain ⟨c, hc, hcu⟩ := h.smul
  have : cz u x = (c : ℂ) * cz v x := by
    apply Complex.ext <;> simp only [cz, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im] <;>
      rw [hcu] <;> simp only [dt, crs] <;> ring
  show Complex.arg (cz u x) = Complex.arg (cz v x)
  rw [this]; exact Complex.arg_real_mul _ hc

theorem wd_add_le_pi {p u v : V2} (hp : p ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0) (ha : 0 ≤ wd p u) (hb : 0 ≤ wd u v)
    (hab : wd p u + wd u v ≤ Real.pi) : wd p v = wd p u + wd u v := by
  have hcong := wd_cong hp hu hv
  rw [← Real.Angle.coe_add] at hcong
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp hcong
  have hpi := Real.pi_pos
  have h1 := wd_le_pi p v
  have h2 := Complex.neg_pi_lt_arg (cz p v)
  have h2' : -Real.pi < wd p v := h2
  have hk1 : (k : ℝ) < 1 := by by_contra hh; push_neg at hh; nlinarith
  have hk2 : (-1 : ℝ) < k := by by_contra hh; push_neg at hh; nlinarith
  have hk0 : k = 0 := by
    have a : k < 1 := by exact_mod_cast hk1
    have b : -1 < k := by exact_mod_cast hk2
    omega
  subst hk0
  simp at hk; linarith

section Fan

variable {D : Dissection N} {V : Plane} {κ : Type} [Fintype κ] (F : ExtFan D V κ)

/-- first ray of the sector at position `n` of the cyclic fan -/
def fanP (n : ℕ) : V2 := Sum.elim F.p F.pe (F.e n)
/-- second ray of the sector at position `n` -/
def fanQ (n : ℕ) : V2 := Sum.elim F.q F.qe (F.e n)

theorem fanP_ok (n : ℕ) : SecOK (fanP F n) (fanQ F n) := by
  unfold fanP fanQ
  rcases F.e n with s | j
  · exact F.hok s
  · exact F.hokE j

theorem fanPQ_par (n : ℕ) : Par (fanP F (n + 1)) (fanQ F n) := F.hP n

/-- the angle of a sector -/
noncomputable def fanW (n : ℕ) : ℝ := wd (fanP F n) (fanQ F n)

theorem fanW_pos (n : ℕ) : 0 < fanW F n := wd_pos (fanP_ok F n)

theorem fan_angle_chain (n k : ℕ) :
    ((wd (fanP F n) (fanQ F (n + k)) : ℝ) : Real.Angle) = ((∑ i ∈ Finset.range (k + 1), fanW F (n + i) : ℝ) : Real.Angle) := by
  induction k with
  | zero => simp [fanW]
  | succ k ih =>
    have hP := (fanP_ok F n).ne_p
    have hQ := (fanP_ok F (n + k)).ne_q
    have hQ' := (fanP_ok F (n + (k + 1))).ne_q
    have hc := wd_cong hP hQ hQ'
    have hstep : wd (fanQ F (n + k)) (fanQ F (n + (k + 1))) = fanW F (n + (k + 1)) := by
      unfold fanW
      have := wd_par_left (x := fanQ F (n + (k + 1))) (fanPQ_par F (n + k))
      rw [← add_assoc] at *
      exact this.symm
    rw [hc, ih, hstep, Finset.sum_range_succ (fun i => fanW F (n + i)) (k + 1), Real.Angle.coe_add]

theorem fan_angle_sum (n k : ℕ) (hle : ∑ i ∈ Finset.range (k + 1), fanW F (n + i) ≤ Real.pi) :
    wd (fanP F n) (fanQ F (n + k)) = ∑ i ∈ Finset.range (k + 1), fanW F (n + i) := by
  induction k with
  | zero => simp [fanW]
  | succ k ih =>
    have hle' : ∑ i ∈ Finset.range (k + 1), fanW F (n + i) ≤ Real.pi := by
      rw [Finset.sum_range_succ] at hle
      have := fanW_pos F (n + (k + 1))
      linarith
    have ih' := ih hle'
    have hP := (fanP_ok F n).ne_p
    have hQ := (fanP_ok F (n + k)).ne_q
    have hQ' := (fanP_ok F (n + (k + 1))).ne_q
    have hstep : wd (fanQ F (n + k)) (fanQ F (n + (k + 1))) = fanW F (n + (k + 1)) := by
      unfold fanW
      have := wd_par_left (x := fanQ F (n + (k + 1))) (fanPQ_par F (n + k))
      rw [← add_assoc] at *
      exact this.symm
    have ha : 0 ≤ wd (fanP F n) (fanQ F (n + k)) := by rw [ih']; exact Finset.sum_nonneg (fun i _ => (fanW_pos F _).le)
    have hb : 0 ≤ wd (fanQ F (n + k)) (fanQ F (n + (k + 1))) := by rw [hstep]; exact (fanW_pos F _).le
    rw [Finset.sum_range_succ] at hle ⊢
    have hab : wd (fanP F n) (fanQ F (n + k)) + wd (fanQ F (n + k)) (fanQ F (n + (k + 1))) ≤ Real.pi := by
      rw [ih', hstep]; exact hle
    rw [wd_add_le_pi hP hQ hQ' ha hb hab, ih', hstep]

end Fan

/-- **Labels of the two spokes of a tile that has `V` as a vertex.** -/
theorem tile_sector_edges {κ : Type} [Fintype κ] (F : ExtFan D V κ) (x : AtV D V) (hv : ∃ k, (D.tile x.1).pts k = V) :
    ∃ k mp mq : Fin 3, (D.tile x.1).pts k = V ∧ mp ≠ k ∧ mq ≠ k ∧ mp ≠ mq ∧
      toV2 ((D.tile x.1).pts mp - V) = F.p x ∧ toV2 ((D.tile x.1).pts mq - V) = F.q x ∧
      nsq (F.p x) = dist ((D.tile x.1).pts mp) V ^ 2 ∧ nsq (F.q x) = dist ((D.tile x.1).pts mq) V ^ 2 := by
  obtain ⟨k0, hk0⟩ := hv
  rcases F.hspec x with ⟨k', hk', hh⟩ | ⟨hn, -⟩
  · have hd : ∀ m : Fin 3, nsq (toV2 ((D.tile x.1).pts m - V)) = dist ((D.tile x.1).pts m) V ^ 2 := by
      intro m; rw [nsq_toV2, dist_eq_norm]
    rcases hh with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine ⟨k', k' + 1, k' + 2, hk', fin3_ne_one k', fin3_ne_two k', fin3_add_ne k', h1.symm, h2.symm, ?_, ?_⟩
      · rw [h1]; exact hd _
      · rw [h2]; exact hd _
    · refine ⟨k', k' + 2, k' + 1, hk', fin3_ne_two k', fin3_ne_one k', (fin3_add_ne k').symm, h1.symm, h2.symm, ?_, ?_⟩
      · rw [h1]; exact hd _
      · rw [h2]; exact hd _
  · exact absurd hk0 (hn k0)

/-- **Consistency of labels on a common spoke.**  Consecutive tiles of the fan, both with `V` as a vertex: the `q`-edge of the first and the
`p`-edge of the second lie on one ray, `W_y - V = c (W_x - V)`, `c > 0`; `c = 1` iff the two edges have the same endpoint. -/
theorem consecutive_edges {κ : Type} [Fintype κ] (F : ExtFan D V κ) (n : ℕ) (x y : AtV D V)
    (hx : F.e n = Sum.inl x) (hy : F.e (n + 1) = Sum.inl y)
    (hvx : ∃ k, (D.tile x.1).pts k = V) (hvy : ∃ k, (D.tile y.1).pts k = V) :
    ∃ mx my : Fin 3, (D.tile x.1).pts mx ≠ V ∧ (D.tile y.1).pts my ≠ V ∧
      toV2 ((D.tile x.1).pts mx - V) = F.q x ∧ toV2 ((D.tile y.1).pts my - V) = F.p y ∧
      ∃ c : ℝ, 0 < c ∧ (D.tile y.1).pts my - V = c • ((D.tile x.1).pts mx - V) := by
  obtain ⟨kx, mpx, mqx, hkx, hnx1, hnx2, -, -, hqx, -, -⟩ := tile_sector_edges F x hvx
  obtain ⟨ky, mpy, mqy, hky, hny1, hny2, -, hpy, -, -, -⟩ := tile_sector_edges F y hvy
  have hP := F.hP n
  rw [hx, hy] at hP
  simp only [Sum.elim_inl] at hP
  rw [← hqx, ← hpy] at hP
  obtain ⟨c, hc, hcu⟩ := hP.smul
  have hne : ∀ (T : Tri) (k m : Fin 3), T.pts k = V → m ≠ k → T.pts m ≠ V := by
    intro T k m hk hm h
    exact hm (T.indep.injective (h.trans hk.symm))
  refine ⟨mqx, mpy, hne _ kx mqx hkx hnx2, hne _ ky mpy hky hny1, hqx, hpy, c, hc, plane_eq_smul hcu⟩

/-- **The angle between two spokes is the sum of the corner angles of the tiles between them (mod `2 pi`).** -/
theorem fan_tiles_angle {κ : Type} [Fintype κ] (F : ExtFan D V κ) (n k : ℕ) (s : ℕ → AtV D V)
    (hs : ∀ i, i ≤ k → F.e (n + i) = Sum.inl (s i)) :
    ((wd (fanP F n) (fanQ F (n + k)) : ℝ) : Real.Angle) =
      ((∑ i ∈ Finset.range (k + 1), (D.tile (s i).1).localAngle V : ℝ) : Real.Angle) := by
  rw [fan_angle_chain]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  unfold fanW fanP fanQ
  rw [hs i hi']
  simp only [Sum.elim_inl]
  exact F.hwd (s i)

end Erdos634.Draft.BeesonFan

#print axioms Erdos634.Draft.BeesonFan.fan_angle_chain
#print axioms Erdos634.Draft.BeesonFan.fan_angle_sum
#print axioms Erdos634.Draft.BeesonFan.tile_sector_edges
#print axioms Erdos634.Draft.BeesonFan.consecutive_edges
#print axioms Erdos634.Draft.BeesonFan.fan_tiles_angle
