import Mathlib
import Erdos634.Draft.BeesonRF25A
import Erdos634.Draft.BeesonL71H
import Erdos634.Draft.BeesonFan7Labels
import Erdos634.R143TilingBridge

/-!
# Wk84Z31: Beeson-Zhang Lemma 3.1 in geometric form at an INTERIOR pi-vertex of a real `CongruentDissection` (2026-11-28)

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.
Credit: Michael Beeson and Yan X Zhang (arXiv 2604.01314v1, Lemma 3.1, Table 2), Beeson (1206.1974 v7, Lemma 12.2), Beeson-Rosu,
Zhang, Laczkovich.  Rows: Z-L3.1 (map v46 PARTIAL), I-L12.2 (PARTIAL, "fan level").

Printed Lemma 3.1: `PQR` an (internal or boundary) segment, `Q` a pi-vertex, `PQ` a `c` edge of some tile, `QR` an `a` or `b` edge of
some tile: there is a `c/a` or `c/b` segment emanating from `Q`.

Lean form (`z_l31_interior`).  `u` is the direction of `QP`.  Tile `s` has a vertex at `Q`, an edge from `Q` along `u` of length `c`, and its
third vertex on the side `cross u (.) > 0`; tile `t` has a vertex at `Q`, an edge from `Q` along `-u` (towards `R`) of length `<> c`, third
vertex on the SAME side.  Conclusion: a direction `w` strictly on that side (so not along `QP` or `QR`) and two tiles `y`, `z` with vertex
`Q`, each with an edge from `Q` along `w`, exactly one of the two edges of length `c`, the tiles on OPPOSITE sides of `w`.  The shorter of
the two edges is the printed `c/a` or `c/b` segment.
NOT covered (named): `Q` on the boundary of the target (needs the half fan inside an `ExtFan D Q Unit`; `BeesonRF25.lemma122_fan_v`
takes `Empty`), and polygon targets other than triangles.  The pi-vertex condition is automatic from the two tiles (their edges along
`u` and `-u` on one side bound a half disc) and `Q` interior.
-/

open Erdos634.Geometry Erdos634.BeesonMap22a Erdos634.CertCoord Erdos634.Draft.LaczFormal.Graph Erdos634.Draft.BeesonFan
  Erdos634.BeesonL71 Erdos634.Draft.BeesonL71 Erdos634.Draft.BeesonL84

namespace Erdos634.Draft.Wk84Z31

variable {N : ℕ}

/-- Tile `i` has a vertex at `Q`, an edge from `Q` of length `len` along the positive direction `u`, and its third vertex on the side
`sgn * cross u (. - Q) > 0`. -/
def EdgeAt (D : CongruentDissection N) (i : Fin N) (Q : Plane) (u : Plane) (len sgn : ℝ) : Prop :=
  ∃ j j' m : Fin 3, j' ≠ j ∧ m ≠ j ∧ m ≠ j' ∧ (D.tile i).pts j = Q ∧ (∃ l : ℝ, 0 < l ∧ (D.tile i).pts j' - Q = l • u) ∧
    dist ((D.tile i).pts j') Q = len ∧ 0 < sgn * cross u ((D.tile i).pts m - Q)

theorem par_of_smul {u v : Plane} (hu : u ≠ 0) {l : ℝ} (hl : 0 < l) (h : v = l • u) : Par (toV2 v) (toV2 u) := by
  subst h
  have hp : 0 < nsq (toV2 u) := nsq_pos (fun e => hu (by
    have e0 : u 0 = 0 := by simpa [toV2] using congrArg Prod.fst e
    have e1 : u 1 = 0 := by simpa [toV2] using congrArg Prod.snd e
    ext i; fin_cases i <;> simp [e0, e1]))
  refine ⟨?_, ?_⟩
  · simp only [crs, toV2, PiLp.smul_apply, smul_eq_mul]; ring
  · have : dt (toV2 (l • u)) (toV2 u) = l * nsq (toV2 u) := by
      simp only [dt, nsq, toV2, PiLp.smul_apply, smul_eq_mul]; ring
    rw [this]; exact mul_pos hl hp

/-- The vertex facts of a fan tile: its two spokes are its two edge vectors at `V`, with `crs p q > 0`. -/
theorem spoke_data (D : CongruentDissection N) {V : Plane} {κ : Type} [Fintype κ] (F : ExtFan D.toDissection V κ)
    (x : AtV D.toDissection V) (hv : ∃ k, (D.tile x.1).pts k = V) :
    ∃ k mp mq : Fin 3, (D.tile x.1).pts k = V ∧ mp ≠ k ∧ mq ≠ k ∧ mp ≠ mq ∧
      toV2 ((D.tile x.1).pts mp - V) = F.p x ∧ toV2 ((D.tile x.1).pts mq - V) = F.q x ∧
      nsq (F.p x) = dist ((D.tile x.1).pts mp) V ^ 2 ∧ nsq (F.q x) = dist ((D.tile x.1).pts mq) V ^ 2 ∧
      0 < crs (F.p x) (F.q x) := by
  obtain ⟨k, mp, mq, hk, h1, h2, h3, hp, hq, hnp, hnq⟩ := tile_sector_edges F x hv
  refine ⟨k, mp, mq, hk, h1, h2, h3, hp, hq, hnp, hnq, ?_⟩
  have h0 := crs_nonneg_of_secOK (F.hok x)
  refine lt_of_le_of_ne h0 (Ne.symm ?_)
  intro h
  have hcr : cross ((D.tile x.1).pts mp - V) ((D.tile x.1).pts mq - V) = 0 := by
    rw [← crs_toV2, hp, hq]; exact h
  have key : ∀ T : Tri, ∀ a b c : Fin 3, a ≠ c → b ≠ c → a ≠ b → cross (T.pts a - T.pts c) (T.pts b - T.pts c) ≠ 0 := by
    intro T a b c hac hbc hab
    have hd : cross (T.pts (c + 1) - T.pts c) (T.pts (c + 2) - T.pts c) ≠ 0 := by
      have := T.det_ne_zero
      rw [← T.cross_edgeVec c] at this
      exact this
    have h3 : ∀ a b c : Fin 3, a ≠ c → b ≠ c → a ≠ b → (a = c + 1 ∧ b = c + 2) ∨ (a = c + 2 ∧ b = c + 1) := by decide
    rcases h3 a b c hac hbc hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hd
    · intro h
      apply hd
      have e : cross (T.pts (c + 1) - T.pts c) (T.pts (c + 2) - T.pts c) =
          - cross (T.pts (c + 2) - T.pts c) (T.pts (c + 1) - T.pts c) := by unfold cross; ring
      rw [e, h, neg_zero]
  have := key (D.tile x.1) mp mq k h1 h2 h3
  rw [hk] at this
  exact this hcr

set_option maxHeartbeats 1600000 in
/-- **Beeson-Zhang Lemma 3.1 at an interior pi-vertex** (see the header for the reading). -/
theorem z_l31_interior (D : CongruentDissection N) {Q u : Plane} (hu : u ≠ 0) (hQ : Q ∈ interior D.target.carrier)
    (kR : Fin 3) (hR : mA D kR = 2 * Real.pi / 3) (hirr : ¬ ∃ q : ℚ, mA D (kR + 1) = (q : ℝ) * Real.pi) {c : ℝ}
    (hc : c = dist (D.model.pts (kR + 1)) (D.model.pts (kR + 2))) {s t : Fin N} {e : ℝ} (hs : EdgeAt D s Q u c 1)
    (ht : EdgeAt D t Q (-u) e (-1)) (he : e ≠ c) :
    ∃ w : Plane, 0 < cross u w ∧ ∃ y z : Fin N, y ≠ z ∧ ∃ ey ez : ℝ, EdgeAt D y Q w ey (-1) ∧ EdgeAt D z Q w ez 1 ∧
      ((ey = c ∧ ez ≠ c) ∨ (ey ≠ c ∧ ez = c)) := by
  obtain ⟨js, js', ms, a1, a2, a3, hsQ, ⟨ls, hls, hsu⟩, hsd, hsS⟩ := hs
  obtain ⟨jt, jt', mt, b1, b2, b3, htQ, ⟨lt', hlt, htu⟩, htd, htS⟩ := ht
  have hc0 : 0 ≤ c := by rw [hc]; exact dist_nonneg
  have he0 : 0 ≤ e := by rw [← htd]; exact dist_nonneg
  have hvert : ∃ i k, (D.tile i).pts k = Q := ⟨s, js, hsQ⟩
  obtain ⟨F⟩ := extFan_interior D.toDissection Q hvert hQ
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
    Erdos634.Draft.BeesonRF25.lemma122_fan_v D F kR hR hirr hc S T ks.1 hqT ⟨js, hsQ⟩ (Or.inr ⟨ns, nt⟩)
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
  -- z's p edge is a positive multiple of w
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
  -- sides of the two tiles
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

end Erdos634.Draft.Wk84Z31

#print axioms Erdos634.Draft.Wk84Z31.z_l31_interior
