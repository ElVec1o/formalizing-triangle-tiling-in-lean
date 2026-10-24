import Erdos634.Draft.BeesonL71O
import Erdos634.Draft.BeesonL76A

/-!
# Beeson 1206.1974 v7, Lemma 12.2 (gamma = 2 pi / 3, fan level): a c/a or c/b ray at Q

NOTE, UNAUDITED.  Credit: Michael Beeson (1206.1974 v7, Section 12, Lemma 12.2; Lemma 7.1 is the model), Beeson-Rosu, Zhang, Laczkovich, Paliy.
Formalization debt, not progress on the /goal outcomes.

Printed Lemma 12.2: ABC isosceles, base angles alpha, tiled by (alpha, beta, gamma), gamma = 2 pi / 3.  Let PQR be an (internal or boundary) segment with only c
edges on one side of PQ, such that the tile on that side supported by QR with a vertex at Q has an a or b edge on QR.  Then there is a c/a or c/b segment emanating from Q.
Printed proof: three tiles at Q (one gamma, one alpha, one beta) or six (all alpha, beta); parity of the c edges in the half-fan.

Formalized at fan level, exactly like `BeesonL71.lemma71_fan_data` (Lemma 7.1): the tiles with a vertex at Q on the chosen side form a half-fan (angle sum pi; end rays
along the line PQR); exactly one end ray carries a c edge of its tile (the printed hypothesis); then two consecutive tiles of the fan have, on their common ray, a c edge
on exactly one side: a c/a or c/b ray emanating from Q.  `vertex_pattern_obt`: a tile with its gamma at Q has two non-c spokes, any other tile exactly one c spoke.
`even_nonright_obt`: with alpha not a rational multiple of pi the numbers of alpha and beta tiles in a half-fan are equal (so 2 or 6 non-gamma tiles), hence even.
`lemma122_fan_data` takes the half-fan data as hypotheses (so it serves boundary and internal Q); `lemma122_fan` is the interior version via `half_fan`.
The geometric passage from the fan ray to Beeson's "left-terminated interior segment" of Def 12.1 is as for Lemma 7.1 (not redone here).
-/

open Erdos634.Geometry Erdos634.BeesonMap22a Erdos634.CertCoord Erdos634.Draft.LaczFormal.Graph Erdos634.Draft.BeesonFan
  Erdos634.BeesonL71

namespace Erdos634.Draft.BeesonL71

variable {N : ℕ}

theorem cos_two_pi_div_three : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
  rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]; norm_num

theorem legs_lt_c_obt (D : CongruentDissection N) (kG : Fin 3) (hG : mA D kG = 2 * Real.pi / 3) :
    dist (D.model.pts kG) (D.model.pts (kG + 1)) < dist (D.model.pts (kG + 1)) (D.model.pts (kG + 2)) ∧
    dist (D.model.pts kG) (D.model.pts (kG + 2)) < dist (D.model.pts (kG + 1)) (D.model.pts (kG + 2)) := by
  have hang : EuclideanGeometry.angle (D.model.pts (kG + 1)) (D.model.pts kG) (D.model.pts (kG + 2)) = 2 * Real.pi / 3 := hG
  have hl := EuclideanGeometry.law_cos (D.model.pts (kG + 1)) (D.model.pts kG) (D.model.pts (kG + 2))
  rw [hang, cos_two_pi_div_three] at hl
  have hinj := D.model.indep.injective
  have h2 : 0 < dist (D.model.pts (kG + 2)) (D.model.pts kG) :=
    dist_pos.mpr fun h => (by decide : ∀ k : Fin 3, k + 2 ≠ k) kG (hinj h)
  have h1 : 0 < dist (D.model.pts (kG + 1)) (D.model.pts kG) :=
    dist_pos.mpr fun h => (by decide : ∀ k : Fin 3, k + 1 ≠ k) kG (hinj h)
  have hc0 := dist_nonneg (x := D.model.pts (kG + 1)) (y := D.model.pts (kG + 2))
  constructor
  · rw [dist_comm (D.model.pts kG)]; nlinarith
  · rw [dist_comm (D.model.pts kG)]; nlinarith

theorem even_nonright_obt (α β : ℝ) (hab : α + β = Real.pi / 3) (hirr : ¬ ∃ q : ℚ, α = (q : ℝ) * Real.pi) (x y r : ℕ)
    (h : (x : ℝ) * α + y * β + r * (2 * Real.pi / 3) = Real.pi) : Even (x + y) := by
  have hpi := Real.pi_pos
  have hxy : x = y := by
    by_contra hne
    apply hirr
    have hne' : ((x : ℝ) - y) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hne)
    refine ⟨((3 : ℚ) - y - 2 * r) / (3 * ((x : ℚ) - y)), ?_⟩
    have hb : β = Real.pi / 3 - α := by linarith
    rw [hb] at h
    push_cast
    rw [div_mul_eq_mul_div, eq_div_iff (by positivity)]
    linarith
  subst hxy
  exact ⟨x, rfl⟩

theorem vertex_pattern_obt (D : CongruentDissection N) {V : Plane} {κ : Type} [Fintype κ] (F : ExtFan D.toDissection V κ)
    (x : AtV D.toDissection V) (hv : ∃ k, (D.tile x.1).pts k = V) (kR : Fin 3) (hR : mA D kR = 2 * Real.pi / 3)
    (g : Fin 3) (hang : (D.tile x.1).localAngle V = mA D g) {c : ℝ}
    (hc : c = dist (D.model.pts (kR + 1)) (D.model.pts (kR + 2))) :
    (g = kR → nsq (F.p x) ≠ c ^ 2 ∧ nsq (F.q x) ≠ c ^ 2) ∧
    (g ≠ kR → (nsq (F.p x) = c ^ 2 ∧ nsq (F.q x) ≠ c ^ 2) ∨ (nsq (F.q x) = c ^ 2 ∧ nsq (F.p x) ≠ c ^ 2)) := by
  have hpi := Real.pi_pos
  obtain ⟨hl1, hl2⟩ := legs_lt_c_obt D kR hR
  rw [← hc] at hl1 hl2
  have hc0 : 0 ≤ c := by rw [hc]; exact dist_nonneg
  have hrot := mA_rot D kR
  have p1 : 0 < mA D (kR + 1) := Erdos634.MarchFlank.cornerAngle_pos D.model (kR + 1)
  have p2 : 0 < mA D (kR + 2) := Erdos634.MarchFlank.cornerAngle_pos D.model (kR + 2)
  have ha1 : mA D (kR + 1) < Real.pi / 3 := by linarith
  have ha2 : mA D (kR + 2) < Real.pi / 3 := by linarith
  have hk3 : ∀ k : Fin 3, k = kR ∨ k = kR + 1 ∨ k = kR + 2 :=
    (by decide : ∀ k kR : Fin 3, k = kR ∨ k = kR + 1 ∨ k = kR + 2) |> fun h k => h k kR
  have hA : ∀ j : Fin 3, (j = kR ∧ mA D j = 2 * Real.pi / 3) ∨ (j ≠ kR ∧ mA D j < Real.pi / 3) := by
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
    · exfalso; linarith
    · exfalso; linarith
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
