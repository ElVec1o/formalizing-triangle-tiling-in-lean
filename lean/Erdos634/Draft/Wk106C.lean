import Erdos634.Draft.LaczFormalRGBal
import Erdos634.Draft.Wk106B

/-!
# Wk106C: the turn of `Gamma_a` at a head when `gamma = pi/2`

Step B1.  Laczkovich, DCG 48 (2012), Sect. 4 and Lemma 9.1.  For two consecutive edges `X -> H -> H'` of `Gamma_a` in a tiling with
`gamma = pi/2` and regular corner counts: the new direction lies strictly on the side of the old `a`-run, and the signed turning angle
is `sg * (e * alpha + q * pi/2)`, where `sg = ±1` is the side of the old run, `q = 0` if the run stays on the same side and `1`
if it changes, and `e` is the number of `alpha` corners minus the number of `beta` corners of a set `A` of tiles with a vertex at
`H`: those lying between the old direction and the new one.

Formalization debt only.  NOTE, UNAUDITED.
-/

open scoped Classical
open Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal.RG
open Erdos634.Draft.LaczFormal.Graph (V2 crs dt nsq neg2 Par SecOK inInt inCone toV2 TriStep armP armQ NotComb wd RunEnd LocalCone
  SectorSpec spec_corner_data crs_pos_of_corner parm_eq qarm_eq par_neg par_neg_arm par_arm_neg neg2_neg2 start_inj end_inj'
  nsq_toV2_sub armPQ_ne armP_ne armQ_ne wd_pos wd_straight slen_pos triStep_start triStep_end)
open Complex

namespace Erdos634.Draft.LaczFormal.Wk106

variable {N : ℕ}

/-! ## directions as complex numbers -/

/-- A planar vector as a complex number. -/
def cz (v : V2) : ℂ := ⟨v.1, v.2⟩

/-- Its direction. -/
noncomputable def U (v : V2) : ℂ := cz v / (‖cz v‖ : ℂ)

theorem cz_ne {v : V2} (h : v ≠ 0) : cz v ≠ 0 := by
  intro e
  apply h
  have h1 := congrArg Complex.re e
  have h2 := congrArg Complex.im e
  simp [cz] at h1 h2
  exact Prod.ext h1 h2

theorem norm_U {v : V2} (h : v ≠ 0) : ‖U v‖ = 1 := by
  unfold U
  rw [norm_div, norm_real, Real.norm_of_nonneg (norm_nonneg _), div_self (norm_ne_zero_iff.2 (cz_ne h))]

theorem cz_eq_U {v : V2} (h : v ≠ 0) : cz v = (‖cz v‖ : ℂ) * U v := by
  unfold U
  have : (‖cz v‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 (cz_ne h)
  field_simp

theorem U_smul {u v : V2} {c : ℝ} (hc : 0 < c) (h : u = (c * v.1, c * v.2)) : U u = U v := by
  have e : cz u = (c : ℂ) * cz v := by
    rw [h]; apply Complex.ext <;> simp [cz]
  unfold U
  rw [e, norm_mul, norm_real, Real.norm_of_nonneg hc.le, ofReal_mul, mul_div_mul_left]
  exact_mod_cast hc.ne'

theorem U_par {u v : V2} (h : Par u v) : U u = U v := by
  obtain ⟨c, hc, e⟩ := h.smul
  exact U_smul hc e

theorem U_neg (v : V2) : U (neg2 v) = -U v := by
  have e : cz (neg2 v) = -cz v := by apply Complex.ext <;> simp [cz, neg2]
  unfold U
  rw [e, norm_neg, neg_div]

/-- The sector width is the angle by which the first ray is rotated into the second. -/
theorem wd_rot {p q : V2} (hp : p ≠ 0) (hq : q ≠ 0) : U q = U p * exp ((wd p q : ℝ) * I) := by
  set z : ℂ := (starRingEnd ℂ) (cz p) * cz q with hz
  have e : (⟨dt p q, crs p q⟩ : ℂ) = z := by
    rw [hz]; apply Complex.ext <;> simp [cz, dt, crs] <;> ring
  have hw : wd p q = arg z := by unfold wd; rw [e]
  have hzn : ‖z‖ = ‖cz p‖ * ‖cz q‖ := by rw [hz, norm_mul, RCLike.norm_conj]
  have hpn : (‖cz p‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 (cz_ne hp)
  have hqn : (‖cz q‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 (cz_ne hq)
  have hpolar := Complex.norm_mul_exp_arg_mul_I z
  have hexp : exp ((arg z : ℝ) * I) = z / ((‖cz p‖ : ℂ) * (‖cz q‖ : ℂ)) := by
    rw [eq_div_iff (mul_ne_zero hpn hqn), mul_comm, ← ofReal_mul, ← hzn]; exact hpolar
  rw [hw, hexp, hz]
  unfold U
  have hmc : cz p * (starRingEnd ℂ) (cz p) = (‖cz p‖ : ℂ) ^ 2 := by
    rw [mul_conj']
  field_simp
  linear_combination (-(cz q)) * hmc

theorem crs_eq_im (a b : V2) : crs a b = ((starRingEnd ℂ) (cz a) * cz b).im := by
  simp [cz, crs]; ring

/-- The cross product of two vectors whose directions are given by angles from a common unit vector. -/
theorem crs_angle {a b : V2} (ha : a ≠ 0) (hb : b ≠ 0) {z : ℂ} (hz : ‖z‖ = 1) {θ φ : ℝ} (h1 : U a = z * exp ((θ : ℂ) * I))
    (h2 : U b = z * exp ((φ : ℂ) * I)) : crs a b = ‖cz a‖ * ‖cz b‖ * Real.sin (φ - θ) := by
  rw [crs_eq_im]
  have ea := cz_eq_U ha
  have eb := cz_eq_U hb
  rw [h1] at ea
  rw [h2] at eb
  have hzz : (starRingEnd ℂ) z * z = 1 := by
    rw [conj_mul', hz]; norm_num
  have hc : (starRingEnd ℂ) (exp ((θ : ℂ) * I)) = exp (-((θ : ℂ) * I)) := by
    rw [← exp_conj, map_mul, conj_ofReal, conj_I, mul_neg]
  have hprod : (starRingEnd ℂ) (cz a) * cz b = ((‖cz a‖ * ‖cz b‖ : ℝ) : ℂ) * exp (((φ - θ : ℝ) : ℂ) * I) := by
    conv_lhs => rw [ea, eb]
    rw [map_mul, map_mul, conj_ofReal, hc]
    have e2 : exp (((φ - θ : ℝ) : ℂ) * I) = exp (-((θ : ℂ) * I)) * exp ((φ : ℂ) * I) := by
      rw [← exp_add]; congr 1; push_cast; ring
    rw [e2, ofReal_mul]
    linear_combination ((‖cz a‖ : ℂ) * (‖cz b‖ : ℂ) * exp (-((θ : ℂ) * I)) * exp ((φ : ℂ) * I)) * hzz
  rw [hprod, im_ofReal_mul, exp_ofReal_mul_I_im]

/-- A point of the open cone of a corner is a positive combination of the two arms. -/
theorem cone_comb {p q w : V2} (hpq : 0 < crs p q) (hw : inInt p q w) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ v : V2, crs v w = a * crs v p + b * crs v q ∧ crs w v = a * crs p v + b * crs q v := by
  refine ⟨crs w q / crs p q, crs p w / crs p q, div_pos hw.2 hpq, div_pos hw.1 hpq, fun v => ?_⟩
  have hne : crs p q ≠ 0 := hpq.ne'
  constructor
  · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hne]; unfold crs; ring
  · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hne]; unfold crs; ring

theorem mid_inInt {p q : V2} (hpq : 0 < crs p q) : inInt p q (p.1 + q.1, p.2 + q.2) := by
  constructor
  · have : crs p (p.1 + q.1, p.2 + q.2) = crs p q := by unfold crs; ring
    rw [this]; exact hpq
  · have : crs (p.1 + q.1, p.2 + q.2) q = crs p q := by unfold crs; ring
    rw [this]; exact hpq

/-- Points of the open cone, close to the apex, are interior points of the tile. -/
theorem eventually_mem_interior {T : Tri} {V : Plane} {p q : V2} (h : LocalCone T V p q) {w : Plane}
    (hw : inInt p q (toV2 w)) : ∀ᶠ s in nhdsWithin (0 : ℝ) (Set.Ioi 0), V + s • w ∈ interior T.carrier := by
  obtain ⟨r, hr, hloc⟩ := h
  set S : Set Plane := {y | inInt p q (toV2 (y - V))} ∩ Metric.ball V r with hS
  have hopen : IsOpen S := by
    refine IsOpen.inter ?_ Metric.isOpen_ball
    have c1 : Continuous fun y : Plane => crs p (toV2 (y - V)) := by
      unfold crs toV2; fun_prop
    have c2 : Continuous fun y : Plane => crs (toV2 (y - V)) q := by
      unfold crs toV2; fun_prop
    exact (isOpen_lt continuous_const c1).inter (isOpen_lt continuous_const c2)
  have hsub : S ⊆ interior T.carrier := by
    refine interior_maximal (fun y hy => ?_) hopen
    exact (hloc y (Metric.mem_ball.mp hy.2)).mpr ⟨hy.1.1.le, hy.1.2.le⟩
  have hball : ∀ᶠ s in nhdsWithin (0 : ℝ) (Set.Ioi 0), V + s • w ∈ Metric.ball V r := by
    have hc : Continuous fun s : ℝ => V + s • w := by fun_prop
    have : Filter.Tendsto (fun s : ℝ => V + s • w) (nhds 0) (nhds V) := by
      have := hc.tendsto 0
      simpa using this
    exact (this.mono_left nhdsWithin_le_nhds).eventually (Metric.ball_mem_nhds V hr)
  filter_upwards [hball, self_mem_nhdsWithin] with s hs hs0
  have hs0' : 0 < s := hs0
  refine hsub ⟨?_, hs⟩
  have e : toV2 (V + s • w - V) = (s * (toV2 w).1, s * (toV2 w).2) := by
    rw [add_sub_cancel_left]; unfold toV2; simp
  show inInt p q (toV2 (V + s • w - V))
  rw [e]
  have a : crs p (s * (toV2 w).1, s * (toV2 w).2) = s * crs p (toV2 w) := by unfold crs; ring
  have b : crs (s * (toV2 w).1, s * (toV2 w).2) q = s * crs (toV2 w) q := by unfold crs; ring
  exact ⟨by rw [a]; exact mul_pos hs0' hw.1, by rw [b]; exact mul_pos hs0' hw.2⟩

/-! ## corner types -/

/-- `+1` for an `alpha` corner, `-1` for a `beta` corner, `0` for a `gamma` corner. -/
def chi (t : Fin 3) : ℤ := if t = 0 then 1 else if t = 1 then -1 else 0

/-- `1` for a corner which is not an `alpha` corner. -/
def nu (t : Fin 3) : ℕ := if t = 0 then 0 else 1

/-- The `alpha - beta` excess of the tile `i` at the point `H`. -/
noncomputable def chiAt (D : CongruentRegionDissection N) (idx : Fin N → Equiv.Perm (Fin 3)) (H : Plane) (i : Fin N) : ℤ :=
  ∑ k : Fin 3, if (D.tile i).pts k = H then chi (idx i k) else 0

theorem chiAt_vertex (D : CongruentRegionDissection N) (idx : Fin N → Equiv.Perm (Fin 3)) {H : Plane} {i : Fin N} {k : Fin 3}
    (hk : (D.tile i).pts k = H) : chiAt D idx H i = chi (idx i k) := by
  unfold chiAt
  have : ∀ v, ((D.tile i).pts v = H) ↔ v = k := fun v => by rw [← hk]; exact (D.tile i).indep.injective.eq_iff
  simp only [this]
  rw [Finset.sum_ite_eq']; simp

theorem chiAt_nonvertex (D : CongruentRegionDissection N) (idx : Fin N → Equiv.Perm (Fin 3)) {H : Plane} {i : Fin N}
    (h : ∀ k, (D.tile i).pts k ≠ H) : chiAt D idx H i = 0 :=
  Finset.sum_eq_zero fun k _ => if_neg (h k)

/-- With regular corner counts the excesses at any point add up to zero. -/
theorem sum_chiAt (D : CongruentRegionDissection N) (idx : Fin N → Equiv.Perm (Fin 3))
    (hregc : ∀ X, RG.cnt D idx X 0 = RG.cnt D idx X 1) (H : Plane) : ∑ i, chiAt D idx H i = 0 := by
  have h := RG.fiber_sum_P D idx H (fun t => ((chi t : ℤ) : ℝ))
  have e : ((∑ i, chiAt D idx H i : ℤ) : ℝ) = ∑ i, ∑ v, (if (D.tile i).pts v = H then ((chi (idx i v) : ℤ) : ℝ) else 0) := by
    push_cast [chiAt]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun v _ => ?_
    split_ifs <;> simp
  have : ((∑ i, chiAt D idx H i : ℤ) : ℝ) = 0 := by
    rw [e, h, Fin.sum_univ_three, hregc H]
    simp [chi]
  exact_mod_cast this

theorem arm_type {D : CongruentRegionDissection N} {idx : Fin N → Equiv.Perm (Fin 3)}
    (hidx : ∀ i k k', dist ((D.tile i).pts k) ((D.tile i).pts k') = dist (D.model.pts (idx i k)) (D.model.pts (idx i k')))
    (hab : slen D 0 ≠ slen D 1) (hac : slen D 0 ≠ slen D 2) {t : Fin 3} (h : slen D t ^ 2 = slen D 0 ^ 2) : t = 0 := by
  have h' : slen D t = slen D 0 := by
    have p1 : 0 ≤ slen D t := dist_nonneg
    have p2 : 0 ≤ slen D 0 := dist_nonneg
    exact (pow_left_inj₀ p1 p2 two_ne_zero).mp h
  fin_cases t
  · rfl
  · exact absurd h'.symm hab
  · exact absurd h'.symm hac

/-- A corner with an arm of length `a` is not an `alpha` corner, and its other arm does not have length `a`. -/
theorem corner_a_arm {D : CongruentRegionDissection N} {idx : Fin N → Equiv.Perm (Fin 3)}
    (hidx : ∀ i k k', dist ((D.tile i).pts k) ((D.tile i).pts k') = dist (D.model.pts (idx i k)) (D.model.pts (idx i k')))
    (hab : slen D 0 ≠ slen D 1) (hac : slen D 0 ≠ slen D 2) {i : Fin N} {V : Plane} {p q : V2}
    (hspec : SectorSpec (D.tile i) V p q) {k : Fin 3} (hk : (D.tile i).pts k = V)
    (h : nsq p = slen D 0 ^ 2 ∨ nsq q = slen D 0 ^ 2) :
    idx i k ≠ 0 ∧ ¬ (nsq p = slen D 0 ^ 2 ∧ nsq q = slen D 0 ^ 2) := by
  obtain ⟨kk, fl, hkk, hp, hq⟩ := spec_corner_data hspec ⟨k, hk⟩
  have e : kk = k := (D.tile i).indep.injective (hkk.trans hk.symm)
  subst e
  obtain ⟨l1, l2⟩ := arm_lens D idx hidx i kk fl
  rw [hk] at l1 l2
  rw [← hp] at l1
  rw [← hq] at l2
  have n1 : idx i (armQ kk fl) ≠ idx i kk := fun e => armQ_ne kk fl ((idx i).injective e)
  have n2 : idx i (armP kk fl) ≠ idx i kk := fun e => armP_ne kk fl ((idx i).injective e)
  have n3 : idx i (armP kk fl) ≠ idx i (armQ kk fl) := fun e => armPQ_ne kk fl ((idx i).injective e)
  constructor
  · intro h0
    rcases h with h | h
    · rw [l1] at h
      exact n1 (by rw [arm_type hidx hab hac h, h0])
    · rw [l2] at h
      exact n2 (by rw [arm_type hidx hab hac h, h0])
  · rintro ⟨a, b⟩
    rw [l1] at a
    rw [l2] at b
    exact n3 (by rw [arm_type hidx hab hac a, arm_type hidx hab hac b])

/-! ## the data of an edge -/

/-- The data of an edge `X -> H` of `Gamma_a`: the maximal segment from `X` and the side `left` carrying the `a`-run which ends
at `H`. -/
structure EdgeD (D : CongruentRegionDissection N) (X H : Plane) where
  d : V2
  Y : Plane
  L1 : List (Fin N × Plane × Plane)
  L2 : List (Fin N × Plane × Plane)
  left : Bool
  hd : d ≠ 0
  nb : RG.NoBack D.toRegionDissection d X
  W1 : RG.WalkT D.toRegionDissection d X Y L1
  W2 : RG.WalkR D.toRegionDissection d X Y L2
  ne1 : L1 ≠ []
  ne2 : L2 ≠ []
  hrunT : left = true → RunEnd (slen D 0) L1 H ∧ ∀ e ∈ L2.head?, dist e.2.1 e.2.2 ≠ slen D 0
  hrunF : left = false → RunEnd (slen D 0) L2 H ∧ ∀ e ∈ L1.head?, dist e.2.1 e.2.2 ≠ slen D 0

/-- `+1` if the run is on the left, `-1` if it is on the right. -/
def EdgeD.sg {D : CongruentRegionDissection N} {X H : Plane} (E : EdgeD D X H) : ℝ := if E.left then 1 else -1

theorem exists_edgeD (D : CongruentRegionDissection N) {X H : Plane}
    (h : RG.GaEdge D.toRegionDissection (slen D 0) X H) : Nonempty (EdgeD D X H) := by
  obtain ⟨d, Y, L1, L2, hd, nb, W1, W2, n1, n2, -, -, hc⟩ := h
  rcases hc with ⟨a, b⟩ | ⟨a, b⟩
  · exact ⟨⟨d, Y, L1, L2, true, hd, nb, W1, W2, n1, n2, fun _ => ⟨a, b⟩, fun e => absurd e (by decide)⟩⟩
  · exact ⟨⟨d, Y, L1, L2, false, hd, nb, W1, W2, n1, n2, fun e => absurd e (by decide), fun _ => ⟨a, b⟩⟩⟩

theorem runEnd_head {a : ℝ} {L : List (Fin N × Plane × Plane)} {H : Plane} (h : RunEnd a L H)
    (e : Fin N × Plane × Plane) (L' : List (Fin N × Plane × Plane)) (he : L = e :: L') : dist e.2.1 e.2.2 = a := by
  obtain ⟨P, e0, Q, hdec, hne, hall, -, -⟩ := h
  obtain ⟨x, P', rfl⟩ := List.exists_cons_of_ne_nil hne
  have : e = x := by
    rw [he] at hdec
    exact (List.cons.inj hdec).1
  rw [this]
  exact hall x (List.mem_cons_self ..)

theorem walkT_head {D : RegionDissection N} {d : V2} {X Y : Plane} {e : Fin N × Plane × Plane}
    {L : List (Fin N × Plane × Plane)} (W : RG.WalkT D d X Y (e :: L)) : e.2.1 = X := by
  cases W; rfl

/-- The two corner sectors which start the segment of an edge: `xl` starts at the direction `d` (left side), `xr` ends at it. -/
theorem first_sectors (D : CongruentRegionDissection N) {H H' : Plane} (E : EdgeD D H H') {κ : Type} [Fintype κ]
    (F : ExtFan D.toRegionDissection H κ) :
    ∃ xl xr : AtV D.toRegionDissection H,
      0 < crs (F.p xl) (F.q xl) ∧ Par (F.p xl) E.d ∧ 0 < crs (F.p xr) (F.q xr) ∧ Par (F.q xr) E.d ∧
      (E.left = true → nsq (F.p xl) = slen D 0 ^ 2) ∧ (E.left = false → nsq (F.q xr) = slen D 0 ^ 2) := by
  obtain ⟨d, Y, L1, L2, left, hd, nb, W1, W2, ne1, ne2, hT, hF⟩ := E
  obtain ⟨e1, L1', h1⟩ := List.exists_cons_of_ne_nil ne1
  obtain ⟨e2, L2', h2⟩ := List.exists_cons_of_ne_nil ne2
  subst h1 h2
  have S1 : ∃ U1 : Plane, TriStep (D.tile e1.1) d H U1 ∧ e1.2.1 = H ∧ e1.2.2 = U1 := by
    cases W1 with
    | cons hS _ => exact ⟨_, hS, rfl, rfl⟩
  have S2 : ∃ U2 : Plane, TriStep (D.tile e2.1) (neg2 d) U2 H ∧ e2.2.1 = H ∧ e2.2.2 = U2 := by
    cases W2 with
    | cons hS _ => exact ⟨_, hS, rfl, rfl⟩
  obtain ⟨U1, hS1, a1, b1⟩ := S1
  obtain ⟨U2, hS2, a2, b2⟩ := S2
  have hm1 : H ∈ (D.tile e1.1).carrier := by
    obtain ⟨kk, f, g, hk, -⟩ := id hS1
    rw [← hk]; exact subset_convexHull ℝ _ ⟨kk, rfl⟩
  have hm2 : H ∈ (D.tile e2.1).carrier := by
    obtain ⟨kk, f, g, hk, hf, -⟩ := id hS2
    rw [← hf]; exact subset_convexHull ℝ _ ⟨f, rfl⟩
  set xl : AtV D.toRegionDissection H := ⟨e1.1, hm1⟩ with hxl
  set xr : AtV D.toRegionDissection H := ⟨e2.1, hm2⟩ with hxr
  -- left step
  obtain ⟨kkA, fA, gA, hkA, hfA, hfkA, hgkA, hgfA, hparA, hleftA⟩ := id hS1
  obtain ⟨kk1, fl1, hk1, hp1, hq1⟩ := spec_corner_data (F.hspec xl) ⟨kkA, hkA⟩
  have hpl : Par (F.p xl) d := triStep_start hS1 kk1 fl1 hk1 hp1 hq1 (F.hok xl)
  have hcl : 0 < crs (F.p xl) (F.q xl) := crs_pos_of_corner (F.hok xl) (F.hspec xl) ⟨kk1, hk1⟩
  have hkk1 : kk1 = kkA := (D.tile e1.1).indep.injective (hk1.trans hkA.symm)
  have hnl : nsq (F.p xl) = dist H U1 ^ 2 := by
    have hp' : Par (toV2 ((D.tile e1.1).pts (armP kk1 fl1) - H)) d := hp1 ▸ hpl
    have := parm_eq (T := D.tile e1.1) fl1 hk1 (W := U1) (w := fA) hfA (by rw [hkk1]; exact hfkA) hp' hparA
    rw [hp1, nsq_toV2_sub, this, dist_comm]
  -- right step
  obtain ⟨kkB, fB, gB, hkB, hfB, hfkB, hgkB, hgfB, hparB, hleftB⟩ := id hS2
  obtain ⟨kk2, fl2, hk2, hp2, hq2⟩ := spec_corner_data (F.hspec xr) ⟨fB, hfB⟩
  have hqr0 : Par (F.q xr) (-(neg2 d).1, -(neg2 d).2) := triStep_end hS2 kk2 fl2 hk2 hp2 hq2 (F.hok xr)
  have hqr : Par (F.q xr) d := by
    have e : ((-(neg2 d).1, -(neg2 d).2) : V2) = d := by unfold neg2; simp
    rwa [e] at hqr0
  have hcr : 0 < crs (F.p xr) (F.q xr) := crs_pos_of_corner (F.hok xr) (F.hspec xr) ⟨kk2, hk2⟩
  have hkk2 : kk2 = fB := (D.tile e2.1).indep.injective (hk2.trans hfB.symm)
  have hnr : nsq (F.q xr) = dist H U2 ^ 2 := by
    have hq' : Par (toV2 ((D.tile e2.1).pts (armQ kk2 fl2) - H)) d := hq2 ▸ hqr
    have hHB : Par (toV2 (U2 - H)) d := par_arm_neg hparB
    have := qarm_eq (T := D.tile e2.1) fl2 hk2 (W := U2) (w := kkB) hkB (by rw [hkk2]; exact Ne.symm hfkB) hq' hHB
    rw [hq2, nsq_toV2_sub, this, dist_comm]
  refine ⟨xl, xr, hcl, hpl, hcr, hqr, fun hl => ?_, fun hl => ?_⟩
  · have := runEnd_head (hT hl).1 e1 L1' rfl
    rw [a1, b1] at this
    rw [hnl, this]
  · have := runEnd_head (hF hl).1 e2 L2' rfl
    rw [a2, b2] at this
    rw [hnr, this]

/-! ## the turn -/

/-- Reachability of a tile corner at `H` on the prescribed side of the two rays. -/
def InCones (D : CongruentRegionDissection N) (H : Plane) (i : Fin N) (P : V2 → Prop) : Prop :=
  ∃ w : Plane, P (toV2 w) ∧ ∀ᶠ s in nhdsWithin (0 : ℝ) (Set.Ioi 0), H + s • w ∈ interior (D.tile i).carrier

set_option maxHeartbeats 1600000 in
/-- **B1, the turn at a head** (`gamma = pi/2`, regular counts). -/
theorem head_turn (D : CongruentRegionDissection N) [HasFansC D.toRegionDissection] (idx : Fin N → Equiv.Perm (Fin 3))
    (hidx : ∀ i k k', dist ((D.tile i).pts k) ((D.tile i).pts k') = dist (D.model.pts (idx i k)) (D.model.pts (idx i k')))
    (hidxA : ∀ i v, D.model.angleAt (idx i v) = (D.tile i).angleAt v)
    (hnc : NotComb (slen D 0) (slen D 1) (slen D 2)) (hab : slen D 0 ≠ slen D 1) (hac : slen D 0 ≠ slen D 2)
    (hγ : D.model.angleAt 2 = Real.pi / 2) (hregc : ∀ X, RG.cnt D idx X 0 = RG.cnt D idx X 1)
    {X H H' : Plane} (E : EdgeD D X H) (E' : EdgeD D H H') :
    ∃ A : Finset (Fin N),
      0 < E.sg * crs E.d E'.d ∧
      arg (cz E'.d / cz E.d) = E.sg * (((∑ i ∈ A, chiAt D idx H i : ℤ) : ℝ) * D.model.angleAt 0 +
        (if E'.left = E.left then 0 else 1) * (Real.pi / 2)) ∧
      (∀ i ∈ A, InCones D H i fun w => 0 < E.sg * crs E.d w ∧ 0 < E.sg * crs w E'.d) ∧
      (∀ i ∉ A, (∃ k, (D.tile i).pts k = H) → InCones D H i fun w => 0 < E.sg * crs E'.d w ∧ 0 < E.sg * crs E.d w) := by
  classical
  have hHv : ∃ i k, (D.tile i).pts k = H := by
    obtain ⟨e1, L1', h1⟩ := List.exists_cons_of_ne_nil E'.ne1
    have hmem : e1 ∈ E'.L1 := by rw [h1]; exact List.mem_cons_self ..
    obtain ⟨kk, f, g, hk, -⟩ := RG.walkT_mem_step E'.W1 e1 hmem
    have W := E'.W1
    rw [h1] at W
    exact ⟨_, kk, hk.trans (walkT_head W)⟩
  obtain ⟨κ, _, ⟨F⟩⟩ := HasFansC.fans (D := D.toRegionDissection) H hHv
  obtain ⟨xl, xr, hcl, hpl, hcr, hqr, hlenT, hlenF⟩ := first_sectors D E' F
  have key : ∃ (e : V2) (u v s : AtV D.toRegionDissection H), RG.HeadCfg D F e u v s ∧
      (E.left = true → e = E.d ∧ nsq (F.q u) = slen D 0 ^ 2) ∧
      (E.left = false → e = neg2 E.d ∧ nsq (F.p v) = slen D 0 ^ 2) := by
    cases hl : E.left
    · obtain ⟨a, b, s, h1, h2, h3, h4, h5, h6, h7, h8, -⟩ :=
        RG.ga_head_sectors_right D idx hidx hnc E.hd E.W1 E.W2 (E.hrunF hl).1 (E.hrunF hl).2 F
      exact ⟨neg2 E.d, b, a, s, RG.HeadCfg.of_right D F a b s h1 h2 h3 h4 h5 h6 h7 h8,
        fun c => absurd c (by decide), fun _ => ⟨rfl, h7⟩⟩
    · obtain ⟨a, b, s, h1, h2, h3, h4, h5, h6, h7, h8, -⟩ :=
        RG.ga_head_sectors_left D idx hidx hnc E.hd E.W1 E.W2 (E.hrunT hl).1 (E.hrunT hl).2 F
      exact ⟨E.d, a, b, s, RG.HeadCfg.of_left D F a b s h1 h2 h3 h4 h5 h6 h7 h8,
        fun _ => ⟨rfl, h7⟩, fun c => absurd c (by decide)⟩
  obtain ⟨e, u, v, s, hcfg, hkT, hkF⟩ := key
  obtain ⟨hc1, hc2, hc3, hc4, hc5, hc6, -⟩ := hcfg
  have he0 : e ≠ 0 := by
    cases hl : E.left
    · rw [(hkF hl).1]
      intro c
      apply E.hd
      have a := congrArg Prod.fst c
      have b := congrArg Prod.snd c
      simp [neg2] at a b
      exact Prod.ext a b
    · rw [(hkT hl).1]; exact E.hd
  obtain ⟨hemp, -, hus, hvs, huv, j0, hj0, hes, hev1, heu⟩ := F.head_cyc u v s hc1 hc2 hc3 hc4 hc5 hc6
  have hκ : Fintype.card κ = 0 := Fintype.card_eq_zero_iff.mpr hemp
  set K := Fintype.card (AtV D.toRegionDissection H) - 1 with hKdef
  have hcardsum : Fintype.card (AtV D.toRegionDissection H ⊕ κ) = Fintype.card (AtV D.toRegionDissection H) := by
    rw [Fintype.card_sum, hκ]; simp
  have h3 : 3 ≤ Fintype.card (AtV D.toRegionDissection H) := by
    have h3 : ({u, v, s} : Finset (AtV D.toRegionDissection H)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [huv, hus]), Finset.card_pair hvs]
    have := Finset.card_le_univ ({u, v, s} : Finset (AtV D.toRegionDissection H))
    omega
  have hKL : Fintype.card (AtV D.toRegionDissection H ⊕ κ) = K + 1 := by omega
  have hK2 : 2 ≤ K := by omega
  have hscrs : crs (F.p s) (F.q s) = 0 := by rw [hc6]; unfold crs; ring
  have hcorn : ∀ l, l < K → ∃ x : AtV D.toRegionDissection H,
      F.e (j0 + (l + 1)) = Sum.inl x ∧ 0 < crs (F.p x) (F.q x) := by
    intro l hl
    have : ∃ x : AtV D.toRegionDissection H, F.e (j0 + (l + 1)) = Sum.inl x := by
      rcases hx : F.e (j0 + (l + 1)) with x | j
      · exact ⟨x, rfl⟩
      · exact (hemp.false j).elim
    obtain ⟨x, hx⟩ := this
    refine ⟨x, hx, ?_⟩
    have hxs : x ≠ s := by
      intro h
      subst h
      have h' : F.e (j0 + (l + 1)) = F.e (j0 + 0) := by rw [hx]; exact hes.symm
      have := RG.e_inj_shift F j0 (x := l + 1) (y := 0) (by omega) (by omega) h'
      omega
    rcases F.hspec x with ⟨k, hk, -⟩ | ⟨-, m', -, -, hq, -⟩
    · exact crs_pos_of_corner (F.hok x) (F.hspec x) ⟨k, hk⟩
    · exact absurd (RG.straight_unique F hq hc6 hc1) hxs
  let c : ℕ → AtV D.toRegionDissection H := fun l => if h : l < K then (hcorn l h).choose else s
  have hce : ∀ l, l < K → F.e (j0 + (l + 1)) = Sum.inl (c l) := by
    intro l hl; simp only [c, dif_pos hl]; exact (hcorn l hl).choose_spec.1
  have hcpos : ∀ l, l < K → 0 < crs (F.p (c l)) (F.q (c l)) := by
    intro l hl; simp only [c, dif_pos hl]; exact (hcorn l hl).choose_spec.2
  have hcinj : ∀ l l', l < K → l' < K → c l = c l' → l = l' := by
    intro l l' hl hl' h
    have : F.e (j0 + (l + 1)) = F.e (j0 + (l' + 1)) := by rw [hce l hl, hce l' hl', h]
    have := RG.e_inj_shift F j0 (x := l + 1) (y := l' + 1) (by omega) (by omega) this
    omega
  have hcns : ∀ l, l < K → c l ≠ s := by
    intro l hl h
    have := hcpos l hl
    rw [h, hscrs] at this
    exact lt_irrefl _ this
  have himg : (Finset.range K).image c = Finset.univ.erase s := by
    refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_
    · obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_erase.mpr ⟨hcns l (Finset.mem_range.mp hl), Finset.mem_univ _⟩
    · rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_image_of_injOn, Finset.card_range, Finset.card_univ]
      intro a ha b hb h
      exact hcinj a b (Finset.mem_range.mp ha) (Finset.mem_range.mp hb) h
  have hv1 : c 0 = v := by
    have h := hce 0 (by omega)
    simp only [zero_add] at h
    rw [hev1] at h
    exact (Sum.inl_injective h).symm
  have huK : c (K - 1) = u := by
    have h := hce (K - 1) (by omega)
    rw [show j0 + (K - 1 + 1) = j0 + (Fintype.card (AtV D.toRegionDissection H ⊕ κ) - 1) by omega, heu] at h
    exact (Sum.inl_injective h).symm
  have hpar : ∀ l, l + 1 < K → Par (F.p (c (l + 1))) (F.q (c l)) := by
    intro l hl
    have h := F.hP (j0 + (l + 1))
    rw [show j0 + (l + 1) + 1 = j0 + (l + 1 + 1) by omega, hce (l + 1) hl, hce l (by omega)] at h
    exact h
  -- the angles
  set w : AtV D.toRegionDissection H → ℝ := fun x => wd (F.p x) (F.q x) with hw
  have hwpos : ∀ x, 0 < w x := fun x => wd_pos (F.hok x)
  set Φ : ℕ → ℝ := fun m => ∑ l ∈ Finset.range m, w (c l) with hΦ
  have hΦ0 : Φ 0 = 0 := by simp [hΦ]
  have hΦs : ∀ m, Φ (m + 1) = Φ m + w (c m) := fun m => Finset.sum_range_succ _ _
  have hΦmono : StrictMono Φ := strictMono_nat_of_lt_succ fun m => by rw [hΦs]; linarith [hwpos (c m)]
  have hsumimg : ∀ f : AtV D.toRegionDissection H → ℝ, ∑ x ∈ Finset.univ.erase s, f x = ∑ l ∈ Finset.range K, f (c l) := by
    intro f
    rw [← himg, Finset.sum_image]
    intro a ha b hb h
    exact hcinj a b (Finset.mem_range.mp ha) (Finset.mem_range.mp hb) h
  have htot : ∑ x ∈ Finset.univ.erase s, w x = Real.pi := by
    have h := F.hsum
    have hz : ∑ j : κ, wd (F.pe j) (F.qe j) = 0 := Finset.sum_eq_zero fun j _ => (hemp.false j).elim
    have hs' : w s = Real.pi := by
      show wd (F.p s) (F.q s) = Real.pi
      rw [hc6]; exact wd_straight (F.hok s).ne_p
    rw [hz, add_zero, ← Finset.sum_erase_add _ _ (Finset.mem_univ s)] at h
    change ∑ x ∈ Finset.univ.erase s, w x + w s = 2 * Real.pi at h
    linarith
  have hΦK : Φ K = Real.pi := by rw [← htot, hsumimg]
  have hpne : ∀ l, l < K → F.p (c l) ≠ 0 ∧ F.q (c l) ≠ 0 := by
    intro l hl
    have := hcpos l hl
    constructor <;> intro h <;> rw [h] at this <;> simp [crs] at this
  have hU : ∀ l, l < K → U (F.p (c l)) = U e * exp ((Φ l : ℝ) * I) ∧ U (F.q (c l)) = U e * exp ((Φ (l + 1) : ℝ) * I) := by
    intro l
    induction l with
    | zero =>
      intro hl
      have a : U (F.p (c 0)) = U e * exp ((Φ 0 : ℝ) * I) := by
        rw [hΦ0, hv1, U_par hc4]; simp
      refine ⟨a, ?_⟩
      rw [wd_rot (hpne 0 hl).1 (hpne 0 hl).2, a, mul_assoc, ← exp_add, hΦs 0]
      congr 2; push_cast; ring
    | succ m ih =>
      intro hl
      have a : U (F.p (c (m + 1))) = U e * exp ((Φ (m + 1) : ℝ) * I) := by
        rw [U_par (hpar m hl)]; exact (ih (by omega)).2
      refine ⟨a, ?_⟩
      rw [wd_rot (hpne _ hl).1 (hpne _ hl).2, a, mul_assoc, ← exp_add, hΦs (m + 1)]
      congr 2; push_cast; ring
  have hUe : ‖U e‖ = 1 := norm_U he0
  have hUe0 : U e ≠ 0 := by
    intro h; rw [h, norm_zero] at hUe; exact zero_ne_one hUe
  -- the new ray
  have hidx_of : ∀ x : AtV D.toRegionDissection H, x ≠ s → ∃ l, l < K ∧ c l = x := by
    intro x hx
    have : x ∈ (Finset.range K).image c := by rw [himg]; exact Finset.mem_erase.mpr ⟨hx, Finset.mem_univ _⟩
    obtain ⟨l, hl, e⟩ := Finset.mem_image.mp this
    exact ⟨l, Finset.mem_range.mp hl, e⟩
  have hne_s : ∀ x : AtV D.toRegionDissection H, 0 < crs (F.p x) (F.q x) → x ≠ s := by
    intro x hx h
    rw [h, hscrs] at hx; exact lt_irrefl _ hx
  obtain ⟨m0, hm0K, hm0⟩ := hidx_of xl (hne_s xl hcl)
  obtain ⟨m1, hm1K, hm1⟩ := hidx_of xr (hne_s xr hcr)
  have hΦle : ∀ m, m ≤ K → Φ m ≤ Real.pi := fun m hm => hΦK ▸ hΦmono.monotone hm
  have hm0pos : 0 < m0 := by
    rcases Nat.eq_zero_or_pos m0 with h | h
    swap
    · exact h
    exfalso
    have a : U E'.d = U e := by
      rw [← U_par hpl, ← hm0, h, hv1, U_par hc4]
    have b : U e * exp ((Φ (m1 + 1) : ℝ) * I) = U e * 1 := by
      rw [← (hU m1 hm1K).2, hm1, U_par hqr, a, mul_one]
    have b' := mul_left_cancel₀ hUe0 b
    have hc := congrArg Complex.re b'
    rw [exp_ofReal_mul_I_re, one_re] at hc
    have p1 : 0 < Φ (m1 + 1) := hΦ0 ▸ hΦmono (Nat.succ_pos m1)
    have p2 := hΦle (m1 + 1) (by omega)
    have := (Real.cos_eq_one_iff_of_lt_of_lt (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])).mp hc
    linarith
  have hxr : c (m0 - 1) = xr := by
    by_contra hne
    have hdis := RG.tiles_disjoint D.toRegionDissection H F.p F.q F.hloc
    refine end_inj' F.p F.q F.hok hdis (s := c (m0 - 1)) (t := xr) hne ?_
    have h1 := hpar (m0 - 1) (by omega)
    rw [Nat.sub_add_cancel hm0pos, hm0] at h1
    exact hqr.trans (hpl.symm.trans h1)
  have hΦm0pos : 0 < Φ m0 := hΦ0 ▸ hΦmono hm0pos
  have hΦm0lt : Φ m0 < Real.pi := hΦK ▸ hΦmono hm0K
  have hUd' : U E'.d = U e * exp ((Φ m0 : ℝ) * I) := by
    rw [← U_par hpl, ← hm0]; exact (hU m0 hm0K).1
  -- the two parts
  set Lo : Finset (AtV D.toRegionDissection H) := (Finset.range m0).image c with hLo
  set Hi : Finset (AtV D.toRegionDissection H) := (Finset.Ico m0 K).image c with hHi
  have hunion : Lo ∪ Hi = Finset.univ.erase s := by
    rw [hLo, hHi, ← Finset.image_union, ← himg]
    congr 1
    ext l; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
  have hdisj : Disjoint Lo Hi := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    obtain ⟨a, ha, ea⟩ := Finset.mem_image.mp h1
    obtain ⟨b, hb, eb⟩ := Finset.mem_image.mp h2
    rw [Finset.mem_range] at ha
    rw [Finset.mem_Ico] at hb
    have := hcinj a b (by omega) hb.2 (ea.trans eb.symm)
    omega
  set A' := if E.left then Lo else Hi with hA'
  set B' := if E.left then Hi else Lo with hB'
  have hAB : Disjoint A' B' := by
    cases hl : E.left <;> simp only [hA', hB', hl, Bool.false_eq_true, if_true, if_false]
    · exact hdisj.symm
    · exact hdisj
  have hABu : A' ∪ B' = Finset.univ.erase s := by
    cases hl : E.left <;> simp only [hA', hB', hl, Bool.false_eq_true, if_true, if_false]
    · rw [Finset.union_comm]; exact hunion
    · exact hunion
  have hsumA : ∑ x ∈ A', w x = if E.left then Φ m0 else Real.pi - Φ m0 := by
    have hlo : ∑ x ∈ Lo, w x = Φ m0 := by
      rw [hLo, Finset.sum_image]
      intro a ha b hb h
      rw [Finset.coe_range, Set.mem_Iio] at ha hb
      exact hcinj a b (by omega) (by omega) h
    have hhi : ∑ x ∈ Hi, w x = Real.pi - Φ m0 := by
      have := Finset.sum_union hdisj (f := w)
      rw [hunion, htot, hlo] at this
      linarith
    cases hl : E.left <;> simp only [hA', hl, Bool.false_eq_true, if_true, if_false]
    · exact hhi
    · exact hlo
  -- corner types
  have hvert : ∀ x : AtV D.toRegionDissection H, x ≠ s → ∃ k, (D.tile x.1).pts k = H := by
    intro x hx
    obtain ⟨l, hl, rfl⟩ := hidx_of x hx
    rcases F.hspec (c l) with ⟨k, hk, -⟩ | ⟨-, m', -, -, hq, -⟩
    · exact ⟨k, hk⟩
    · have := hcpos l hl
      rw [hq] at this
      unfold crs at this
      simp only at this
      nlinarith
  have hsvert : ∀ k, (D.tile s.1).pts k ≠ H := by
    intro k hk
    have := crs_pos_of_corner (F.hok s) (F.hspec s) ⟨k, hk⟩
    rw [hscrs] at this; exact lt_irrefl _ this
  let τ : AtV D.toRegionDissection H → Fin 3 := fun x =>
    if h : ∃ k, (D.tile x.1).pts k = H then idx x.1 h.choose else 0
  have hτ : ∀ x : AtV D.toRegionDissection H, ∀ k, (D.tile x.1).pts k = H → τ x = idx x.1 k := by
    intro x k hk
    have h : ∃ k, (D.tile x.1).pts k = H := ⟨k, hk⟩
    simp only [τ, dif_pos h]
    rw [(D.tile x.1).indep.injective (h.choose_spec.trans hk.symm)]
  have hang : ∀ t : Fin 3, D.model.angleAt t = ((chi t : ℤ) : ℝ) * D.model.angleAt 0 + (nu t : ℝ) * (Real.pi / 2) := by
    have hs := Erdos634.Draft.LaczFormal.angleAt_sum D.model
    intro t
    fin_cases t
    · simp [chi, nu]
    · simp [chi, nu]; linarith
    · simpa [chi, nu] using hγ
  have hwτ : ∀ x : AtV D.toRegionDissection H, x ≠ s →
      w x = ((chi (τ x) : ℤ) : ℝ) * D.model.angleAt 0 + (nu (τ x) : ℝ) * (Real.pi / 2) := by
    intro x hx
    obtain ⟨k, hk⟩ := hvert x hx
    have h1 : w x = (D.tile x.1).angleAt k := by
      show wd (F.p x) (F.q x) = _
      rw [F.hwd x]
      have e1 := Erdos634.KConj.vc_of_vertex (D.tile x.1) k
      rw [hk] at e1
      rw [← e1]
      unfold Erdos634.KConj.vc
      have : ∀ v, ((D.tile x.1).pts v = H) ↔ v = k := fun v =>
        ⟨fun h => (D.tile x.1).indep.injective (h.trans hk.symm), fun h => h ▸ hk⟩
      simp only [this]
      rw [Finset.sum_ite_eq']; simp
    rw [h1, ← hidxA, hτ x k hk]
    exact hang _
  have hsumτ : ∀ M : Finset (AtV D.toRegionDissection H), M ⊆ Finset.univ.erase s →
      ∑ x ∈ M, w x = ((∑ x ∈ M, chi (τ x) : ℤ) : ℝ) * D.model.angleAt 0 + ((∑ x ∈ M, nu (τ x) : ℕ) : ℝ) * (Real.pi / 2) := by
    intro M hM
    rw [Finset.sum_congr rfl fun x hx => hwτ x (Finset.ne_of_mem_erase (hM hx)), Finset.sum_add_distrib,
      ← Finset.sum_mul, ← Finset.sum_mul]
    push_cast; rfl
  have hchiAt : ∀ x : AtV D.toRegionDissection H, x ≠ s → chiAt D idx H x.1 = chi (τ x) := by
    intro x hx
    obtain ⟨k, hk⟩ := hvert x hx
    rw [chiAt_vertex D idx hk, hτ x k hk]
  have hchitot : ∑ x ∈ Finset.univ.erase s, chi (τ x) = 0 := by
    have h := sum_chiAt D idx hregc H
    rw [← Finset.sum_congr rfl fun x hx => hchiAt x (Finset.ne_of_mem_erase hx)]
    rw [← h]
    have hinj : Set.InjOn (fun x : AtV D.toRegionDissection H => x.1) (Finset.univ.erase s : Finset _) :=
      fun a _ b _ hh => Subtype.ext hh
    rw [← Finset.sum_image (g := fun x : AtV D.toRegionDissection H => x.1) (f := fun i => chiAt D idx H i) hinj]
    refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
    refine chiAt_nonvertex D idx fun k hk => ?_
    apply hi
    have hmem : H ∈ (D.tile i).carrier := by rw [← hk]; exact subset_convexHull ℝ _ ⟨k, rfl⟩
    refine Finset.mem_image.mpr ⟨⟨i, hmem⟩, Finset.mem_erase.mpr ⟨fun h => ?_, Finset.mem_univ _⟩, rfl⟩
    have : i = s.1 := congrArg (fun z : AtV D.toRegionDissection H => z.1) h
    exact hsvert k (this ▸ hk)
  have hnutot : ∑ x ∈ Finset.univ.erase s, nu (τ x) = 2 := by
    have h := hsumτ _ (Finset.Subset.refl _)
    rw [htot, hchitot] at h
    have : ((∑ x ∈ Finset.univ.erase s, nu (τ x) : ℕ) : ℝ) = 2 := by
      have hp := Real.pi_pos
      have : ((∑ x ∈ Finset.univ.erase s, nu (τ x) : ℕ) : ℝ) * (Real.pi / 2) = 2 * (Real.pi / 2) := by
        simp only [Int.cast_zero, zero_mul, zero_add] at h; linarith
      exact mul_right_cancel₀ (by positivity) this
    exact_mod_cast this
  -- the two corners with an `a`-arm
  have hmemLo : ∀ l, l < m0 → c l ∈ Lo := fun l hl => Finset.mem_image.mpr ⟨l, Finset.mem_range.mpr hl, rfl⟩
  have hmemHi : ∀ l, m0 ≤ l → l < K → c l ∈ Hi := fun l h1 h2 =>
    Finset.mem_image.mpr ⟨l, Finset.mem_Ico.mpr ⟨h1, h2⟩, rfl⟩
  have hnu : ∀ x : AtV D.toRegionDissection H, x ≠ s →
      (nsq (F.p x) = slen D 0 ^ 2 ∨ nsq (F.q x) = slen D 0 ^ 2) →
      nu (τ x) = 1 ∧ ¬ (nsq (F.p x) = slen D 0 ^ 2 ∧ nsq (F.q x) = slen D 0 ^ 2) := by
    intro x hx ha
    obtain ⟨k, hk⟩ := hvert x hx
    obtain ⟨h1, h2⟩ := corner_a_arm hidx hab hac (F.hspec x) hk ha
    refine ⟨?_, h2⟩
    rw [hτ x k hk]; unfold nu; rw [if_neg h1]
  obtain ⟨T, hTB, hTs, hTa⟩ : ∃ T, T ∈ B' ∧ T ≠ s ∧
      ((E.left = true → nsq (F.q T) = slen D 0 ^ 2) ∧ (E.left = false → nsq (F.p T) = slen D 0 ^ 2)) := by
    cases hl : E.left
    · refine ⟨v, ?_, hvs, fun h => absurd h (by decide), fun _ => (hkF hl).2⟩
      simp only [hB', hl, Bool.false_eq_true, if_false]
      rw [← hv1]; exact hmemLo 0 hm0pos
    · refine ⟨u, ?_, hus, fun _ => (hkT hl).2, fun h => absurd h (by decide)⟩
      simp only [hB', hl, if_true]
      rw [← huK]; exact hmemHi (K - 1) (by omega) (by omega)
  obtain ⟨S, hSs, hSa, hSL, hSH⟩ : ∃ S : AtV D.toRegionDissection H, S ≠ s ∧
      ((E'.left = true → nsq (F.p S) = slen D 0 ^ 2) ∧ (E'.left = false → nsq (F.q S) = slen D 0 ^ 2)) ∧
      (E'.left = false → S ∈ Lo) ∧ (E'.left = true → S ∈ Hi) := by
    cases hl : E'.left
    · refine ⟨xr, hne_s xr hcr, ⟨fun h => absurd h (by decide), fun _ => hlenF hl⟩, fun _ => ?_,
        fun h => absurd h (by decide)⟩
      rw [← hxr]; exact hmemLo _ (by omega)
    · refine ⟨xl, hne_s xl hcl, ⟨fun _ => hlenT hl, fun h => absurd h (by decide)⟩, fun h => absurd h (by decide),
        fun _ => ?_⟩
      rw [← hm0]; exact hmemHi _ le_rfl hm0K
  have hTnu : nu (τ T) = 1 := by
    refine (hnu T hTs ?_).1
    cases hl : E.left
    · exact Or.inl (hTa.2 hl)
    · exact Or.inr (hTa.1 hl)
  have hSnu : nu (τ S) = 1 := by
    refine (hnu S hSs ?_).1
    cases hl : E'.left
    · exact Or.inr (hSa.2 hl)
    · exact Or.inl (hSa.1 hl)
  have hq : ∑ x ∈ A', nu (τ x) = if E'.left = E.left then 0 else 1 := by
    have hsplit : ∑ x ∈ A', nu (τ x) + ∑ x ∈ B', nu (τ x) = 2 := by
      rw [← Finset.sum_union hAB, hABu, hnutot]
    have hTle : 1 ≤ ∑ x ∈ B', nu (τ x) :=
      hTnu ▸ Finset.single_le_sum (f := fun x => nu (τ x)) (fun _ _ => Nat.zero_le _) hTB
    by_cases hsame : E'.left = E.left
    · rw [if_pos hsame]
      have hSB : S ∈ B' := by
        cases hl : E.left
        · simp only [hB', hl, Bool.false_eq_true, if_false]; exact hSL (hsame.trans hl)
        · simp only [hB', hl, if_true]; exact hSH (hsame.trans hl)
      have hST : S ≠ T := by
        intro h
        have hboth : nsq (F.p T) = slen D 0 ^ 2 ∧ nsq (F.q T) = slen D 0 ^ 2 := by
          cases hl : E.left
          · exact ⟨hTa.2 hl, h ▸ hSa.2 (hsame.trans hl)⟩
          · exact ⟨h ▸ hSa.1 (hsame.trans hl), hTa.1 hl⟩
        exact (hnu T hTs (Or.inl hboth.1)).2 hboth
      have : ∑ x ∈ ({S, T} : Finset _), nu (τ x) ≤ ∑ x ∈ B', nu (τ x) := by
        refine Finset.sum_le_sum_of_subset ?_
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact hSB
        · rw [Finset.mem_singleton.mp hx]; exact hTB
      rw [Finset.sum_pair hST, hSnu, hTnu] at this
      omega
    · rw [if_neg hsame]
      have hSA : S ∈ A' := by
        cases hl : E.left
        · have : E'.left = true := by
            cases h' : E'.left
            · exact absurd (h'.trans hl.symm) hsame
            · rfl
          simp only [hA', hl, Bool.false_eq_true, if_false]; exact hSH this
        · have : E'.left = false := by
            cases h' : E'.left
            · rfl
            · exact absurd (h'.trans hl.symm) hsame
          simp only [hA', hl, if_true]; exact hSL this
      have : 1 ≤ ∑ x ∈ A', nu (τ x) :=
        hSnu ▸ Finset.single_le_sum (f := fun x => nu (τ x)) (fun _ _ => Nat.zero_le _) hSA
      omega
  -- assembly
  have hAsub : A' ⊆ Finset.univ.erase s := hABu ▸ Finset.subset_union_left
  set Θ := ∑ x ∈ A', w x with hΘ
  have hΘpos : 0 < Θ ∧ Θ < Real.pi := by
    rw [hsumA]; split_ifs
    · exact ⟨hΦm0pos, hΦm0lt⟩
    · exact ⟨by linarith, by linarith⟩
  have hsgΘ : (E.sg = 1 ∧ E.left = true) ∨ (E.sg = -1 ∧ E.left = false) := by
    unfold EdgeD.sg
    cases hl : E.left <;> simp
  have hUd'' : U E'.d = U E.d * exp (((E.sg * Θ : ℝ) : ℂ) * I) := by
    rcases hsgΘ with ⟨h1, hl⟩ | ⟨h1, hl⟩
    · have : Θ = Φ m0 := by rw [hsumA, if_pos hl]
      rw [hUd', h1, one_mul, this, (hkT hl).1]
    · have : Θ = Real.pi - Φ m0 := by rw [hsumA, if_neg (by rw [hl]; decide)]
      have ee : U e = -U E.d := by rw [(hkF hl).1, U_neg]
      rw [hUd', h1, this, ee]
      have : exp (((-1 * (Real.pi - Φ m0) : ℝ) : ℂ) * I) = -exp ((Φ m0 : ℝ) * I) := by
        have e2 : ((-1 * (Real.pi - Φ m0) : ℝ) : ℂ) * I = (Φ m0 : ℝ) * I - (Real.pi : ℂ) * I := by push_cast; ring
        rw [e2, exp_sub, exp_pi_mul_I]; ring
      rw [this]; ring
  have hrange : E.sg * Θ ∈ Set.Ioc (-Real.pi) Real.pi := by
    rcases hsgΘ with ⟨h1, -⟩ | ⟨h1, -⟩ <;> rw [h1] <;> constructor <;> linarith [hΘpos.1, hΘpos.2, Real.pi_pos]
  have harg : arg (cz E'.d / cz E.d) = E.sg * Θ := by
    have hdn : 0 < ‖cz E.d‖ := norm_pos_iff.2 (cz_ne E.hd)
    have hd'n : 0 < ‖cz E'.d‖ := norm_pos_iff.2 (cz_ne E'.hd)
    have hUd0 : U E.d ≠ 0 := by
      intro h
      have := norm_U E.hd
      rw [h, norm_zero] at this; exact zero_ne_one this
    have : cz E'.d / cz E.d = ((‖cz E'.d‖ / ‖cz E.d‖ : ℝ) : ℂ) * exp (((E.sg * Θ : ℝ) : ℂ) * I) := by
      have a1 : cz E'.d = ((‖cz E'.d‖ : ℝ) : ℂ) * (U E.d * exp (((E.sg * Θ : ℝ) : ℂ) * I)) := by
        rw [← hUd'']; exact cz_eq_U E'.hd
      have a2 : cz E.d = ((‖cz E.d‖ : ℝ) : ℂ) * U E.d := cz_eq_U E.hd
      have hb0 : ((‖cz E.d‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hdn.ne'
      rw [div_eq_iff (cz_ne E.hd), ofReal_div]
      generalize ‖cz E'.d‖ = a at a1 ⊢
      generalize hb : ‖cz E.d‖ = b at a2 hb0 ⊢
      rw [a1, a2]
      field_simp
    rw [this, arg_real_mul _ (div_pos hd'n hdn), exp_mul_I, arg_cos_add_sin_mul_I hrange]
  have hcrs : 0 < E.sg * crs E.d E'.d := by
    have h0 : U E.d = U E.d * exp (((0 : ℝ) : ℂ) * I) := by simp
    rw [crs_angle E.hd E'.hd (norm_U E.hd) h0 hUd'', sub_zero]
    have hdn : 0 < ‖cz E.d‖ := norm_pos_iff.2 (cz_ne E.hd)
    have hd'n : 0 < ‖cz E'.d‖ := norm_pos_iff.2 (cz_ne E'.hd)
    have hsin : 0 < Real.sin Θ := Real.sin_pos_of_pos_of_lt_pi hΘpos.1 hΘpos.2
    have : E.sg * Real.sin (E.sg * Θ) = Real.sin Θ := by
      rcases hsgΘ with ⟨h1, -⟩ | ⟨h1, -⟩ <;> rw [h1]
      · simp
      · rw [neg_one_mul, neg_one_mul, Real.sin_neg, neg_neg]
    have e3 : E.sg * (‖cz E.d‖ * ‖cz E'.d‖ * Real.sin (E.sg * Θ)) =
        ‖cz E.d‖ * ‖cz E'.d‖ * (E.sg * Real.sin (E.sg * Θ)) := by ring
    rw [e3, this]
    positivity
  -- the cones
  have hconeLo : ∀ l, l < m0 → ∀ z : V2, inInt (F.p (c l)) (F.q (c l)) z → 0 < crs e z ∧ 0 < crs z E'.d := by
    intro l hl z hz
    have hlK : l < K := by omega
    obtain ⟨a, b, ha, hb, hcomb⟩ := cone_comb (hcpos l hlK) hz
    have hUp := (hU l hlK).1
    have hUq := (hU l hlK).2
    have h0 : U e = U e * exp (((0 : ℝ) : ℂ) * I) := by simp
    have a1 : 0 ≤ Φ l := hΦ0 ▸ hΦmono.monotone (Nat.zero_le l)
    have a2 : Φ l < Φ (l + 1) := hΦmono (Nat.lt_succ_self l)
    have a3 : Φ (l + 1) ≤ Φ m0 := hΦmono.monotone hl
    have np : 0 < ‖cz (F.p (c l))‖ := norm_pos_iff.2 (cz_ne (hpne l hlK).1)
    have nq : 0 < ‖cz (F.q (c l))‖ := norm_pos_iff.2 (cz_ne (hpne l hlK).2)
    have ne' : 0 < ‖cz e‖ := norm_pos_iff.2 (cz_ne he0)
    have nd' : 0 < ‖cz E'.d‖ := norm_pos_iff.2 (cz_ne E'.hd)
    constructor
    · rw [(hcomb e).1, crs_angle he0 (hpne l hlK).1 hUe h0 hUp, crs_angle he0 (hpne l hlK).2 hUe h0 hUq, sub_zero, sub_zero]
      have s1 : 0 ≤ Real.sin (Φ l) := Real.sin_nonneg_of_nonneg_of_le_pi a1 (by linarith)
      have s2 : 0 < Real.sin (Φ (l + 1)) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      exact add_pos_of_nonneg_of_pos (mul_nonneg ha.le (mul_nonneg (mul_nonneg ne'.le np.le) s1))
        (mul_pos hb (mul_pos (mul_pos ne' nq) s2))
    · rw [(hcomb E'.d).2, crs_angle (hpne l hlK).1 E'.hd hUe hUp hUd', crs_angle (hpne l hlK).2 E'.hd hUe hUq hUd']
      have s1 : 0 < Real.sin (Φ m0 - Φ l) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      have s2 : 0 ≤ Real.sin (Φ m0 - Φ (l + 1)) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
      exact add_pos_of_pos_of_nonneg (mul_pos ha (mul_pos (mul_pos np nd') s1))
        (mul_nonneg hb.le (mul_nonneg (mul_nonneg nq.le nd'.le) s2))
  have hconeHi : ∀ l, m0 ≤ l → l < K → ∀ z : V2, inInt (F.p (c l)) (F.q (c l)) z → 0 < crs E'.d z ∧ 0 < crs e z := by
    intro l hl hlK z hz
    obtain ⟨a, b, ha, hb, hcomb⟩ := cone_comb (hcpos l hlK) hz
    have hUp := (hU l hlK).1
    have hUq := (hU l hlK).2
    have h0 : U e = U e * exp (((0 : ℝ) : ℂ) * I) := by simp
    have a1 : Φ m0 ≤ Φ l := hΦmono.monotone hl
    have a2 : Φ l < Φ (l + 1) := hΦmono (Nat.lt_succ_self l)
    have a3 : Φ (l + 1) ≤ Real.pi := hΦle _ (by omega)
    have np : 0 < ‖cz (F.p (c l))‖ := norm_pos_iff.2 (cz_ne (hpne l hlK).1)
    have nq : 0 < ‖cz (F.q (c l))‖ := norm_pos_iff.2 (cz_ne (hpne l hlK).2)
    have ne' : 0 < ‖cz e‖ := norm_pos_iff.2 (cz_ne he0)
    have nd' : 0 < ‖cz E'.d‖ := norm_pos_iff.2 (cz_ne E'.hd)
    constructor
    · rw [(hcomb E'.d).1, crs_angle E'.hd (hpne l hlK).1 hUe hUd' hUp, crs_angle E'.hd (hpne l hlK).2 hUe hUd' hUq]
      have s1 : 0 ≤ Real.sin (Φ l - Φ m0) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
      have s2 : 0 < Real.sin (Φ (l + 1) - Φ m0) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      exact add_pos_of_nonneg_of_pos (mul_nonneg ha.le (mul_nonneg (mul_nonneg nd'.le np.le) s1))
        (mul_pos hb (mul_pos (mul_pos nd' nq) s2))
    · rw [(hcomb e).1, crs_angle he0 (hpne l hlK).1 hUe h0 hUp, crs_angle he0 (hpne l hlK).2 hUe h0 hUq, sub_zero, sub_zero]
      have s1 : 0 < Real.sin (Φ l) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      have s2 : 0 ≤ Real.sin (Φ (l + 1)) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) a3
      exact add_pos_of_pos_of_nonneg (mul_pos ha (mul_pos (mul_pos ne' np) s1))
        (mul_nonneg hb.le (mul_nonneg (mul_nonneg ne'.le nq.le) s2))
  have hInC : ∀ x : AtV D.toRegionDissection H, x ≠ s → ∀ P : V2 → Prop,
      (∀ z, inInt (F.p x) (F.q x) z → P z) → InCones D H x.1 P := by
    intro x hx P hP
    obtain ⟨k, hk⟩ := hvert x hx
    obtain ⟨kk, fl, hkk, hp, hq'⟩ := spec_corner_data (F.hspec x) ⟨k, hk⟩
    obtain ⟨l, hl, hcl'⟩ := hidx_of x hx
    set z : Plane := ((D.tile x.1).pts (armP kk fl) - H) + ((D.tile x.1).pts (armQ kk fl) - H) with hz
    have ez : toV2 z = ((F.p x).1 + (F.q x).1, (F.p x).2 + (F.q x).2) := by
      rw [hp, hq', hz]; unfold toV2; simp
    have hin : inInt (F.p x) (F.q x) (toV2 z) := ez ▸ mid_inInt (hcl' ▸ hcpos l hl)
    exact ⟨z, hP _ hin, eventually_mem_interior (F.hloc x) hin⟩
  have cneg : ∀ a b : V2, crs (neg2 a) b = -crs a b := fun a b => by unfold crs neg2; ring
  have hcones : ∀ x : AtV D.toRegionDissection H,
      (x ∈ A' → ∀ z, inInt (F.p x) (F.q x) z → 0 < E.sg * crs E.d z ∧ 0 < E.sg * crs z E'.d) ∧
      (x ∈ B' → ∀ z, inInt (F.p x) (F.q x) z → 0 < E.sg * crs E'.d z ∧ 0 < E.sg * crs E.d z) := by
    intro x
    have fromLo : x ∈ Lo → ∀ z, inInt (F.p x) (F.q x) z → 0 < crs e z ∧ 0 < crs z E'.d := by
      intro hx z hz
      obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hx
      exact hconeLo l (Finset.mem_range.mp hl) z hz
    have fromHi : x ∈ Hi → ∀ z, inInt (F.p x) (F.q x) z → 0 < crs E'.d z ∧ 0 < crs e z := by
      intro hx z hz
      obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hx
      rw [Finset.mem_Ico] at hl
      exact hconeHi l hl.1 hl.2 z hz
    have swap : ∀ a b : V2, crs a b = -crs b a := fun a b => by unfold crs; ring
    rcases hsgΘ with ⟨h1, hl⟩ | ⟨h1, hl⟩
    · have ee : e = E.d := (hkT hl).1
      simp only [hA', hB', hl, if_true, h1, one_mul, ← ee]
      exact ⟨fromLo, fromHi⟩
    · have ee : e = neg2 E.d := (hkF hl).1
      simp only [hA', hB', hl, Bool.false_eq_true, if_false, h1, neg_one_mul]
      constructor
      · intro hx z hz
        obtain ⟨u1, u2⟩ := fromHi hx z hz
        rw [ee, cneg] at u2
        rw [swap E'.d z] at u1
        exact ⟨u2, u1⟩
      · intro hx z hz
        obtain ⟨u1, u2⟩ := fromLo hx z hz
        rw [ee, cneg] at u1
        rw [swap z E'.d] at u2
        exact ⟨u2, u1⟩
  refine ⟨A'.image (fun x => x.1), hcrs, ?_, ?_, ?_⟩
  · have hs1 : ∑ i ∈ A'.image (fun x : AtV D.toRegionDissection H => x.1), chiAt D idx H i = ∑ x ∈ A', chi (τ x) := by
      have hinj : Set.InjOn (fun x : AtV D.toRegionDissection H => x.1) (A' : Set (AtV D.toRegionDissection H)) :=
        fun a _ b _ hh => Subtype.ext hh
      refine (Finset.sum_image (g := fun x : AtV D.toRegionDissection H => x.1) (f := fun i => chiAt D idx H i) hinj).trans ?_
      exact Finset.sum_congr rfl fun x hx => hchiAt x (Finset.ne_of_mem_erase (hAsub hx))
    rw [harg, hΘ, hsumτ A' hAsub, hs1, hq]
    split_ifs <;> simp
  · intro i hi
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hi
    exact hInC x (Finset.ne_of_mem_erase (hAsub hx)) _ ((hcones x).1 hx)
  · intro i hi ⟨k, hk⟩
    have hmem : H ∈ (D.tile i).carrier := by rw [← hk]; exact subset_convexHull ℝ _ ⟨k, rfl⟩
    set x : AtV D.toRegionDissection H := ⟨i, hmem⟩ with hx
    have hxs : x ≠ s := by
      intro h
      have : i = s.1 := congrArg (fun z : AtV D.toRegionDissection H => z.1) h
      exact hsvert k (this ▸ hk)
    have hxB : x ∈ B' := by
      have : x ∈ A' ∪ B' := by rw [hABu]; exact Finset.mem_erase.mpr ⟨hxs, Finset.mem_univ _⟩
      rcases Finset.mem_union.mp this with h | h
      · exact absurd (Finset.mem_image.mpr ⟨x, h, rfl⟩) hi
      · exact h
    exact hInC x hxs _ ((hcones x).2 hxB)

end Erdos634.Draft.LaczFormal.Wk106
