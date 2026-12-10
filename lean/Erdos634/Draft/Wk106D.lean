import Erdos634.Draft.Wk106A
import Erdos634.Draft.Wk106C
import Erdos634.Draft.LaczFormalRGIn
import Erdos634.Draft.LaczFormalIIcWN13
import Erdos634.Draft.LaczFormalGraphFour

/-!
# Wk106D: the sides of tiles along a `Gamma_a` edge

Facts used by `Wk106E` and `Wk106F` about an edge of Laczkovich's graph `Gamma_a` (DCG 48 (2012), Sect. 4): the half disk
covered by a tile at an inner point of one of its sides; no point of an edge is interior to a tile; both sides of the whole
segment are covered by tile sides; every point of the edge other than its start (the head included) is an inner point of a tile
side on at least one side (from `NotComb`); no segment of tile sides crosses there; two edges on one line with the same
direction cannot overlap.  `gamma` is not used.

All graph notions are Laczkovich's.  Formalization debt only.  NOTE, UNAUDITED.
-/

open scoped Classical Fin.NatCast
open Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal.Thm21 Erdos634.TilePlacement
  Erdos634.Draft.LaczFormal.RG
open Erdos634.Draft.LaczFormal.Graph (V2 crs dt nsq neg2 Par SecOK inInt inCone toV2 TriStep NotComb RunEnd pt_ext)
open Complex Filter Topology

namespace Erdos634.Draft.LaczFormal.Wk106

variable {N : ℕ}

/-! ## sides of tiles on a line -/

/-- The segment `A -> B` along `d` is a side of the tile `i`, the tile lying left of `d` if `b`, right of `d` if not. -/
def Side (D : CongruentRegionDissection N) (i : Fin N) (d : V2) (b : Bool) (A B : Plane) : Prop :=
  if b then TriStep (D.tile i) d A B else TriStep (D.tile i) (neg2 d) B A

/-- `+1` for left, `-1` for right. -/
def sb (b : Bool) : ℝ := if b then 1 else -1

theorem sb_not (b : Bool) : sb (!b) = -sb b := by cases b <;> simp [sb]

theorem crs_neg2_left (a b : V2) : crs (neg2 a) b = -crs a b := by unfold crs neg2; ring

theorem step_half_disk {T : Tri} {d : V2} {A B : Plane} (hS : TriStep T d A B) {σ : ℝ} (h0 : 0 < σ) (h1 : σ < 1) {w : Plane}
    (hw : 0 < crs d (toV2 w)) : ∀ᶠ r in 𝓝[>] (0 : ℝ), A + σ • (B - A) + r • w ∈ interior T.carrier := by
  obtain ⟨kk, f, g, hk, hf, hfk, hgk, hgf, hpar, hleft⟩ := hS
  obtain ⟨c, hc, hcw⟩ := hpar.smul
  set u : V2 := toV2 (B - A) with hu
  set v : V2 := toV2 (T.pts g - A) with hv
  have hD : 0 < crs u v := by
    have : crs u v = c * crs d v := by rw [hcw]; unfold crs; ring
    rw [this]; exact mul_pos hc hleft
  set α : ℝ := crs (toV2 w) v / crs u v with hα
  set β : ℝ := crs u (toV2 w) / crs u v with hβ
  have hβpos : 0 < β := by
    refine div_pos ?_ hD
    have : crs u (toV2 w) = c * crs d (toV2 w) := by rw [hcw]; unfold crs; ring
    rw [this]; exact mul_pos hc hw
  have e1 : α * u.1 + β * v.1 = (toV2 w).1 := by
    rw [hα, hβ, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hD.ne']; unfold crs; ring
  have e2 : α * u.2 + β * v.2 = (toV2 w).2 := by
    rw [hα, hβ, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hD.ne']; unfold crs; ring
  have hw' : w = α • (B - A) + β • (T.pts g - A) := by
    apply pt_ext
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      exact e1.symm
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      exact e2.symm
  have huniv : (Finset.univ : Finset (Fin 3)) = {kk, f, g} := by
    refine (Finset.eq_univ_of_card _ ?_).symm
    rw [Finset.card_insert_of_notMem, Finset.card_pair hgf.symm]
    · rfl
    · simp [hfk.symm, hgk.symm]
  have sum3 : ∀ {M : Type} [AddCommMonoid M] (F : Fin 3 → M), ∑ j, F j = F kk + (F f + F g) := by
    intro M _ F
    rw [huniv, Finset.sum_insert (by simp [hfk.symm, hgk.symm]), Finset.sum_pair hgf.symm]
  have key : ∀ r : ℝ, 0 < r → 0 < 1 - σ - r * α - r * β → 0 < σ + r * α →
      A + σ • (B - A) + r • w ∈ interior T.carrier := by
    intro r hr p1 p2
    let W : Fin 3 → ℝ := fun j => if j = kk then 1 - σ - r * α - r * β else if j = f then σ + r * α else r * β
    have Wk : W kk = 1 - σ - r * α - r * β := by simp [W]
    have Wf : W f = σ + r * α := by simp [W, hfk]
    have Wg : W g = r * β := by simp [W, hgk, hgf]
    have Wsum : ∑ j, W j = 1 := by rw [sum3, Wk, Wf, Wg]; ring
    have hy : Finset.univ.affineCombination ℝ T.pts W = A + σ • (B - A) + r • w := by
      rw [Finset.affineCombination_eq_linear_combination _ _ _ Wsum, sum3, Wk, Wf, Wg, hk, hf, hw']
      module
    have hcar : T.carrier = convexHull ℝ (Set.range T.basis) := rfl
    rw [hcar, T.basis.interior_convexHull]
    intro j
    rw [← hy]
    have : T.basis.coord j (Finset.univ.affineCombination ℝ T.pts W) = W j :=
      T.basis.coord_apply_combination_of_mem (Finset.mem_univ j) Wsum
    rw [this]
    have : j ∈ ({kk, f, g} : Finset (Fin 3)) := huniv ▸ Finset.mem_univ j
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl | rfl
    · rw [Wk]; exact p1
    · rw [Wf]; exact p2
    · rw [Wg]; exact mul_pos hr hβpos
  have ev1 : ∀ᶠ r in 𝓝 (0 : ℝ), 0 < 1 - σ - r * α - r * β := by
    have hc : Continuous fun r : ℝ => 1 - σ - r * α - r * β := by fun_prop
    have := hc.tendsto 0
    simp only [zero_mul, sub_zero] at this
    exact this.eventually_const_lt (by linarith)
  have ev2 : ∀ᶠ r in 𝓝 (0 : ℝ), 0 < σ + r * α := by
    have hc : Continuous fun r : ℝ => σ + r * α := by fun_prop
    have := hc.tendsto 0
    simp only [zero_mul, add_zero] at this
    exact this.eventually_const_lt h0
  filter_upwards [ev1.filter_mono nhdsWithin_le_nhds, ev2.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
    with r a b hr
  exact key r hr a b

theorem side_half_disk {D : CongruentRegionDissection N} {i : Fin N} {d : V2} {b : Bool} {A B : Plane} (hS : Side D i d b A B)
    {σ : ℝ} (h0 : 0 < σ) (h1 : σ < 1) {w : Plane} (hw : 0 < sb b * crs d (toV2 w)) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), A + σ • (B - A) + r • w ∈ interior (D.tile i).carrier := by
  cases b
  · simp only [Side, Bool.false_eq_true, if_false] at hS
    simp only [sb, Bool.false_eq_true, if_false, neg_one_mul] at hw
    have e : A + σ • (B - A) = B + (1 - σ) • (A - B) := by module
    rw [e]
    exact step_half_disk hS (by linarith) (by linarith) (by rw [crs_neg2_left]; exact hw)
  · simp only [Side, if_true] at hS
    simp only [sb, if_true, one_mul] at hw
    exact step_half_disk hS h0 h1 hw

/-- The two ends of a side are two corners of the tile; the third barycentric coordinate vanishes on it. -/
theorem side_coords {D : CongruentRegionDissection N} {i : Fin N} {d : V2} {b : Bool} {A B : Plane} (hS : Side D i d b A B) :
    ∃ kk f g : Fin 3, f ≠ kk ∧ g ≠ kk ∧ g ≠ f ∧ ((D.tile i).pts kk = A ∧ (D.tile i).pts f = B) ∧
      ∀ σ : ℝ, (D.tile i).basis.coord g (A + σ • (B - A)) = 0 ∧ (D.tile i).basis.coord kk (A + σ • (B - A)) = 1 - σ ∧
        (D.tile i).basis.coord f (A + σ • (B - A)) = σ := by
  have main : ∃ kk f g : Fin 3, f ≠ kk ∧ g ≠ kk ∧ g ≠ f ∧ ((D.tile i).pts kk = A ∧ (D.tile i).pts f = B) := by
    cases b
    · simp only [Side, Bool.false_eq_true, if_false] at hS
      obtain ⟨kk, f, g, hk, hf, hfk, hgk, hgf, -⟩ := hS
      exact ⟨f, kk, g, hfk.symm, hgf, hgk, hf, hk⟩
    · simp only [Side, if_true] at hS
      obtain ⟨kk, f, g, hk, hf, hfk, hgk, hgf, -⟩ := hS
      exact ⟨kk, f, g, hfk, hgk, hgf, hk, hf⟩
  obtain ⟨kk, f, g, hfk, hgk, hgf, hk, hf⟩ := main
  refine ⟨kk, f, g, hfk, hgk, hgf, ⟨hk, hf⟩, fun σ => ?_⟩
  have e : A + σ • (B - A) = AffineMap.lineMap A B σ := by
    rw [AffineMap.lineMap_apply_module']; abel
  have c : ∀ j l : Fin 3, (D.tile i).basis.coord j ((D.tile i).pts l) = if j = l then 1 else 0 := by
    intro j l
    have hb : (D.tile i).pts l = (D.tile i).basis l := rfl
    rw [hb, AffineBasis.coord_apply]
  rw [e]
  refine ⟨?_, ?_, ?_⟩ <;> rw [AffineMap.apply_lineMap, ← hk, ← hf, c, c]
  · rw [if_neg hgk, if_neg hgf]; simp
  · rw [if_pos rfl, if_neg hfk.symm, AffineMap.lineMap_apply_module']; simp; ring
  · rw [if_neg hfk, if_pos rfl, AffineMap.lineMap_apply_module']; simp

/-- No point of a side of a tile is an interior point of any tile. -/
theorem side_not_interior {D : CongruentRegionDissection N} {i : Fin N} {d : V2} {b : Bool} {A B : Plane} (hS : Side D i d b A B)
    {σ : ℝ} (h0 : 0 ≤ σ) (h1 : σ ≤ 1) (m : Fin N) : A + σ • (B - A) ∉ interior (D.tile m).carrier := by
  intro hm
  obtain ⟨kk, f, g, -, -, -, ⟨hk, hf⟩, hco⟩ := side_coords hS
  have hmem : A + σ • (B - A) ∈ (D.tile i).carrier := by
    have a : A ∈ (D.tile i).carrier := by rw [← hk]; exact subset_convexHull ℝ _ ⟨kk, rfl⟩
    have bb : B ∈ (D.tile i).carrier := by rw [← hf]; exact subset_convexHull ℝ _ ⟨f, rfl⟩
    have : A + σ • (B - A) = (1 - σ) • A + σ • B := by module
    rw [this]
    exact (convex_convexHull ℝ _) a bb (by linarith) h0 (by ring)
  by_cases him : m = i
  · subst him
    have hcar : (D.tile m).carrier = convexHull ℝ (Set.range (D.tile m).basis) := rfl
    rw [hcar, (D.tile m).basis.interior_convexHull] at hm
    have := hm g
    rw [(hco σ).1] at this
    exact lt_irrefl _ this
  · have hne : (interior (D.tile i).carrier).Nonempty := by
      have hcar : (D.tile i).carrier = convexHull ℝ (Set.range (D.tile i).basis) := rfl
      rw [hcar, interior_convexHull_nonempty_iff_affineSpan_eq_top]
      exact (D.tile i).basis.tot
    have hcl : A + σ • (B - A) ∈ closure (interior (D.tile i).carrier) := by
      rw [(show Convex ℝ (D.tile i).carrier from convex_convexHull ℝ _).closure_interior_eq_closure_of_nonempty_interior hne]
      exact subset_closure hmem
    obtain ⟨y, y1, y2⟩ := mem_closure_iff.mp hcl _ isOpen_interior hm
    exact Set.disjoint_left.mp (D.interiors_disjoint (Ne.symm him)) y2 y1

/-- Two tiles with sides on the same side of one line which share an inner point have sides of the same length. -/
theorem side_len_eq {D : CongruentRegionDissection N} {i i' : Fin N} {d : V2} {b : Bool} {A B A' B' : Plane}
    (hd : d ≠ 0) (h : Side D i d b A B) (h' : Side D i' d b A' B') {σ σ' : ℝ} (h0 : 0 < σ) (h1 : σ < 1) (h0' : 0 < σ')
    (h1' : σ' < 1) (e : A + σ • (B - A) = A' + σ' • (B' - A')) : dist A B = dist A' B' := by
  -- a vector strictly on the side `b`
  set w : Plane := sb b • (!₂[-d.2, d.1] : Plane) with hw
  have hwpos : 0 < sb b * crs d (toV2 w) := by
    have : crs d (toV2 w) = sb b * (d.1 ^ 2 + d.2 ^ 2) := by
      rw [hw]; unfold crs toV2; simp; ring
    rw [this]
    have hs : sb b * sb b = 1 := by cases b <;> simp [sb]
    have : sb b * (sb b * (d.1 ^ 2 + d.2 ^ 2)) = d.1 ^ 2 + d.2 ^ 2 := by rw [← mul_assoc, hs, one_mul]
    rw [this]
    have : d.1 ≠ 0 ∨ d.2 ≠ 0 := by
      by_contra hh
      push Not at hh
      exact hd (Prod.ext hh.1 hh.2)
    rcases this with h | h <;> positivity
  have a := side_half_disk h h0 h1 hwpos
  have a' := side_half_disk h' h0' h1' hwpos
  rw [← e] at a'
  obtain ⟨r, r1, r2⟩ := (a.and a').exists
  have hii : i = i' := by
    by_contra hne
    exact Set.disjoint_left.mp (D.interiors_disjoint hne) r1 r2
  subst hii
  obtain ⟨kk, f, g, hfk, hgk, hgf, ⟨hk, hf⟩, hco⟩ := side_coords h
  obtain ⟨kk', f', g', hfk', hgk', hgf', ⟨hk', hf'⟩, hco'⟩ := side_coords h'
  have hg : g' = g := by
    have z : (D.tile i).basis.coord g' (A + σ • (B - A)) = 0 := by rw [e]; exact (hco' σ').1
    have all : g' = kk ∨ g' = f ∨ g' = g := by
      have key : ∀ a b c x : Fin 3, b ≠ a → c ≠ a → c ≠ b → x = a ∨ x = b ∨ x = c := by decide
      exact key kk f g g' hfk hgk hgf
    rcases all with c | c | c
    · rw [c, (hco σ).2.1] at z; linarith
    · rw [c, (hco σ).2.2] at z; linarith
    · exact c
  have pair : (kk' = kk ∧ f' = f) ∨ (kk' = f ∧ f' = kk) := by
    rw [hg] at hgk' hgf'
    have key : ∀ a b c x y : Fin 3, b ≠ a → c ≠ a → c ≠ b → y ≠ x → c ≠ x → c ≠ y →
        (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by decide
    exact key kk f g kk' f' hfk hgk hgf hfk' hgk' hgf'
  rcases pair with ⟨c1, c2⟩ | ⟨c1, c2⟩
  · rw [← hk, ← hf, ← hk', ← hf', c1, c2]
  · rw [← hk, ← hf, ← hk', ← hf', c1, c2, dist_comm]

/-! ## what an edge of `Gamma_a` provides -/

/-- The point of the line of the edge at parameter `s`, in units of the direction. -/
theorem param_point {X H P : Plane} {d : V2} {T s : ℝ} (hT : 0 < T) (hH : toV2 (H - X) = (T * d.1, T * d.2))
    (hP : toV2 (P - X) = (s * d.1, s * d.2)) : P = X + (s / T) • (H - X) := by
  have h1 := congrArg Prod.fst hH
  have h2 := congrArg Prod.snd hH
  have p1 := congrArg Prod.fst hP
  have p2 := congrArg Prod.snd hP
  simp only [toV2, PiLp.sub_apply] at h1 h2 p1 p2
  apply pt_ext
  · simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    rw [h1, ← mul_assoc, div_mul_cancel₀ s hT.ne', ← p1]; ring
  · simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    rw [h2, ← mul_assoc, div_mul_cancel₀ s hT.ne', ← p2]; ring

theorem toV2_param {X H : Plane} {d : V2} {T s : ℝ} (hT : 0 < T) (hH : toV2 (H - X) = (T * d.1, T * d.2)) :
    toV2 (X + (s / T) • (H - X) - X) = (s * d.1, s * d.2) := by
  have h1 := congrArg Prod.fst hH
  have h2 := congrArg Prod.snd hH
  simp only [toV2, PiLp.sub_apply] at h1 h2
  rw [add_sub_cancel_left]
  unfold toV2
  ext
  · simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    rw [h1, ← mul_assoc, div_mul_cancel₀ s hT.ne']
  · simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    rw [h2, ← mul_assoc, div_mul_cancel₀ s hT.ne']

/-- A cover step in barycentric form. -/
theorem step_point {X H P A B : Plane} {d : V2} {T s t0 t1 : ℝ} (hT : 0 < T) (hH : toV2 (H - X) = (T * d.1, T * d.2))
    (hA : toV2 (A - X) = (t0 * d.1, t0 * d.2)) (hB : toV2 (B - X) = (t1 * d.1, t1 * d.2))
    (hP : toV2 (P - X) = (s * d.1, s * d.2)) (h01 : t0 < t1) : P = A + ((s - t0) / (t1 - t0)) • (B - A) := by
  have e0 := param_point hT hH hA
  have e1 := param_point hT hH hB
  have es := param_point hT hH hP
  have hne : t1 - t0 ≠ 0 := by linarith
  rw [es, e0, e1]
  have : (X + (t1 / T) • (H - X)) - (X + (t0 / T) • (H - X)) = ((t1 - t0) / T) • (H - X) := by
    rw [sub_div]; module
  rw [this, smul_smul, add_assoc, ← add_smul]
  congr 2
  field_simp
  ring

/-- The walks of an edge: the all-`a` run from `X` to `H` and the two divisions of the whole segment from `X` to `Y`. -/
theorem edge_walks {D : CongruentRegionDissection N} {X H : Plane} (E : EdgeD D X H) :
    ∃ T TY : ℝ, 0 < T ∧ T < TY ∧ toV2 (H - X) = (T * E.d.1, T * E.d.2) ∧
      toV2 (E.Y - X) = (TY * E.d.1, TY * E.d.2) := by
  have run : ∀ L : List (Fin N × Plane × Plane), RunEnd (slen D 0) L H →
      ∃ P e0 Q, L = P ++ e0 :: Q ∧ P ≠ [] ∧ e0.2.1 = H := by
    intro L h
    obtain ⟨P, e0, Q, h1, h2, h3, h4, h5⟩ := h
    exact ⟨P, e0, Q, h1, h2, h5.symm⟩
  cases hl : E.left
  · obtain ⟨P, e0, Q, hdec, hne, he⟩ := run _ (E.hrunF hl).1
    obtain ⟨w1, w2⟩ := RG.walkR_split E.W2 hdec
    rw [he] at w1 w2
    obtain ⟨T, -, hT, hTp⟩ := RG.walkR_progress w1
    obtain ⟨T', -, hT', hTp'⟩ := RG.walkR_progress w2
    refine ⟨T, T + T', hTp hne, by linarith [hTp' (by simp)], hT, ?_⟩
    have : E.Y - X = (E.Y - H) + (H - X) := by abel
    rw [this]
    have a1 := congrArg Prod.fst hT
    have a2 := congrArg Prod.snd hT
    have b1 := congrArg Prod.fst hT'
    have b2 := congrArg Prod.snd hT'
    simp only [toV2, PiLp.sub_apply] at a1 a2 b1 b2
    unfold toV2
    ext <;> simp only [PiLp.add_apply, PiLp.sub_apply]
    · rw [b1, a1]; ring
    · rw [b2, a2]; ring
  · obtain ⟨P, e0, Q, hdec, hne, he⟩ := run _ (E.hrunT hl).1
    obtain ⟨w1, w2⟩ := RG.walkT_split E.W1 hdec
    rw [he] at w1 w2
    obtain ⟨T, -, hT, hTp⟩ := RG.walkT_progress w1
    obtain ⟨T', -, hT', hTp'⟩ := RG.walkT_progress w2
    refine ⟨T, T + T', hTp hne, by linarith [hTp' (by simp)], hT, ?_⟩
    have : E.Y - X = (E.Y - H) + (H - X) := by abel
    rw [this]
    have a1 := congrArg Prod.fst hT
    have a2 := congrArg Prod.snd hT
    have b1 := congrArg Prod.fst hT'
    have b2 := congrArg Prod.snd hT'
    simp only [toV2, PiLp.sub_apply] at a1 a2 b1 b2
    unfold toV2
    ext <;> simp only [PiLp.add_apply, PiLp.sub_apply]
    · rw [b1, a1]; ring
    · rw [b2, a2]; ring

/-- Both sides of the segment are covered: half-open steps. -/
theorem edge_cover {D : CongruentRegionDissection N} {X H : Plane} (E : EdgeD D X H) {TY : ℝ}
    (hY : toV2 (E.Y - X) = (TY * E.d.1, TY * E.d.2)) (b : Bool) {s : ℝ} (h0 : 0 ≤ s) (h1 : s < TY) :
    ∃ i A B, ∃ t0 t1 : ℝ, Side D i E.d b A B ∧ toV2 (A - X) = (t0 * E.d.1, t0 * E.d.2) ∧
      toV2 (B - X) = (t1 * E.d.1, t1 * E.d.2) ∧ t0 ≤ s ∧ s < t1 := by
  cases b
  · obtain ⟨e, he, t0, t1, a, b', c, d'⟩ := RG.walkR_cover E.W2 hY E.hd s h0 h1
    exact ⟨e.1, e.2.1, e.2.2, t0, t1, by
      simpa only [Side, Bool.false_eq_true, if_false] using RG.walkR_mem_step E.W2 e he, a, b', c, d'⟩
  · obtain ⟨e, he, t0, t1, a, b', c, d'⟩ := RG.walkT_cover E.W1 hY E.hd s h0 h1
    exact ⟨e.1, e.2.1, e.2.2, t0, t1, by
      simpa only [Side, if_true] using RG.walkT_mem_step E.W1 e he, a, b', c, d'⟩

/-- Both sides of the segment are covered: steps closed at the far end. -/
theorem edge_cover' {D : CongruentRegionDissection N} {X H : Plane} (E : EdgeD D X H) {TY : ℝ}
    (hY : toV2 (E.Y - X) = (TY * E.d.1, TY * E.d.2)) (b : Bool) {s : ℝ} (h0 : 0 < s) (h1 : s ≤ TY) :
    ∃ i A B, ∃ t0 t1 : ℝ, Side D i E.d b A B ∧ toV2 (A - X) = (t0 * E.d.1, t0 * E.d.2) ∧
      toV2 (B - X) = (t1 * E.d.1, t1 * E.d.2) ∧ t0 < s ∧ s ≤ t1 := by
  cases b
  · obtain ⟨e, he, t0, t1, a, b', c, d'⟩ := RG.walkR_cover' E.W2 hY E.hd s h0 h1
    exact ⟨e.1, e.2.1, e.2.2, t0, t1, by
      simpa only [Side, Bool.false_eq_true, if_false] using RG.walkR_mem_step E.W2 e he, a, b', c, d'⟩
  · obtain ⟨e, he, t0, t1, a, b', c, d'⟩ := RG.walkT_cover' E.W1 hY E.hd s h0 h1
    exact ⟨e.1, e.2.1, e.2.2, t0, t1, by
      simpa only [Side, if_true] using RG.walkT_mem_step E.W1 e he, a, b', c, d'⟩

/-- No point of the segment of an edge is an interior point of a tile. -/
theorem edge_not_interior {D : CongruentRegionDissection N} {X H : Plane} (E : EdgeD D X H) {Q : Plane}
    (hQ : Q ∈ segment ℝ X H) (m : Fin N) : Q ∉ interior (D.tile m).carrier := by
  obtain ⟨T, TY, hT, hTY, hH, hY⟩ := edge_walks E
  rw [segment_eq_image'] at hQ
  obtain ⟨τ, ⟨t0', t1'⟩, rfl⟩ := hQ
  have hs0 : 0 ≤ τ * T := mul_nonneg t0' hT.le
  have hs1 : τ * T < TY := lt_of_le_of_lt (by nlinarith) hTY
  show X + τ • (H - X) ∉ interior (D.tile m).carrier
  obtain ⟨i, A, B, t0, t1, hS, hA, hB, c0, c1⟩ := edge_cover E hY true hs0 hs1
  have hP : toV2 (X + τ • (H - X) - X) = (τ * T * E.d.1, τ * T * E.d.2) := by
    have := toV2_param (s := τ * T) hT hH
    rwa [mul_div_cancel_right₀ τ hT.ne'] at this
  have h01 : t0 < t1 := lt_of_le_of_lt c0 c1
  rw [step_point hT hH hA hB hP h01]
  refine side_not_interior hS (div_nonneg (by linarith) (by linarith)) ?_ m
  rw [div_le_one (by linarith)]; linarith

theorem walkT_nil_eq {D : RegionDissection N} {d : V2} {X Y : Plane} (W : RG.WalkT D d X Y []) : X = Y := by
  cases W; rfl

theorem walkR_nil_eq {D : RegionDissection N} {d : V2} {X Y : Plane} (W : RG.WalkR D d X Y []) : X = Y := by
  cases W; rfl

theorem walkT_end {D : RegionDissection N} {d : V2} {X Y Z : Plane} {L : List (Fin N × Plane × Plane)}
    (W : RG.WalkT D d X Z L) (e : Y = Z) : RG.WalkT D d X Y L := e ▸ W

theorem walkR_end {D : RegionDissection N} {d : V2} {X Y Z : Plane} {L : List (Fin N × Plane × Plane)}
    (W : RG.WalkR D d X Z L) (e : Y = Z) : RG.WalkR D d X Y L := e ▸ W

/-- Every point of the segment other than `X`, including the head `H`, is an inner point of a side of some tile. -/
theorem edge_inner {D : CongruentRegionDissection N} {idx : Fin N → Equiv.Perm (Fin 3)}
    (hidx : ∀ i k k', dist ((D.tile i).pts k) ((D.tile i).pts k') = dist (D.model.pts (idx i k)) (D.model.pts (idx i k')))
    (hnc : NotComb (slen D 0) (slen D 1) (slen D 2)) {X H : Plane} (E : EdgeD D X H) {τ : ℝ} (h0 : 0 < τ) (h1 : τ ≤ 1) :
    ∃ i b A B, ∃ σ : ℝ, Side D i E.d b A B ∧ 0 < σ ∧ σ < 1 ∧ X + τ • (H - X) = A + σ • (B - A) := by
  obtain ⟨T, TY, hT, hTY, hH, hY⟩ := edge_walks E
  set Q := X + τ • (H - X) with hQ
  set s := τ * T with hs
  have hs0 : 0 < s := mul_pos h0 hT
  have hsT : s ≤ T := by nlinarith
  have hsTY : s < TY := lt_of_le_of_lt hsT hTY
  have hP : toV2 (Q - X) = (s * E.d.1, s * E.d.2) := by
    have := toV2_param (s := s) hT hH
    rwa [hs, mul_div_cancel_right₀ τ hT.ne'] at this
  have hQX : Q ≠ X := by
    intro h
    rw [h, sub_self] at hP
    have a := congrArg Prod.fst hP
    have b := congrArg Prod.snd hP
    simp only [toV2, PiLp.zero_apply] at a b
    exact E.hd (Prod.ext ((mul_eq_zero.mp a.symm).resolve_left hs0.ne') ((mul_eq_zero.mp b.symm).resolve_left hs0.ne'))
  -- a step of either side which contains `s`, either as inner point or at its tail
  have done : ∀ (i : Fin N) (b : Bool) (A B : Plane) (t0 t1 : ℝ), Side D i E.d b A B →
      toV2 (A - X) = (t0 * E.d.1, t0 * E.d.2) → toV2 (B - X) = (t1 * E.d.1, t1 * E.d.2) → t0 < s → s < t1 →
      ∃ i b A B, ∃ σ : ℝ, Side D i E.d b A B ∧ 0 < σ ∧ σ < 1 ∧ Q = A + σ • (B - A) := by
    intro i b A B t0 t1 hS hA hB c0 c1
    refine ⟨i, b, A, B, (s - t0) / (t1 - t0), hS, div_pos (by linarith) (by linarith), ?_,
      step_point hT hH hA hB hP (by linarith)⟩
    rw [div_lt_one (by linarith)]; linarith
  have tail : ∀ (A : Plane) (t0 : ℝ), toV2 (A - X) = (t0 * E.d.1, t0 * E.d.2) → t0 = s → A = Q := by
    intro A t0 hA e
    rw [param_point hT hH hA, param_point hT hH hP, e]
  -- a prefix of the other side ending at `Q` starts with a non-`a` side
  cases hl : E.left
  · -- run on the right, other side left
    obtain ⟨e, he, t0, t1, a, b, c0, c1⟩ := RG.walkT_cover E.W1 hY E.hd s hs0.le hsTY
    have hSe : Side D e.1 E.d true e.2.1 e.2.2 := by simpa only [Side, if_true] using RG.walkT_mem_step E.W1 e he
    rcases lt_or_eq_of_le c0 with hlt | heq
    · exact done _ _ _ _ _ _ hSe a b hlt c1
    have heQ : e.2.1 = Q := tail _ _ a heq
    obtain ⟨P, Pq, hPQ⟩ := List.append_of_mem he
    obtain ⟨hpre, -⟩ := RG.walkT_split E.W1 hPQ
    rw [heQ] at hpre
    have hPne : P ≠ [] := by
      rintro rfl
      exact hQX (by first | exact (walkT_nil_eq hpre).symm | exact (walkR_nil_eq hpre).symm)
    obtain ⟨p1, P', hP1⟩ := List.exists_cons_of_ne_nil hPne
    have hhead : dist p1.2.1 p1.2.2 ≠ slen D 0 := by
      apply (E.hrunF hl).2 p1
      rw [hPQ, hP1]; simp
    obtain ⟨Pr, e0, Qr, hdec, hne, hall, -, he0⟩ := (E.hrunF hl).1
    obtain ⟨wr0, -⟩ := RG.walkR_split E.W2 hdec
    have wr := walkR_end wr0 he0
    rcases lt_or_eq_of_le hsT with hlt | heqT
    · obtain ⟨e', he', u0, u1, a', b', d0, d1⟩ := RG.walkR_cover wr hH E.hd s hs0.le hlt
      have hSe' : Side D e'.1 E.d false e'.2.1 e'.2.2 := by
        simpa only [Side, Bool.false_eq_true, if_false] using RG.walkR_mem_step wr e' he'
      rcases lt_or_eq_of_le d0 with hlt' | heq'
      · exact done _ _ _ _ _ _ hSe' a' b' hlt' d1
      exfalso
      have heQ' : e'.2.1 = Q := tail _ _ a' heq'
      obtain ⟨P2, Q2, hPQ2⟩ := List.append_of_mem he'
      obtain ⟨hpre2, -⟩ := RG.walkR_split wr hPQ2
      rw [heQ'] at hpre2
      exact RG.abc_contra' D idx hidx hnc hpre hpre2 (fun x hx => hall x (by rw [hPQ2]; exact List.mem_append_left _ hx))
        hP1 hhead
    · exfalso
      have : H = Q := by
        refine tail H s ?_ rfl
        rw [heqT]; exact hH
      exact RG.abc_contra' D idx hidx hnc hpre (walkR_end wr this.symm) hall hP1 hhead
  · -- run on the left, other side right
    obtain ⟨e, he, t0, t1, a, b, c0, c1⟩ := RG.walkR_cover E.W2 hY E.hd s hs0.le hsTY
    have hSe : Side D e.1 E.d false e.2.1 e.2.2 := by
      simpa only [Side, Bool.false_eq_true, if_false] using RG.walkR_mem_step E.W2 e he
    rcases lt_or_eq_of_le c0 with hlt | heq
    · exact done _ _ _ _ _ _ hSe a b hlt c1
    have heQ : e.2.1 = Q := tail _ _ a heq
    obtain ⟨P, Pq, hPQ⟩ := List.append_of_mem he
    obtain ⟨hpre, -⟩ := RG.walkR_split E.W2 hPQ
    rw [heQ] at hpre
    have hPne : P ≠ [] := by
      rintro rfl
      exact hQX (by first | exact (walkT_nil_eq hpre).symm | exact (walkR_nil_eq hpre).symm)
    obtain ⟨p1, P', hP1⟩ := List.exists_cons_of_ne_nil hPne
    have hhead : dist p1.2.1 p1.2.2 ≠ slen D 0 := by
      apply (E.hrunT hl).2 p1
      rw [hPQ, hP1]; simp
    obtain ⟨Pr, e0, Qr, hdec, hne, hall, -, he0⟩ := (E.hrunT hl).1
    obtain ⟨wr0, -⟩ := RG.walkT_split E.W1 hdec
    have wr := walkT_end wr0 he0
    rcases lt_or_eq_of_le hsT with hlt | heqT
    · obtain ⟨e', he', u0, u1, a', b', d0, d1⟩ := RG.walkT_cover wr hH E.hd s hs0.le hlt
      have hSe' : Side D e'.1 E.d true e'.2.1 e'.2.2 := by
        simpa only [Side, if_true] using RG.walkT_mem_step wr e' he'
      rcases lt_or_eq_of_le d0 with hlt' | heq'
      · exact done _ _ _ _ _ _ hSe' a' b' hlt' d1
      exfalso
      have heQ' : e'.2.1 = Q := tail _ _ a' heq'
      obtain ⟨P2, Q2, hPQ2⟩ := List.append_of_mem he'
      obtain ⟨hpre2, -⟩ := RG.walkT_split wr hPQ2
      rw [heQ'] at hpre2
      exact RG.abc_contra D idx hidx hnc hpre2 hpre (fun x hx => hall x (by rw [hPQ2]; exact List.mem_append_left _ hx))
        hP1 hhead
    · exfalso
      have : H = Q := by
        refine tail H s ?_ rfl
        rw [heqT]; exact hH
      exact RG.abc_contra D idx hidx hnc (walkT_end wr this.symm) hpre hall hP1 hhead

/-- A tile with an inner side point at `Q` lets no segment of tile sides cross the line there. -/
theorem through {D : CongruentRegionDissection N} {i : Fin N} {d : V2} {b : Bool} {A B Q : Plane} (hS : Side D i d b A B)
    {σ : ℝ} (h0 : 0 < σ) (h1 : σ < 1) (hQ : Q = A + σ • (B - A)) {X H : Plane} (E : EdgeD D X H) {t : ℝ} (t0 : 0 < t)
    (t1 : t < 1) (hQk : Q = X + t • (H - X)) : crs d (toV2 (H - X)) = 0 := by
  by_contra hne
  have key : ∀ w : Plane, 0 < sb b * crs d (toV2 w) →
      (∀ᶠ r in 𝓝[>] (0 : ℝ), Q + r • w ∈ segment ℝ X H) → False := by
    intro w hw hseg
    have a := side_half_disk hS h0 h1 hw
    rw [← hQ] at a
    obtain ⟨r, r1, r2⟩ := (a.and hseg).exists
    exact edge_not_interior E r2 i r1
  have seg : ∀ c : ℝ, c = 1 ∨ c = -1 → ∀ᶠ r in 𝓝[>] (0 : ℝ), Q + r • (c • (H - X)) ∈ segment ℝ X H := by
    intro c hc
    have ev : ∀ᶠ r in 𝓝 (0 : ℝ), 0 < t + r * c ∧ t + r * c < 1 := by
      have hcont : Continuous fun r : ℝ => t + r * c := by fun_prop
      have := hcont.tendsto 0
      simp only [zero_mul, add_zero] at this
      exact (this.eventually_const_lt t0).and (this.eventually_lt_const t1)
    filter_upwards [ev.filter_mono nhdsWithin_le_nhds] with r hr
    rw [segment_eq_image']
    refine ⟨t + r * c, ⟨hr.1.le, hr.2.le⟩, ?_⟩
    rw [hQk]
    show X + (t + r * c) • (H - X) = X + t • (H - X) + r • (c • (H - X))
    module
  have ew : ∀ c : ℝ, crs d (toV2 (c • (H - X))) = c * crs d (toV2 (H - X)) := by
    intro c; unfold crs toV2; simp; ring
  have hsbne : sb b ≠ 0 := by cases b <;> simp [sb]
  rcases lt_or_gt_of_ne (mul_ne_zero hsbne hne) with h | h
  · refine key ((-1 : ℝ) • (H - X)) ?_ (seg (-1) (Or.inr rfl))
    rw [ew]; linarith
  · refine key ((1 : ℝ) • (H - X)) ?_ (seg 1 (Or.inl rfl))
    rw [ew, one_mul]; exact h

/-- A side whose line carries another side direction: from a positive multiple. -/
theorem side_flip {D : CongruentRegionDissection N} {i : Fin N} {d d' : V2} {b : Bool} {A B : Plane}
    (hd : Par (neg2 d) d') (hS : Side D i d' b A B) : Side D i d (!b) B A := by
  cases b
  · simp only [Side, Bool.false_eq_true, if_false] at hS
    simp only [Side, Bool.not_false, if_true]
    refine Erdos634.Draft.LaczFormal.Graph.TriStep.of_par ?_ hS
    constructor
    · have h := hd.1
      unfold crs neg2 at h ⊢
      simp only at h ⊢
      linear_combination h
    · have h := hd.2
      unfold dt neg2 at h ⊢
      simp only at h ⊢
      linarith
  · simp only [Side, if_true] at hS
    simp only [Side, Bool.not_true, Bool.false_eq_true, if_false]
    exact Erdos634.Draft.LaczFormal.Graph.TriStep.of_par hd hS

/-! ## two edges on one line -/

section TwoEdges

variable {D : CongruentRegionDissection N} {X H X' H' : Plane}

/-- Two edges with the same direction cannot have the second start inside the first. -/
theorem no_same_direction (E : EdgeD D X H) (E' : EdgeD D X' H') {c : ℝ} (hc : 0 < c) (hdir : E'.d = (c * E.d.1, c * E.d.2))
    {T t : ℝ} (hT : 0 < T) (hH : toV2 (H - X) = (T * E.d.1, T * E.d.2))
    (hX' : toV2 (X' - X) = (t * E.d.1, t * E.d.2)) (t0 : 0 < t) (t1 : t ≤ T) : False := by
  obtain ⟨T2, TY, hT2, hTY, hH2, hY⟩ := edge_walks E
  have hTT : T2 = T := by
    have h := hH2.symm.trans hH
    have a := congrArg Prod.fst h
    have b := congrArg Prod.snd h
    simp only at a b
    by_contra hne
    have : T2 - T ≠ 0 := sub_ne_zero.2 hne
    refine E.hd (Prod.ext ?_ ?_)
    · exact (mul_eq_zero.mp (show (T2 - T) * E.d.1 = 0 by linear_combination a)).resolve_left this
    · exact (mul_eq_zero.mp (show (T2 - T) * E.d.2 = 0 by linear_combination b)).resolve_left this
  rw [hTT] at hTY
  obtain ⟨i, A, B, u0, u1, hS, hA, hB, c0, c1⟩ := edge_cover' E hY true t0 (by linarith)
  simp only [Side, if_true] at hS
  have hpar : Par E'.d E.d := by
    refine ⟨?_, ?_⟩
    · rw [hdir]; unfold crs; ring
    · rw [hdir]
      have : dt (c * E.d.1, c * E.d.2) E.d = c * (E.d.1 ^ 2 + E.d.2 ^ 2) := by unfold dt; ring
      rw [this]
      refine mul_pos hc ?_
      have : E.d.1 ≠ 0 ∨ E.d.2 ≠ 0 := by
        by_contra hh
        push Not at hh
        exact E.hd (Prod.ext hh.1 hh.2)
      rcases this with h | h <;> positivity
  have hS' := Erdos634.Draft.LaczFormal.Graph.TriStep.of_par hpar hS
  have hXp := step_point hT hH hA hB hX' (show u0 < u1 by linarith)
  refine E'.nb.1 i A B ((t - u0) / (u1 - u0)) hS' (div_pos (by linarith) (by linarith)) ?_ hXp
  rw [div_le_one (by linarith)]; linarith

/-- Two edges with opposite directions: the second starts beyond the whole segment of the first or the segment of the second
covers the start of the first. -/
theorem antiparallel_behind (E : EdgeD D X H) (E' : EdgeD D X' H') {c : ℝ} (hc : 0 < c)
    (hdir : E'.d = (-(c * E.d.1), -(c * E.d.2))) {T t TY' : ℝ} (hT : 0 < T) (hH : toV2 (H - X) = (T * E.d.1, T * E.d.2))
    (hX' : toV2 (X' - X) = (t * E.d.1, t * E.d.2)) (t0 : 0 ≤ t) (hY' : toV2 (E'.Y - X') = (TY' * E'.d.1, TY' * E'.d.2)) :
    c * TY' ≤ t := by
  by_contra hlt
  push Not at hlt
  have hs : t / c < TY' := by rw [div_lt_iff₀ hc]; linarith
  obtain ⟨i, A, B, u0, u1, hS, hA, hB, c0, c1⟩ := edge_cover E' hY' true (div_nonneg t0 hc.le) hs
  simp only [Side, if_true] at hS
  have hpar : Par (neg2 E.d) E'.d := by
    refine ⟨?_, ?_⟩
    · rw [hdir]; unfold crs neg2; ring
    · rw [hdir]
      have : dt (neg2 E.d) (-(c * E.d.1), -(c * E.d.2)) = c * (E.d.1 ^ 2 + E.d.2 ^ 2) := by unfold dt neg2; ring
      rw [this]
      refine mul_pos hc ?_
      have : E.d.1 ≠ 0 ∨ E.d.2 ≠ 0 := by
        by_contra hh
        push Not at hh
        exact E.hd (Prod.ext hh.1 hh.2)
      rcases this with h | h <;> positivity
  have hS' := Erdos634.Draft.LaczFormal.Graph.TriStep.of_par hpar hS
  -- coordinates of `A`, `B` along `E.d`
  have coord : ∀ (P : Plane) (u : ℝ), toV2 (P - X') = (u * E'.d.1, u * E'.d.2) →
      toV2 (P - X) = ((t - c * u) * E.d.1, (t - c * u) * E.d.2) := by
    intro P u hP
    have e : P - X = (P - X') + (X' - X) := by abel
    have a1 := congrArg Prod.fst hP
    have a2 := congrArg Prod.snd hP
    have b1 := congrArg Prod.fst hX'
    have b2 := congrArg Prod.snd hX'
    simp only [toV2, PiLp.sub_apply, hdir] at a1 a2 b1 b2
    rw [e]
    unfold toV2
    ext <;> simp only [PiLp.add_apply, PiLp.sub_apply]
    · rw [a1, b1]; ring
    · rw [a2, b2]; ring
  have cA := coord A u0 hA
  have cB := coord B u1 hB
  have hX0 : toV2 (X - X) = ((0 : ℝ) * E.d.1, (0 : ℝ) * E.d.2) := by simp [toV2]
  have h01 : u0 < u1 := lt_of_le_of_lt c0 c1
  have hlt' : t - c * u1 < t - c * u0 := by nlinarith
  have hXp := step_point hT hH cB cA hX0 hlt'
  have e0 : c * u0 ≤ t := by
    have := mul_le_mul_of_nonneg_left c0 hc.le
    rwa [mul_div_cancel₀ t hc.ne'] at this
  have e1 : t < c * u1 := by
    have := mul_lt_mul_of_pos_left c1 hc
    rwa [mul_div_cancel₀ t hc.ne'] at this
  refine E.nb.2 i A B ((0 - (t - c * u1)) / (t - c * u0 - (t - c * u1))) hS'
    (div_pos (by linarith) (by linarith)) ?_ hXp
  rw [div_le_one (by linarith)]; linarith

end TwoEdges

end Erdos634.Draft.LaczFormal.Wk106
