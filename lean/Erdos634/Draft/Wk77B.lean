import Mathlib
import Erdos634.Draft.Wk27L45Block
import Erdos634.Draft.LaczFormalRG7Trans
import Erdos634.Draft.LaczFormalRGBdy4
import Erdos634.Draft.LaczFormalFluxPolyBdy
import Erdos634.Draft.LaczFormalRG12GKiteEx

/-!
# Wk77B: DCG 48 (2012), Lemma 4.5 as printed (convex polygon, regular tiling), with the `Gamma_c` conclusion (2026-11-28)

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  No label is raised by this file.
Credit: Miklos Laczkovich (DCG 48 (2012), Lemma 4.5), Beeson, Beeson-Zhang.

Printed: "Suppose that c is not a linear combination of a and b with nonnegative rational coefficients.  Let the segment XY belong to the union of the boundaries of the triangles, and let T and T' be two
triangles supported by XY and lying on the same side of XY.  Suppose that T and T' have a common vertex V on the segment XY and that V is either on the boundary of A, or is an inner point of a side of
a triangle.  If the side of T lying on XY equals c and the side of T' lying on XY is different from c, then there is an edge of Gamma_c starting from V."

The standing hypotheses of the printed section (convex polygon `A`, regular tiling) are used here: `A = P : ConvPoly M`, regularity `#alpha = #beta` at every point.  `Wk27L45Block.Lemma45Block` is the
local configuration.  `lemma45_poly` is the printed implication.

Proof.  The two tiles are distinct and lie on the same side of the same direction, so one ENDS at `V` and the other STARTS at `V` (`ends_and_starts`).
* `V` inner point of a side of a triangle `Delta_j`: that side is parallel to `XY` and `Delta_j` is on the other side (`other_side_of_inner_point`, barycentric coordinates and disjoint interiors);
  then the transition lemma `RG.gc_trans_left`.
* `V` on the boundary of `A`: the two sides lie on one side of the polygon and `V` is inside that side; `bdy_step_status` (Lemma 9.1 (iii) of the print) says the two sides then have the same
  `c`-status, so this configuration does not exist (`lemma45_boundary_impossible`); the printed conclusion holds for it trivially.  (Consistent with Lemma 4.6: no edge of `Gamma_c` starts on the boundary.)

WITNESS STATUS.  By the theorem, an instance of the hypotheses in a convex regular tiling gives an edge of `Gamma_c` in such a tiling.  No such instance is known: the hypothesis set is POSSIBLY VACUOUS
(not proved empty; empty when `a, b` are commensurable and `c` is not a rational multiple of `a`, by Lemma 4.6).  The non-convex three-tile witness `Wk27L45Block.D3` satisfies the local block only;
`Wk77C` shows the conclusion FAILS there, so the standing hypotheses cannot be dropped.
-/

open scoped Classical Fin.NatCast
open Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal.Graph Erdos634.Draft.LaczFormal.Thm21 Erdos634.TilePlacement

namespace Erdos634.Draft.LaczFormal.RG
namespace Wk77

variable {N M : ℕ} [NeZero M]

/-- A point with positive barycentric coordinates is interior. -/
theorem tri_mem_interior_of_coord (T : Tri) {x : Plane} (h : ∀ m, 0 < T.basis.coord m x) : x ∈ interior T.carrier := by
  have e : T.carrier = convexHull ℝ (Set.range T.basis) := rfl
  rw [e, AffineBasis.interior_convexHull]
  exact h

theorem coord_add_smul (T : Tri) (m : Fin 3) (V w : Plane) (ε : ℝ) :
    T.basis.coord m (V + ε • w) = T.basis.coord m V + ε * (T.basis.coord m).linear w := by
  have := (T.basis.coord m).map_vadd V (ε • w)
  simp only [vadd_eq_add, map_smul, smul_eq_mul] at this
  rw [add_comm V, this, add_comm]

theorem coord_linear_sub (T : Tri) (m : Fin 3) (x y : Plane) :
    (T.basis.coord m).linear (x - y) = T.basis.coord m x - T.basis.coord m y := by
  have := (T.basis.coord m).linearMap_vsub x y
  simpa using this

theorem coord_pts (T : Tri) (m n : Fin 3) : T.basis.coord m (T.pts n) = if m = n then 1 else 0 := by
  have e : T.basis n = T.pts n := rfl
  rw [← e]
  split
  · rename_i h; rw [h]; exact T.basis.coord_apply_eq n
  · rename_i h; exact T.basis.coord_apply_ne h

/-- Eventually, a point just beside `V` in a direction on which all vanishing coordinates increase is interior. -/
theorem eventually_interior (T : Tri) {V w : Plane} (h0 : ∀ m, 0 ≤ T.basis.coord m V)
    (h : ∀ m, T.basis.coord m V = 0 → 0 < (T.basis.coord m).linear w) :
    ∀ᶠ ε in nhdsWithin (0:ℝ) (Set.Ioi 0), V + ε • w ∈ interior T.carrier := by
  have key : ∀ m, ∀ᶠ ε in nhdsWithin (0:ℝ) (Set.Ioi 0), 0 < T.basis.coord m (V + ε • w) := by
    intro m
    rcases (h0 m).lt_or_eq with hp | hz
    · have hc : Continuous (fun ε : ℝ => T.basis.coord m V + ε * (T.basis.coord m).linear w) := by fun_prop
      have : ∀ᶠ ε in nhds (0:ℝ), 0 < T.basis.coord m V + ε * (T.basis.coord m).linear w :=
        hc.continuousAt.eventually_const_lt (by simpa using hp)
      refine (this.filter_mono nhdsWithin_le_nhds).mono (fun ε hε => ?_)
      rwa [coord_add_smul]
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      rw [coord_add_smul, ← hz, zero_add]
      exact mul_pos hε (h m hz.symm)
  filter_upwards [key 0, key 1, key 2] with ε e0 e1 e2
  apply tri_mem_interior_of_coord
  intro m; fin_cases m
  exacts [e0, e1, e2]

private theorem fin3_other (kk f g m : Fin 3) : f ≠ kk → g ≠ kk → g ≠ f → m ≠ kk → m = f ∨ m = g := by revert kk f g m; decide

/-- At a vertex `V = pts kk`, a direction `w = A (pts f - V) + B (pts g - V)` with `A, B > 0` enters the interior. -/
theorem corner_eventually (T : Tri) {kk f g : Fin 3} (hf : f ≠ kk) (hg : g ≠ kk) (hgf : g ≠ f) {V w : Plane} (hk : T.pts kk = V) {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hw : w = A • (T.pts f - V) + B • (T.pts g - V)) : ∀ᶠ ε in nhdsWithin (0:ℝ) (Set.Ioi 0), V + ε • w ∈ interior T.carrier := by
  subst hk
  refine eventually_interior T (fun m => ?_) (fun m hm => ?_)
  · rw [coord_pts]; split <;> norm_num
  · have hmk : m ≠ kk := by
      intro e; rw [coord_pts, if_pos e] at hm; exact one_ne_zero hm
    rw [hw, map_add, map_smul, map_smul, coord_linear_sub, coord_linear_sub, coord_pts, coord_pts, coord_pts, if_neg hmk]
    rcases fin3_other kk f g m hf hg hgf hmk with rfl | rfl
    · rw [if_pos rfl, if_neg hgf.symm]; simpa using hA
    · rw [if_neg hgf, if_pos rfl]; simpa using hB

theorem plane_decomp (a b u : Plane) (h : a 0 * b 1 - a 1 * b 0 ≠ 0) :
    u = ((u 0 * b 1 - u 1 * b 0) / (a 0 * b 1 - a 1 * b 0)) • a + ((a 0 * u 1 - a 1 * u 0) / (a 0 * b 1 - a 1 * b 0)) • b := by
  ext n
  fin_cases n
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Fin.zero_eta]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff h]; ring
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Fin.mk_one]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff h]; ring

set_option maxHeartbeats 3200000 in
/-- **An inner point of a side, which is the end of a left step and the start of a left step along `d`**: the side is parallel to `d` and its triangle is on the other side. -/
theorem other_side_of_inner_point (D : RegionDissection N) {d : V2} {iA iB j : Fin N} {HA V HB : Plane}
    (hA : TriStep (D.tile iA) d HA V) (hB : TriStep (D.tile iB) d V HB) {k k' : Fin 3} (hkk : k ≠ k')
    (hV : V ∈ openSegment ℝ ((D.tile j).pts k) ((D.tile j).pts k')) :
    ∃ (V0 V1 : Plane) (σ : ℝ), TriStep (D.tile j) (neg2 d) V1 V0 ∧ 0 < σ ∧ σ < 1 ∧ V = V0 + σ • (V1 - V0) := by
  classical
  obtain ⟨a1, τ, ha1, hτ, haτ, hVc⟩ := hV
  have ha1' : a1 = 1 - τ := by linarith
  subst ha1'
  have h3 : ∀ k k' : Fin 3, ∃ g : Fin 3, g ≠ k ∧ g ≠ k' := by decide
  obtain ⟨g, hgk, hgk'⟩ := h3 k k'
  set T := D.tile j with hT
  have hcoordV : ∀ m, T.basis.coord m V = (1 - τ) * (if m = k then 1 else 0) + τ * (if m = k' then 1 else 0) := by
    intro m
    have e : V = T.pts k + τ • (T.pts k' - T.pts k) := by rw [← hVc]; module
    rw [e, coord_add_smul, coord_linear_sub, coord_pts, coord_pts]; ring
  have hgV : T.basis.coord g V = 0 := by rw [hcoordV, if_neg hgk, if_neg hgk']; ring
  have h4 : ∀ k k' g m : Fin 3, k ≠ k' → g ≠ k → g ≠ k' → m = k ∨ m = k' ∨ m = g := by decide
  have hVnn : ∀ m, 0 ≤ T.basis.coord m V ∧ (T.basis.coord m V = 0 → m = g) := by
    intro m
    rcases h4 k k' g m hkk hgk hgk' with rfl | rfl | rfl
    · have : T.basis.coord m V = 1 - τ := by rw [hcoordV, if_pos rfl, if_neg hkk]; ring
      exact ⟨by rw [this]; exact ha1.le, fun h => absurd (this ▸ h) ha1.ne'⟩
    · have : T.basis.coord m V = τ := by rw [hcoordV, if_neg hkk.symm, if_pos rfl]; ring
      exact ⟨by rw [this]; exact hτ.le, fun h => absurd (this ▸ h) hτ.ne'⟩
    · exact ⟨by rw [hgV], fun _ => rfl⟩
  have hnotvert : ∀ m, T.pts m ≠ V := by
    intro m e
    have hm1 : T.basis.coord m V = 1 := by rw [← e, coord_pts, if_pos rfl]
    rw [hcoordV] at hm1
    by_cases h1 : m = k
    · rw [if_pos h1, if_neg (h1 ▸ hkk)] at hm1; linarith
    · by_cases h2 : m = k'
      · rw [if_neg h1, if_pos h2] at hm1; linarith
      · rw [if_neg h1, if_neg h2] at hm1; norm_num at hm1
  -- the side functional
  set L : Plane →ₗ[ℝ] ℝ := (T.basis.coord g).linear with hL
  have hinside : ∀ w : Plane, 0 < L w → ∀ᶠ ε in nhdsWithin (0:ℝ) (Set.Ioi 0), V + ε • w ∈ interior T.carrier := by
    intro w hw
    refine eventually_interior T (fun m => (hVnn m).1) (fun m hm => ?_)
    rw [(hVnn m).2 hm]; exact hw
  have hclash : ∀ (i : Fin N), (∃ m, (D.tile i).pts m = V) → ∀ w : Plane,
      (∀ᶠ ε in nhdsWithin (0:ℝ) (Set.Ioi 0), V + ε • w ∈ interior (D.tile i).carrier) → ¬ 0 < L w := by
    intro i ⟨m, hm⟩ w hi hw
    have hij : i ≠ j := by
      intro e; rw [e] at hm; exact hnotvert m hm
    obtain ⟨ε, e1, e2⟩ := (hi.and (hinside w hw)).exists
    exact Set.disjoint_left.1 (D.interiors_disjoint hij) e1 e2
  obtain ⟨kA, fA, gA, hkA, hfA, hfkA, hgkA, hgfA, hparA, hleftA⟩ := hA
  obtain ⟨kB, fB, gB, hkB, hfB, hfkB, hgkB, hgfB, hparB, hleftB⟩ := hB
  obtain ⟨cB, hcB, hcwB⟩ := hparB.smul
  obtain ⟨cA, hcA, hcwA⟩ := hparA.smul
  set E : Plane := HB - V with hE
  have hE0 : E 0 = cB * d.1 := congrArg Prod.fst hcwB
  have hE1 : E 1 = cB * d.2 := congrArg Prod.snd hcwB
  have hAv : (D.tile iA).pts kA - V = (-(cA / cB)) • E := by
    rw [hkA]
    have a0 : (V - HA) 0 = cA * d.1 := congrArg Prod.fst hcwA
    have a1 : (V - HA) 1 = cA * d.2 := congrArg Prod.snd hcwA
    simp only [PiLp.sub_apply] at a0 a1
    ext n
    fin_cases n
    · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Fin.zero_eta]
      rw [hE0]; field_simp; linarith
    · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Fin.mk_one]
      rw [hE1]; field_simp; linarith
  have hfBv : (D.tile iB).pts fB - V = E := by rw [hfB]
  set GA : Plane := (D.tile iA).pts gA - V with hGA
  set GB : Plane := (D.tile iB).pts gB - V with hGB
  have hmA : ∃ m, (D.tile iA).pts m = V := ⟨fA, hfA⟩
  have hmB : ∃ m, (D.tile iB).pts m = V := ⟨kB, hkB⟩
  -- corner directions
  have coneB : ∀ x y : ℝ, 0 < x → 0 < y → ¬ 0 < L (x • E + y • GB) := by
    intro x y hx hy
    exact hclash iB hmB _ (corner_eventually (D.tile iB) hfkB hgkB hgfB hkB hx hy (by rw [hfBv]))
  -- the corner of `iA` at `V = pts fA`
  have coneA : ∀ x y : ℝ, 0 < x → 0 < y → ¬ 0 < L (x • (-E) + y • ((D.tile iA).pts gA - V)) := by
    intro x y hx hy
    have hr : 0 < cA / cB := div_pos hcA hcB
    refine hclash iA hmA _ (corner_eventually (D.tile iA) (kk := fA) (f := kA) (g := gA) (Ne.symm hfkA) hgfA hgkA hfA (A := x * (cB / cA)) (B := y)
      (mul_pos hx (div_pos hcB hcA)) hy ?_)
    rw [hAv, smul_smul]
    congr 1
    have : x * (cB / cA) * -(cA / cB) = -x := by field_simp
    rw [this, neg_smul, smul_neg]
  -- `L E = 0`
  have hLE : L E = 0 := by
    rcases lt_trichotomy (L E) 0 with h | h | h
    · exfalso
      have hy : 0 < -L E / (2 * (|L GA| + 1)) := div_pos (by linarith) (by positivity)
      refine coneA 1 (-L E / (2 * (|L GA| + 1))) one_pos hy ?_
      rw [← hGA, map_add, map_smul, map_smul, map_neg, one_smul, smul_eq_mul]
      have h1 : -L E / (2 * (|L GA| + 1)) * |L GA| ≤ -L E / 2 := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith [abs_nonneg (L GA)]
      have h2 : -(-L E / (2 * (|L GA| + 1)) * |L GA|) ≤ -L E / (2 * (|L GA| + 1)) * L GA := by
        have := mul_le_mul_of_nonneg_left (neg_abs_le (L GA)) hy.le
        linarith
      linarith
    · exact h
    · exfalso
      have hy : 0 < L E / (2 * (|L GB| + 1)) := div_pos h (by positivity)
      refine coneB 1 (L E / (2 * (|L GB| + 1))) one_pos hy ?_
      rw [map_add, map_smul, map_smul, one_smul, smul_eq_mul]
      have h1 : L E / (2 * (|L GB| + 1)) * |L GB| ≤ L E / 2 := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith [abs_nonneg (L GB)]
      have h2 : -(L E / (2 * (|L GB| + 1)) * |L GB|) ≤ L E / (2 * (|L GB| + 1)) * L GB := by
        have := mul_le_mul_of_nonneg_left (neg_abs_le (L GB)) hy.le
        linarith
      linarith
  have hLGB : L GB ≤ 0 := by
    by_contra hpos
    refine coneB 1 1 one_pos one_pos ?_
    rw [map_add, one_smul, one_smul, hLE, zero_add]; exact not_le.mp hpos
  -- orientation
  set G : Plane := T.pts g - V with hG
  have hLG : L G = 1 := by
    rw [hG, hL, coord_linear_sub, coord_pts, if_pos rfl, hgV, sub_zero]
  have hcrsB : 0 < E 0 * GB 1 - E 1 * GB 0 := by
    have e : E 0 * GB 1 - E 1 * GB 0 = cB * crs d (toV2 ((D.tile iB).pts gB - V)) := by
      rw [hE0, hE1, hGB]; unfold crs toV2; ring
    rw [e]; exact mul_pos hcB hleftB
  have hEne : E ≠ 0 := by
    intro e; rw [e] at hcrsB; simp at hcrsB
  have hdet : E 0 * G 1 - E 1 * G 0 ≠ 0 := by
    intro h0
    have hn : 0 < E 0 ^ 2 + E 1 ^ 2 := by
      by_contra hc
      apply hEne
      have h0' : E 0 = 0 := by nlinarith [sq_nonneg (E 0), sq_nonneg (E 1)]
      have h1' : E 1 = 0 := by nlinarith [sq_nonneg (E 0), sq_nonneg (E 1)]
      ext n; fin_cases n <;> simp [h0', h1']
    have e : G = ((G 0 * E 0 + G 1 * E 1) / (E 0 ^ 2 + E 1 ^ 2)) • E := by
      ext n
      fin_cases n
      · simp only [PiLp.smul_apply, smul_eq_mul, Fin.zero_eta]
        rw [div_mul_eq_mul_div, eq_div_iff hn.ne']; linear_combination (-(E 1)) * h0
      · simp only [PiLp.smul_apply, smul_eq_mul, Fin.mk_one]
        rw [div_mul_eq_mul_div, eq_div_iff hn.ne']; linear_combination (E 0) * h0
    rw [e, map_smul, hLE, smul_zero] at hLG
    exact zero_ne_one hLG
  have hLu : ∀ u : Plane, L u = (E 0 * u 1 - E 1 * u 0) / (E 0 * G 1 - E 1 * G 0) := by
    intro u
    conv_lhs => rw [plane_decomp E G u hdet]
    rw [map_add, map_smul, map_smul, hLE, hLG, smul_zero, zero_add, smul_eq_mul, mul_one]
  have hori : E 0 * G 1 - E 1 * G 0 < 0 := by
    rcases lt_or_gt_of_ne hdet with h | h
    · exact h
    · exfalso
      have := hLu GB
      have hpos : 0 < L GB := by rw [this]; exact div_pos hcrsB h
      linarith
  have hcrsG : crs d (toV2 G) < 0 := by
    have e : E 0 * G 1 - E 1 * G 0 = cB * crs d (toV2 G) := by
      rw [hE0, hE1]; unfold crs toV2; ring
    rw [e] at hori
    by_contra hge
    exact absurd hori (not_lt.mpr (mul_nonneg hcB.le (not_lt.mp hge)))
  -- the side is parallel to `d`
  set u : Plane := T.pts k' - T.pts k with hu
  have hLu0 : L u = 0 := by
    rw [hu, hL, coord_linear_sub, coord_pts, coord_pts, if_neg hgk', if_neg hgk, sub_zero]
  have hpar : E 0 * u 1 - E 1 * u 0 = 0 := by
    have := hLu u
    rw [hLu0] at this
    rcases div_eq_zero_iff.mp this.symm with h | h
    · exact h
    · exact absurd h hdet
  have hd0 : d ≠ 0 := hparB.ne_right
  have hn : 0 < d.1 ^ 2 + d.2 ^ 2 := nsq_pos hd0
  have hdu : d.1 * u 1 - d.2 * u 0 = 0 := by
    have : cB * (d.1 * u 1 - d.2 * u 0) = 0 := by rw [hE0, hE1] at hpar; linear_combination hpar
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hcB.ne'
    · exact h
  set r : ℝ := (u 0 * d.1 + u 1 * d.2) / (d.1 ^ 2 + d.2 ^ 2) with hr
  have hu0 : u 0 = r * d.1 := by
    rw [hr, div_mul_eq_mul_div, eq_div_iff hn.ne']; linear_combination (-(d.2)) * hdu
  have hu1 : u 1 = r * d.2 := by
    rw [hr, div_mul_eq_mul_div, eq_div_iff hn.ne']; linear_combination (d.1) * hdu
  have hrne : r ≠ 0 := by
    intro h
    have : u = 0 := by
      ext n; fin_cases n
      · simp [hu0, h]
      · simp [hu1, h]
    rw [hu, sub_eq_zero] at this
    exact hkk (T.indep.injective this).symm
  -- build the step for the two orientations
  have build : ∀ (p q : Fin 3) (s σ : ℝ), p ≠ q → g ≠ p → g ≠ q → 0 < s → (T.pts q - T.pts p) 0 = s * d.1 → (T.pts q - T.pts p) 1 = s * d.2 →
      0 < σ → σ < 1 → V = T.pts p + σ • (T.pts q - T.pts p) →
      ∃ (V0 V1 : Plane) (σ : ℝ), TriStep T (neg2 d) V1 V0 ∧ 0 < σ ∧ σ < 1 ∧ V = V0 + σ • (V1 - V0) := by
    intro p q s σ hpq hgp hgq hs e0 e1 hσ0 hσ1 hVσ
    refine ⟨T.pts p, T.pts q, σ, ⟨q, p, g, rfl, rfl, hpq, hgq, hgp, ?_, ?_⟩, hσ0, hσ1, hVσ⟩
    · have hv : toV2 (T.pts p - T.pts q) = (s * (neg2 d).1, s * (neg2 d).2) := by
        simp only [PiLp.sub_apply] at e0 e1
        unfold toV2 neg2; ext <;> simp <;> linarith
      rw [hv]
      refine ⟨by unfold crs neg2; ring, ?_⟩
      have : dt (s * (neg2 d).1, s * (neg2 d).2) (neg2 d) = s * (d.1 ^ 2 + d.2 ^ 2) := by unfold dt neg2; simp only; ring
      rw [this]; exact mul_pos hs hn
    · have hq0 : T.pts q 0 - V 0 = (1 - σ) * (s * d.1) := by
        have := congrArg (fun z : Plane => z 0) hVσ
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at this
        rw [e0] at this
        simp only [PiLp.sub_apply] at e0
        rw [this]; linear_combination e0
      have hq1 : T.pts q 1 - V 1 = (1 - σ) * (s * d.2) := by
        have := congrArg (fun z : Plane => z 1) hVσ
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at this
        rw [e1] at this
        simp only [PiLp.sub_apply] at e1
        rw [this]; linear_combination e1
      have : crs (neg2 d) (toV2 (T.pts g - T.pts q)) = -(crs d (toV2 G)) := by
        have a0 : (T.pts g - T.pts q) 0 = G 0 - (1 - σ) * (s * d.1) := by
          rw [hG]; simp only [PiLp.sub_apply]; linear_combination (-1 : ℝ) * hq0
        have a1 : (T.pts g - T.pts q) 1 = G 1 - (1 - σ) * (s * d.2) := by
          rw [hG]; simp only [PiLp.sub_apply]; linear_combination (-1 : ℝ) * hq1
        unfold crs neg2 toV2; simp only [a0, a1]; ring
      rw [this]; linarith
  rcases lt_or_gt_of_ne hrne with hneg | hpos
  · refine build k' k (-r) (1 - τ) hkk.symm hgk' hgk (by linarith) ?_ ?_ (by linarith) (by linarith) (by rw [← hVc]; module)
    · have : (T.pts k - T.pts k') 0 = -(u 0) := by rw [hu]; simp
      rw [this, hu0]; ring
    · have : (T.pts k - T.pts k') 1 = -(u 1) := by rw [hu]; simp
      rw [this, hu1]; ring
  · exact build k k' r τ hkk hgk hgk' hpos (by rw [← hu]; exact hu0) (by rw [← hu]; exact hu1) hτ (by linarith) (by rw [← hVc]; module)

/-- The two tiles of the printed configuration: one ends at `V` along `d`, the other starts at `V`; exactly one of the two sides is `c`. -/
theorem ends_and_starts (D : CongruentRegionDissection N) [HasFansC D.toRegionDissection] {X Y V : Plane} {i i' : Fin N} {d : V2}
    (h : Erdos634.Draft.Wk27L45Block.Lemma45Block D X Y V i i' d) :
    ∃ (iA iB : Fin N) (HA HB : Plane), TriStep (D.tile iA) d HA V ∧ TriStep (D.tile iB) d V HB ∧
      ((dist HA V = slen D 2 ∧ dist V HB ≠ slen D 2) ∨ (dist HA V ≠ slen D 2 ∧ dist V HB = slen D 2)) := by
  obtain ⟨U, U', hS, -, -, hVU, hlen⟩ := h.hT
  obtain ⟨W, W', hS', -, -, hVW, hlen'⟩ := h.hT'
  rcases hVU with rfl | rfl <;> rcases hVW with e | e
  · subst e
    exact absurd (left_step_unique D.toRegionDissection hS hS').1 h.hne
  · subst e
    exact ⟨i', i, W, U', hS', hS, Or.inr ⟨hlen', hlen⟩⟩
  · subst e
    exact ⟨i, i', U, W', hS, hS', Or.inl ⟨hlen, hlen'⟩⟩
  · subst e
    have a : TriStep (D.tile i) (neg2 (neg2 d)) U V := by rw [neg2_neg2']; exact hS
    have b : TriStep (D.tile i') (neg2 (neg2 d)) W V := by rw [neg2_neg2']; exact hS'
    exact absurd (right_step_unique D.toRegionDissection a b).1 h.hne

/-- **The boundary alternative of Lemma 4.5 does not occur** in a regular tiling of a convex polygon. -/
theorem lemma45_boundary_impossible (D : CongruentRegionDissection N) (P : ConvPoly M) (hreg : D.region = P.carrier)
    (idx : Fin N → Equiv.Perm (Fin 3)) (hC : CaseC D idx) {d : V2} {iA iB : Fin N} {HA V HB : Plane}
    (hA : TriStep (D.tile iA) d HA V) (hB : TriStep (D.tile iB) d V HB) (hVf : V ∈ frontier D.region)
    (hord : (dist HA V = slen D 2 ∧ dist V HB ≠ slen D 2) ∨ (dist HA V ≠ slen D 2 ∧ dist V HB = slen D 2)) : False := by
  classical
  haveI : HasFansC D.toRegionDissection := hasFansC_poly _ P hreg
  rw [hreg] at hVf
  have hmemP : ∀ (i : Fin N) (m : Fin 3), (D.tile i).pts m ∈ P.carrier := fun i m => hreg ▸ tile_sub_region D.toRegionDissection i (tile_pt_mem _ m)
  obtain ⟨kA, fA, gA, hkA, hfA, hfkA, hgkA, hgfA, hparA, hleftA⟩ := id hA
  obtain ⟨kB, fB, gB, hkB, hfB, hfkB, hgkB, hgfB, hparB, hleftB⟩ := id hB
  have hVc : V ∈ P.carrier := hkB ▸ hmemP iB kB
  have hAc : HA ∈ P.carrier := hkA ▸ hmemP iA kA
  have hBc : HB ∈ P.carrier := hfB ▸ hmemP iB fB
  have hex : ∃ j, P.c j V = 0 := by
    by_contra hcon
    have hpos : ∀ j, 0 < P.c j V := fun j =>
      lt_of_le_of_ne ((P.mem_carrier_iff V).1 hVc j) (fun e => hcon ⟨j, e.symm⟩)
    exact hVf.2 (P.interior_of_pos hpos)
  obtain ⟨j, hj⟩ := hex
  obtain ⟨cA, hcA, hcwA⟩ := hparA.smul
  obtain ⟨cB, hcB, hcwB⟩ := hparB.smul
  have a0 : V 0 - HA 0 = cA * d.1 := congrArg Prod.fst hcwA
  have a1 : V 1 - HA 1 = cA * d.2 := congrArg Prod.snd hcwA
  have b0 : HB 0 - V 0 = cB * d.1 := congrArg Prod.fst hcwB
  have b1 : HB 1 - V 1 = cB * d.2 := congrArg Prod.snd hcwB
  have hlin : cB * P.c j HA + cA * P.c j HB = (cA + cB) * P.c j V := by
    unfold ConvPoly.c cross2
    simp only [PiLp.sub_apply]
    linear_combination (P.e j 0 * cB) * (-a1) + (P.e j 1 * cB) * a0 + (P.e j 0 * cA) * b1 - (P.e j 1 * cA) * b0
  have nA : 0 ≤ P.c j HA := (P.mem_carrier_iff HA).1 hAc j
  have nB : 0 ≤ P.c j HB := (P.mem_carrier_iff HB).1 hBc j
  rw [hj, mul_zero] at hlin
  have zA : P.c j HA = 0 := by
    have : cB * P.c j HA = 0 := le_antisymm (by nlinarith [mul_nonneg hcA.le nB]) (mul_nonneg hcB.le nA)
    exact (mul_eq_zero.mp this).resolve_left hcB.ne'
  have zB : P.c j HB = 0 := by
    have : cA * P.c j HB = 0 := le_antisymm (by nlinarith [mul_nonneg hcB.le nA]) (mul_nonneg hcA.le nB)
    exact (mul_eq_zero.mp this).resolve_left hcA.ne'
  obtain ⟨s, hs, hsA⟩ := P.edge_param P.three_le hAc zA
  obtain ⟨s', hs', hsB⟩ := P.edge_param P.three_le hBc zB
  obtain ⟨t, -, htV⟩ := P.edge_param P.three_le hVc hj
  have hE : toV2 (P.e j) ≠ 0 := toV2_ne_zero (P.e_ne_zero P.three_le j)
  have hnE := nsq_pos hE
  unfold nsq at hnE
  have coordE : ∀ (u : ℝ) (n : Fin 2), ((1 - u) • P.v j + u • P.v (j + 1)) n = P.v j n + u * P.e j n := by
    intro u n; simp only [ConvPoly.e, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring
  have A0 : (t - s) * P.e j 0 = cA * d.1 := by
    rw [← a0, htV, hsA, coordE, coordE]; ring
  have A1 : (t - s) * P.e j 1 = cA * d.2 := by
    rw [← a1, htV, hsA, coordE, coordE]; ring
  have B0 : (s' - t) * P.e j 0 = cB * d.1 := by
    rw [← b0, htV, hsB, coordE, coordE]; ring
  have B1 : (s' - t) * P.e j 1 = cB * d.2 := by
    rw [← b1, htV, hsB, coordE, coordE]; ring
  have hts : 0 < t - s := by
    -- orientation from the third vertex of `iB`
    have hg : 0 ≤ P.c j ((D.tile iB).pts gB) := (P.mem_carrier_iff _).1 (hmemP iB gB) j
    have hgV : P.c j ((D.tile iB).pts gB) = P.e j 0 * ((D.tile iB).pts gB 1 - V 1) - P.e j 1 * ((D.tile iB).pts gB 0 - V 0) := by
      have : P.c j V = P.e j 0 * (V 1 - P.v j 1) - P.e j 1 * (V 0 - P.v j 0) := by
        unfold ConvPoly.c cross2; simp only [PiLp.sub_apply]
      rw [hj] at this
      unfold ConvPoly.c cross2; simp only [PiLp.sub_apply]
      linear_combination (-1 : ℝ) * this
    have hl : 0 < d.1 * ((D.tile iB).pts gB 1 - V 1) - d.2 * ((D.tile iB).pts gB 0 - V 0) := by
      simpa [crs, toV2] using hleftB
    have key : (s' - t) * P.c j ((D.tile iB).pts gB) = cB * (d.1 * ((D.tile iB).pts gB 1 - V 1) - d.2 * ((D.tile iB).pts gB 0 - V 0)) := by
      rw [hgV]; linear_combination ((D.tile iB).pts gB 1 - V 1) * B0 - ((D.tile iB).pts gB 0 - V 0) * B1
    have hst : 0 < s' - t := by
      by_contra hle
      have h1 : (s' - t) * P.c j ((D.tile iB).pts gB) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hle) hg
      rw [key] at h1
      exact absurd h1 (not_le.mpr (mul_pos hcB hl))
    have hkey : (t - s) * cB = (s' - t) * cA := by
      have h0 : ((t - s) * cB - (s' - t) * cA) * (P.e j 0 ^ 2 + P.e j 1 ^ 2) = 0 := by
        linear_combination (cB * P.e j 0) * A0 + (cB * P.e j 1) * A1 - (cA * P.e j 0) * B0 - (cA * P.e j 1) * B1
      have hn' : (P.e j 0 ^ 2 + P.e j 1 ^ 2) ≠ 0 := by simpa [toV2] using hnE.ne'
      rcases mul_eq_zero.mp h0 with h | h
      · linarith
      · exact absurd h hn'
    have : 0 < (t - s) * cB := by rw [hkey]; exact mul_pos hst hcA
    exact pos_of_mul_pos_left this hcB.le
  have hst : 0 < s' - t := by
    have hkey : (t - s) * cB = (s' - t) * cA := by
      have h0 : ((t - s) * cB - (s' - t) * cA) * (P.e j 0 ^ 2 + P.e j 1 ^ 2) = 0 := by
        linear_combination (cB * P.e j 0) * A0 + (cB * P.e j 1) * A1 - (cA * P.e j 0) * B0 - (cA * P.e j 1) * B1
      have hn' : (P.e j 0 ^ 2 + P.e j 1 ^ 2) ≠ 0 := by simpa [toV2] using hnE.ne'
      rcases mul_eq_zero.mp h0 with h | h
      · linarith
      · exact absurd h hn'
    have : 0 < (s' - t) * cA := by rw [← hkey]; exact mul_pos hts hcB
    exact pos_of_mul_pos_left this hcA.le
  have ht0 : 0 < t := by linarith [hs.1]
  have ht1 : t < 1 := by linarith [hs'.2]
  have hPar : Par (toV2 (P.e j)) d := by
    refine ⟨?_, ?_⟩
    · show P.e j 0 * d.2 - P.e j 1 * d.1 = 0
      have : cA * (P.e j 0 * d.2 - P.e j 1 * d.1) = 0 := by
        linear_combination (P.e j 1) * A0 - (P.e j 0) * A1
      exact (mul_eq_zero.mp this).resolve_left hcA.ne'
    · show 0 < P.e j 0 * d.1 + P.e j 1 * d.2
      have h1 : cA * (P.e j 0 * d.1 + P.e j 1 * d.2) = (t - s) * (P.e j 0 ^ 2 + P.e j 1 ^ 2) := by
        linear_combination (-(P.e j 0)) * A0 - (P.e j 1) * A1
      have h2 : 0 < (t - s) * (P.e j 0 ^ 2 + P.e j 1 ^ 2) := mul_pos hts (by simpa [toV2] using hnE)
      rw [← h1] at h2
      exact pos_of_mul_pos_right h2 hcA.le
  have SA : TriStep (D.tile iA) (toV2 (P.e j)) HA V := TriStep.of_par hPar hA
  have SB : TriStep (D.tile iB) (toV2 (P.e j)) V HB := TriStep.of_par hPar hB
  rw [htV] at SA SB
  have hG := hC.caseG
  haveI : HasFansC (relabelC D).toRegionDissection := (inferInstance : HasFansC D.toRegionDissection)
  have key := bdy_step_status (relabelC D) P hreg (relabelCIdx idx) hG.hidx hG.hidxA hG.hnc hG.hab hG.hac hG.hhp j ht0 ht1
    (U1 := HA) (U2 := HB) (j1 := iA) (j2 := iB) SA SB
  rw [relabelC_slen0, ← htV] at key
  rcases hord with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact h2 (key.mp h1)
  · exact h1 (key.mpr h2)

/-- **Printed Lemma 4.5** (convex polygon, regular tiling).  The local configuration of `Wk27L45Block.Lemma45Block` gives an edge of `Gamma_c` starting from `V`. -/
theorem lemma45_poly (D : CongruentRegionDissection N) (P : ConvPoly M) (hreg : D.region = P.carrier)
    (idx : Fin N → Equiv.Perm (Fin 3))
    (hidx : ∀ i k k', dist ((D.tile i).pts k) ((D.tile i).pts k') = dist (D.model.pts (idx i k)) (D.model.pts (idx i k')))
    (hidxA : ∀ i v, D.model.angleAt (idx i v) = (D.tile i).angleAt v) (hregc : ∀ X, cnt D idx X 0 = cnt D idx X 1)
    {X Y V : Plane} {i i' : Fin N} {d : V2} (h : Erdos634.Draft.Wk27L45Block.Lemma45Block D X Y V i i' d) :
    Erdos634.Draft.Wk27L45Block.Lemma45Concl D V := by
  classical
  haveI : HasFansC D.toRegionDissection := hasFansC_poly _ P hreg
  have hnc : NotComb (slen D 2) (slen D 1) (slen D 0) := by
    intro r p q hr e
    apply h.hnc
    have hr' : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
    refine ⟨(q : ℚ) / r, (p : ℚ) / r, by positivity, by positivity, ?_⟩
    push_cast
    field_simp
    linear_combination e
  have hC : CaseC D idx := ⟨hidx, hidxA, hregc, hnc⟩
  obtain ⟨iA, iB, HA, HB, SA, SB, hord⟩ := ends_and_starts D h
  rcases h.hV with hbd | ⟨j, k, k', hkk, hV⟩
  · exact (lemma45_boundary_impossible D P hreg idx hC SA SB hbd hord).elim
  · obtain ⟨V0, V1, σ, hS, hσ0, hσ1, hVσ⟩ := other_side_of_inner_point D.toRegionDissection SA SB hkk hV
    exact gc_trans_left D idx hC SA SB hS hσ0 hσ1 hVσ hord

end Wk77
end Erdos634.Draft.LaczFormal.RG

#print axioms Erdos634.Draft.LaczFormal.RG.Wk77.other_side_of_inner_point
#print axioms Erdos634.Draft.LaczFormal.RG.Wk77.lemma45_boundary_impossible
#print axioms Erdos634.Draft.LaczFormal.RG.Wk77.lemma45_poly
