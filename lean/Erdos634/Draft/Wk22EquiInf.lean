import Mathlib
import Erdos634.Draft.LaczWrapThm31
import Erdos634.Draft.LaczFormalTransport
import Erdos634.Draft.LaczFormalDM140T53d
import Erdos634.Draft.BeesonCor5

/-!
# Wk22EquiInf: DM 140 (1995), Introduction (iii): `c(T) = infinity` for every equilateral `T` (2026-11-22)

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.
Credit: Laczkovich (Discrete Math. 140 (1995), Introduction (iii), Theorem 3.1 / 3.3 / 3.4, Lemma 3.2), Beeson-Zhang.
Rows: DM-Intro-b; A-Thm3.1 (i) "if" (DCG 48 Theorem 3.1: `c(equilateral triangle) = infinity`).  Statement-match read owed; no label moved.

Route (the print's): Theorem 3.1 gives, for every rational triangle with an angle `2 pi/3`, a dissection of SOME equilateral triangle into congruent copies
(`LaczWrapThm31.thm31`); Lemma 3.2 supplies infinitely many pairwise non-similar such triangles.  Here the family is the explicit Eisenstein family
`(a,b,c) = (m^2-1, 2m+1, m^2+m+1)`, `m >= 3`, `c^2 = a^2 + a b + b^2`.
* `mem_cSet_of_equilateral`: a dissection of an equilateral triangle by tiles with angles `(x,y,z)` puts the class `{x,y,z}` into `cSet T` for EVERY equilateral `T`
  (transport by `LaczTransport.transport_similar`, scaling does not change the angles).
* `cos_vang0/1`: the cosines of the angles of a rational triangle from its sides (the existing `cos_vang2` is for vertex 2).
* `fam_inj`: the classes of the family are pairwise distinct: the largest cosine of a class is `1 - 3/(2c)` (the angle opposite `b`), injective in `m`.
* `equilateral_c_infinite`: `(cSet T).Infinite` for every triangle `T` with all angles `pi/3`.
* `equilateral_c_infinite_witness`: the hypothesis is satisfiable (an equilateral target `D.target` of `LaczWrapThm31.thm31_witness`).
NOT done (named): the print's remark that `c(T)` is the cardinal of an infinite set (here `Set.Infinite`); the A-Thm3.1 (iii) "if" and "only if" parts (DCG19 Lemma 8 / Theorem 4).
-/

open scoped Classical
open EuclideanGeometry Erdos634.Geometry Erdos634.LaczL35 Erdos634.LaczL22 Erdos634.LaczThm33If Erdos634.Laczkovich9
  Erdos634.Draft.TheoremPConditional Erdos634.Draft.LaczFormal

namespace Erdos634.Draft.Wk22EquiInf

/-- every equilateral triangle has the class `{x,y,z}` of any equilateral dissection's tile in `cSet T`. -/
theorem mem_cSet_of_equilateral {N : ℕ} (D : CongruentDissection N) (hD : Equilateral D) {x y z : ℝ}
    (h : TileAngles D x y z) (T : Tri) (hT : ∀ k, vang T k = Real.pi / 3) :
    ({x, y, z} : Multiset ℝ) ∈ cSet T := by
  have hD' : ∀ k, vang D.target k = Real.pi / 3 := hD
  have a1 : ∠ (D.target.pts 0) (D.target.pts 1) (D.target.pts 2) = ∠ (T.pts 0) (T.pts 1) (T.pts 2) := by
    rw [ang1, ang1, hD' 1, hT 1]
  have a2 : ∠ (D.target.pts 1) (D.target.pts 2) (D.target.pts 0) = ∠ (T.pts 1) (T.pts 2) (T.pts 0) := by
    rw [ang2, ang2, hD' 2, hT 2]
  obtain ⟨r, hr, D', hcar, hcong⟩ :=
    Erdos634.LaczTransport.transport_similar D T 0 1 2 (by decide) (by decide) (by decide) a1 a2
  refine ⟨N, retargetC D' T hcar.symm, rfl, ?_⟩
  show shape D'.model = {x, y, z}
  obtain ⟨σ, hσ⟩ := hcong.cornerAngle_perm
  have e : ∀ k, D'.model.angleAt k = D.model.angleAt (σ k) := by
    intro k
    have h1 := hσ k
    have hne1 : ∀ s : Fin 3, s + 1 ≠ s := by decide
    have hne2 : ∀ s : Fin 3, s + 2 ≠ s := by decide
    have h2 := Erdos634.BeesonCor5.angle_scale D.model r hr (σ k + 1) (σ k) (σ k + 2) (hne1 _) (hne2 _)
    have h3 : cornerAngle (D'.model.pts (k + 1)) (D'.model.pts k) (D'.model.pts (k + 2))
        = cornerAngle (D.model.pts (σ k + 1)) (D.model.pts (σ k)) (D.model.pts (σ k + 2)) := by
      rw [← h1]
      exact h2
    exact h3
  have step : shape D'.model = shape D.model := by
    rw [shape_perm D.model σ]
    show ({D'.model.angleAt 0, D'.model.angleAt 1, D'.model.angleAt 2} : Multiset ℝ) = _
    rw [e 0, e 1, e 2]
  rw [step]
  exact shape_of_tileAngles D h

theorem cos_vang0 (R : RTri) :
    Real.cos (vang R.Δ 0) = ((R.b : ℝ) ^ 2 + R.c ^ 2 - R.a ^ 2) / (2 * R.b * R.c) := by
  have hb : (R.b : ℝ) ≠ 0 := by exact_mod_cast R.pb.ne'
  have hc : (R.c : ℝ) ≠ 0 := by exact_mod_cast R.pc.ne'
  have h := EuclideanGeometry.law_cos (R.Δ.pts 1) (R.Δ.pts 0) (R.Δ.pts 2)
  have e1 : dist (R.Δ.pts 1) (R.Δ.pts 0) = R.c := by rw [dist_comm]; exact R.hc
  have e2 : dist (R.Δ.pts 2) (R.Δ.pts 0) = R.b := R.hb
  have e3 : dist (R.Δ.pts 1) (R.Δ.pts 2) = R.a := R.ha
  rw [e1, e2, e3, ← vang0] at h
  field_simp
  nlinarith [h]

theorem cos_vang1 (R : RTri) :
    Real.cos (vang R.Δ 1) = ((R.a : ℝ) ^ 2 + R.c ^ 2 - R.b ^ 2) / (2 * R.a * R.c) := by
  have ha : (R.a : ℝ) ≠ 0 := by exact_mod_cast R.pa.ne'
  have hc : (R.c : ℝ) ≠ 0 := by exact_mod_cast R.pc.ne'
  have h := EuclideanGeometry.law_cos (R.Δ.pts 2) (R.Δ.pts 1) (R.Δ.pts 0)
  have e1 : dist (R.Δ.pts 2) (R.Δ.pts 0) = R.b := R.hb
  have e2 : dist (R.Δ.pts 2) (R.Δ.pts 1) = R.a := by rw [dist_comm]; exact R.ha
  have e3 : dist (R.Δ.pts 0) (R.Δ.pts 1) = R.c := R.hc
  rw [e1, e2, e3, ← vang1] at h
  field_simp
  nlinarith [h]

/-- the Eisenstein family `(m^2-1, 2m+1, m^2+m+1)`. -/
def aR (m : ℕ) : ℚ := (m : ℚ) ^ 2 - 1
def bR (m : ℕ) : ℚ := 2 * m + 1
def cR (m : ℕ) : ℚ := (m : ℚ) ^ 2 + m + 1

theorem fam_exists (m : ℕ) (hm : 3 ≤ m) : ∃ R : RTri, R.a = aR m ∧ R.b = bR m ∧ R.c = cR m := by
  have hm' : (3 : ℚ) ≤ m := by exact_mod_cast hm
  unfold aR bR cR
  exact exists_RTri_rat _ _ _ (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith)

/-- a chosen rational triangle of the family. -/
noncomputable def Rfam (m : ℕ) : RTri :=
  if h : 3 ≤ m then Classical.choose (fam_exists m h) else Classical.choose (fam_exists 3 le_rfl)

theorem Rfam_spec (m : ℕ) (hm : 3 ≤ m) : (Rfam m).a = aR m ∧ (Rfam m).b = bR m ∧ (Rfam m).c = cR m := by
  unfold Rfam
  rw [dif_pos hm]
  exact Classical.choose_spec (fam_exists m hm)

theorem fam_real (m : ℕ) (hm : 3 ≤ m) :
    ((Rfam m).a : ℝ) = (m : ℝ) ^ 2 - 1 ∧ ((Rfam m).b : ℝ) = 2 * m + 1 ∧ ((Rfam m).c : ℝ) = (m : ℝ) ^ 2 + m + 1 := by
  obtain ⟨h1, h2, h3⟩ := Rfam_spec m hm
  refine ⟨?_, ?_, ?_⟩
  · rw [h1]; unfold aR; push_cast; ring
  · rw [h2]; unfold bR; push_cast; ring
  · rw [h3]; unfold cR; push_cast; ring

theorem fam_cos2 (m : ℕ) (hm : 3 ≤ m) : Real.cos (vang (Rfam m).Δ 2) = -1 / 2 := by
  obtain ⟨ha, hb, hc⟩ := fam_real m hm
  rw [cos_vang2, ha, hb, hc]
  have hm' : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have h1 : (m : ℝ) ^ 2 - 1 ≠ 0 := (by nlinarith : (0 : ℝ) < (m : ℝ) ^ 2 - 1).ne'
  have h2 : (2 : ℝ) * m + 1 ≠ 0 := (by nlinarith : (0 : ℝ) < (2 : ℝ) * m + 1).ne'
  field_simp
  ring

theorem fam_cos1 (m : ℕ) (hm : 3 ≤ m) :
    Real.cos (vang (Rfam m).Δ 1) = 1 - 3 / (2 * ((m : ℝ) ^ 2 + m + 1)) := by
  obtain ⟨ha, hb, hc⟩ := fam_real m hm
  rw [cos_vang1, ha, hb, hc]
  have hm' : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have h1 : (m : ℝ) ^ 2 - 1 ≠ 0 := (by nlinarith : (0 : ℝ) < (m : ℝ) ^ 2 - 1).ne'
  have h3 : (m : ℝ) ^ 2 + m + 1 ≠ 0 := (by nlinarith : (0 : ℝ) < (m : ℝ) ^ 2 + m + 1).ne'
  field_simp
  ring

theorem cos_le_aux (a b c : ℝ) (hb : 0 < b) (hc : 0 < c) (hab : b < a) (hc2 : c < a + b) :
    (b ^ 2 + c ^ 2 - a ^ 2) / (2 * b * c) ≤ (a ^ 2 + c ^ 2 - b ^ 2) / (2 * a * c) := by
  have ha : 0 < a := by linarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have key : 0 < (a - b) * ((a + b) ^ 2 - c ^ 2) := mul_pos (sub_pos.2 hab) (by nlinarith)
  nlinarith [mul_pos hc key]

/-- the cosine of the angle opposite `a` is at most the cosine of the angle opposite `b` (`a > b`). -/
theorem fam_cos0_le (m : ℕ) (hm : 3 ≤ m) : Real.cos (vang (Rfam m).Δ 0) ≤ Real.cos (vang (Rfam m).Δ 1) := by
  obtain ⟨ha, hb, hc⟩ := fam_real m hm
  rw [cos_vang0, cos_vang1, ha, hb, hc]
  have hm' : (3 : ℝ) ≤ m := by exact_mod_cast hm
  exact cos_le_aux _ _ _ (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith)

/-- the class of the family (as `thm31` for `R.rot` states it). -/
noncomputable def clsF (m : ℕ) : Multiset ℝ :=
  {vang (Rfam m).Δ 1, vang (Rfam m).Δ 2, vang (Rfam m).Δ 0}

theorem clsF_max (m : ℕ) (hm : 3 ≤ m) :
    (∀ x ∈ clsF m, Real.cos x ≤ Real.cos (vang (Rfam m).Δ 1)) ∧ Real.cos (vang (Rfam m).Δ 1) ∈ (clsF m).map Real.cos := by
  have hm' : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hq : 0 < Real.cos (vang (Rfam m).Δ 1) := by
    rw [fam_cos1 m hm]
    have : 3 / (2 * ((m : ℝ) ^ 2 + m + 1)) < 1 := by
      rw [div_lt_one (by positivity)]; nlinarith
    linarith
  constructor
  · intro x hx
    unfold clsF at hx
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact le_rfl
    · rw [fam_cos2 m hm]; linarith
    · exact fam_cos0_le m hm
  · unfold clsF
    simp [Multiset.map_cons]

theorem fam_inj : Function.Injective (fun k : ℕ => clsF (k + 3)) := by
  intro k l h
  have hk : 3 ≤ k + 3 := by omega
  have hl : 3 ≤ l + 3 := by omega
  have h' : clsF (k + 3) = clsF (l + 3) := h
  obtain ⟨ub1, mem1⟩ := clsF_max (k + 3) hk
  obtain ⟨ub2, mem2⟩ := clsF_max (l + 3) hl
  have le1 : Real.cos (vang (Rfam (k + 3)).Δ 1) ≤ Real.cos (vang (Rfam (l + 3)).Δ 1) := by
    obtain ⟨x, hx, hxe⟩ := Multiset.mem_map.mp mem1
    rw [← hxe]
    exact ub2 x (by rw [← h']; exact hx)
  have le2 : Real.cos (vang (Rfam (l + 3)).Δ 1) ≤ Real.cos (vang (Rfam (k + 3)).Δ 1) := by
    obtain ⟨x, hx, hxe⟩ := Multiset.mem_map.mp mem2
    rw [← hxe]
    exact ub1 x (by rw [h']; exact hx)
  have heq := le_antisymm le1 le2
  rw [fam_cos1 _ hk, fam_cos1 _ hl] at heq
  have hk' : (3 : ℝ) ≤ ((k + 3 : ℕ) : ℝ) := by exact_mod_cast hk
  have hl' : (3 : ℝ) ≤ ((l + 3 : ℕ) : ℝ) := by exact_mod_cast hl
  have hpk : 0 < 2 * (((k + 3 : ℕ) : ℝ) ^ 2 + ((k + 3 : ℕ) : ℝ) + 1) := by positivity
  have hpl : 0 < 2 * (((l + 3 : ℕ) : ℝ) ^ 2 + ((l + 3 : ℕ) : ℝ) + 1) := by positivity
  have h3 : 3 / (2 * (((k + 3 : ℕ) : ℝ) ^ 2 + ((k + 3 : ℕ) : ℝ) + 1))
      = 3 / (2 * (((l + 3 : ℕ) : ℝ) ^ 2 + ((l + 3 : ℕ) : ℝ) + 1)) := by linarith
  rw [div_eq_div_iff hpk.ne' hpl.ne'] at h3
  have h4 : (((k + 3 : ℕ) : ℝ) - ((l + 3 : ℕ) : ℝ)) * (((k + 3 : ℕ) : ℝ) + ((l + 3 : ℕ) : ℝ) + 1) = 0 := by
    nlinarith [h3]
  have h5 : ((k + 3 : ℕ) : ℝ) = ((l + 3 : ℕ) : ℝ) := by
    rcases mul_eq_zero.mp h4 with h | h
    · linarith
    · exfalso; linarith
  have h6 : (k + 3 : ℕ) = l + 3 := by exact_mod_cast h5
  omega

/-- **DM 140, Introduction (iii) (Theorems 3.1, 3.3, Lemma 3.2): `c(T) = infinity` for every equilateral triangle `T`.** -/
theorem equilateral_c_infinite (T : Tri) (hT : ∀ k, vang T k = Real.pi / 3) : (cSet T).Infinite := by
  refine Set.infinite_of_injective_forall_mem fam_inj (fun k => ?_)
  have hk : 3 ≤ k + 3 := by omega
  obtain ⟨ha, hb, hc⟩ := fam_real (k + 3) hk
  have hg : vang (Rfam (k + 3)).rot.Δ 1 = 2 * Real.pi / 3 := by
    rw [Erdos634.Draft.LaczWrapThm31.vang_rot]
    have e : finRotate 3 (1 : Fin 3) = 2 := by decide
    rw [e]
    have hpi := Real.pi_pos
    have hc2 : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
      rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]; norm_num
    refine Real.injOn_cos ⟨?_, ?_⟩ ⟨by positivity, by linarith⟩ (by rw [fam_cos2 _ hk, hc2])
    · exact EuclideanGeometry.angle_nonneg _ _ _
    · exact EuclideanGeometry.angle_le_pi _ _ _
  obtain ⟨N, D, hE, hTA⟩ := Erdos634.Draft.LaczWrapThm31.thm31 (Rfam (k + 3)).rot (Or.inr hg)
  have hmem := mem_cSet_of_equilateral D hE hTA T hT
  have f0 : finRotate 3 (0 : Fin 3) = 1 := by decide
  have f1 : finRotate 3 (1 : Fin 3) = 2 := by decide
  have f2 : finRotate 3 (2 : Fin 3) = 0 := by decide
  have e0 : vang (Rfam (k + 3)).rot.Δ 0 = vang (Rfam (k + 3)).Δ 1 := by
    rw [Erdos634.Draft.LaczWrapThm31.vang_rot, f0]
  have e1 : vang (Rfam (k + 3)).rot.Δ 1 = vang (Rfam (k + 3)).Δ 2 := by
    rw [Erdos634.Draft.LaczWrapThm31.vang_rot, f1]
  have e2 : vang (Rfam (k + 3)).rot.Δ 2 = vang (Rfam (k + 3)).Δ 0 := by
    rw [Erdos634.Draft.LaczWrapThm31.vang_rot, f2]
  rw [e0, e1, e2] at hmem
  exact hmem

/-- **Witness (hypothesis satisfiable)**: an equilateral target of `thm31_witness` is a triangle with all angles `pi/3`, and `equilateral_c_infinite` applies to it. -/
theorem equilateral_c_infinite_witness : ∃ T : Tri, (∀ k, vang T k = Real.pi / 3) ∧ (cSet T).Infinite := by
  obtain ⟨R, -, N, D, hE, -⟩ := Erdos634.Draft.LaczWrapThm31.thm31_witness
  have hD' : ∀ k, vang D.target k = Real.pi / 3 := hE
  exact ⟨D.target, hD', equilateral_c_infinite D.target hD'⟩

end Erdos634.Draft.Wk22EquiInf

#print axioms Erdos634.Draft.Wk22EquiInf.mem_cSet_of_equilateral
#print axioms Erdos634.Draft.Wk22EquiInf.fam_inj
#print axioms Erdos634.Draft.Wk22EquiInf.equilateral_c_infinite
#print axioms Erdos634.Draft.Wk22EquiInf.equilateral_c_infinite_witness
