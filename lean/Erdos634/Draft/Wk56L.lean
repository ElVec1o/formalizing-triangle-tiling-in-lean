import Erdos634.Draft.Wk56K

/-!
# Wk56L: the exact tests (containment in the octagon, separating edge per pair, area) and the generic soundness theorem `octagon_cover`

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich, DCG 19 (1998) 411-425 (R_8; the construction C(8,6), x = 1, is OURS).
Tests (all in `Q2`, Boolean, decidable):
* `containOne p`: all four exact corners of `p` satisfy the eight octagon inequalities `⟪Uq l, w⟫ ≤ 8 A` (`A = 16 + 10√2`, apothem).
* `sepOne p q k`: the outward normal `m` of edge `k` of `p` (nonzero: `|m|² ≥ 1`) has `p` on one side and `q` on the other (closed); `sepOK p q e` picks the edge (`e < 4`: of `p`, else of `q`).
* area: `Σ λ_i² · (1 + √2) = 2944 + 2176 √2`.
`octagon_cover`: if the tests pass for pieces `pd : Fin n → PD`, then `regPoly 8 (16 + 10√2)` is `SimTrapDec`.
-/

namespace Erdos634.Draft.Wk56

open Erdos634.Geometry Erdos634.Draft.Wk38 MeasureTheory Q2
open scoped RealInnerProductSpace Pointwise ENNReal

def Aq : Q2 := ⟨16, 10⟩
def Aq8 : Q2 := ⟨128, 80⟩

def containOne (p : PD) : Bool :=
  (List.finRange 8).all fun l => (List.finRange 4).all fun k => nonneg (Aq8 - dotQ (Uq l) (vtx p k))

def edgeNormal (p : PD) (k : Fin 4) : Q2 × Q2 :=
  ((vtx p (k + 1)).2 - (vtx p k).2, -((vtx p (k + 1)).1 - (vtx p k).1))

def edgeR (p : PD) (k : Fin 4) : Q2 := dotQ (edgeNormal p k) (vtx p k)

def sepOne (p q : PD) (k : Fin 4) : Bool :=
  nonneg ((edgeNormal p k).1 * (edgeNormal p k).1 + (edgeNormal p k).2 * (edgeNormal p k).2 - 1) &&
  (List.finRange 4).all (fun l => nonneg (edgeR p k - dotQ (edgeNormal p k) (vtx p l))) &&
  (List.finRange 4).all (fun l => nonneg (dotQ (edgeNormal p k) (vtx q l) - edgeR p k))

def sepOK (p q : PD) (e : ℕ) : Bool :=
  if e < 4 then sepOne p q ⟨e % 4, Nat.mod_lt _ (by norm_num)⟩ else sepOne q p ⟨e % 4, Nat.mod_lt _ (by norm_num)⟩

theorem regPoly_smul {n : ℕ} {ρ s : ℝ} (hs : 0 < s) : s • regPoly n ρ = regPoly n (s * ρ) := by
  ext z
  simp only [Set.mem_smul_set, regPoly, Set.mem_setOf_eq, smul_eq_mul]
  constructor
  · rintro ⟨w, hw, rfl⟩ k
    rw [inner_smul_right]
    have := hw k
    nlinarith
  · intro hz
    refine ⟨s⁻¹ • z, fun k => ?_, by rw [smul_smul, mul_inv_cancel₀ hs.ne', one_smul]⟩
    rw [inner_smul_right]
    have := hz k
    have h2 : s⁻¹ * ⟪wvec n k, z⟫ ≤ s⁻¹ * (s * ρ) := mul_le_mul_of_nonneg_left this (inv_nonneg.mpr hs.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hs.ne', one_mul] at h2

theorem contain_sound {p : PD} (hl : nonneg (p.lam - 1) = true) (h : containOne p = true) :
    Pset p ⊆ regPoly 8 (toReal Aq) := by
  have hs := sq2
  unfold containOne at h
  simp only [List.all_eq_true, List.mem_finRange, true_implies] at h
  have hside : ∀ l : Fin 8, Pset p ⊆ {z | ⟪pt (toReal (Uq l).1) (toReal (Uq l).2), z⟫ ≤ toReal Aq8 / 4} :=
    fun l => side_le hl (Uq l) Aq8 (fun k => h l k)
  intro z hz
  have h0 := hside 0 hz
  have h1 := hside 1 hz
  have h2 := hside 2 hz
  have h3 := hside 3 hz
  have h4 := hside 4 hz
  have h5 := hside 5 hz
  have h6 := hside 6 hz
  have h7 := hside 7 hz
  simp only [Set.mem_setOf_eq, inner_eq, pt_zero, pt_one, Uq, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, toReal_mk, Aq8] at h0 h1 h2 h3 h4 h5 h6 h7
  rw [regPoly8_iff]
  simp only [Aq, toReal_mk]
  push_cast at h0 h1 h2 h3 h4 h5 h6 h7 ⊢
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

theorem sepOne_sound {p q : PD} (hp : nonneg (p.lam - 1) = true) (hq : nonneg (q.lam - 1) = true) {k : Fin 4}
    (h : sepOne p q k = true) : Disjoint (interior (Pset p)) (interior (Pset q)) := by
  unfold sepOne at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies] at h
  obtain ⟨⟨h0, h1⟩, h2⟩ := h
  have hn := nonneg_sound h0
  simp only [toReal_sub, toReal_add, toReal_mul, toReal_one'] at hn
  have hS := side_le hp (edgeNormal p k) (edgeR p k) h1
  have hT := side_ge hq (edgeNormal p k) (edgeR p k) h2
  have hm : (pt (toReal (edgeNormal p k).1) (toReal (edgeNormal p k).2) : Plane) ≠ 0 := by
    intro hz
    have a := congrArg (fun w : Plane => w 0) hz
    have b := congrArg (fun w : Plane => w 1) hz
    simp only [pt_zero, pt_one] at a b
    simp only [PiLp.zero_apply] at a b
    rw [a, b] at hn
    norm_num at hn
  exact disjoint_interior_of_halfplanes hm hS hT

theorem sepOK_sound {p q : PD} (hp : nonneg (p.lam - 1) = true) (hq : nonneg (q.lam - 1) = true) {e : ℕ}
    (h : sepOK p q e = true) : Disjoint (interior (Pset p)) (interior (Pset q)) := by
  unfold sepOK at h
  split_ifs at h with hc
  · exact sepOne_sound hp hq h
  · exact (sepOne_sound hq hp h).symm

def sumLam2 {n : ℕ} (pd : Fin n → PD) : Q2 := (List.finRange n).foldl (fun acc i => acc + (pd i).lam * (pd i).lam) 0

theorem toReal_foldl {n : ℕ} (pd : Fin n → PD) (l : List (Fin n)) (acc : Q2) :
    toReal (l.foldl (fun a i => a + (pd i).lam * (pd i).lam) acc) = toReal acc + (l.map (fun i => toReal (pd i).lam ^ 2)).sum := by
  induction l generalizing acc with
  | nil => simp
  | cons x xs ih => simp only [List.foldl_cons, ih, toReal_add, toReal_mul, List.map_cons, List.sum_cons]; ring

theorem toReal_sumLam2 {n : ℕ} (pd : Fin n → PD) : toReal (sumLam2 pd) = ∑ i, toReal (pd i).lam ^ 2 := by
  unfold sumLam2
  rw [toReal_foldl, Fin.sum_univ_def]
  have : toReal (0 : Q2) = 0 := by
    have e : (0 : Q2) = ⟨0, 0⟩ := rfl
    rw [e, toReal_mk]; simp
  rw [this]; simp

theorem octagon_cover {n : ℕ} (pd : Fin n → PD) (hlam : ∀ i, nonneg ((pd i).lam - 1) = true)
    (hcont : ∀ i, containOne (pd i) = true) (hsep : ∀ i j : Fin n, i < j → ∃ e, sepOK (pd i) (pd j) e = true)
    (harea : sumLam2 pd * ⟨1, 1⟩ = ⟨2944, 2176⟩) : SimTrapDec (regPoly 8 (toReal Aq)) := by
  have hs := sq2
  have hp := sq2_pos
  have hs1 : 1 < Real.sqrt 2 := by nlinarith
  set s := Real.sqrt 2 with hsdef
  have hρ : 0 < toReal Aq := by
    have : toReal Aq = 16 + 10 * s := by simp [Aq, toReal_mk] <;> rfl
    rw [this]; positivity
  obtain ⟨fa, fb, fc⟩ : ‖U8 0‖ = 1 ∧ True ∧ True := ⟨(U8_orth 0).1, trivial, trivial⟩
  have hdisj : ∀ i j : Fin n, i ≠ j → Disjoint (interior (Pset (pd i))) (interior (Pset (pd j))) := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · obtain ⟨e, he⟩ := hsep i j hlt
      exact sepOK_sound (hlam i) (hlam j) he
    · obtain ⟨e, he⟩ := hsep j i hlt
      exact (sepOK_sound (hlam j) (hlam i) he).symm
  have hsub : ∀ i, Pset (pd i) ⊆ regPoly 8 (toReal Aq) := fun i => contain_sound (hlam i) (hcont i)
  have hvolP : ∀ i, volume (Pset (pd i)) = ENNReal.ofReal (toReal (pd i).lam ^ 2 * ((1 + s) / 2)) := by
    intro i
    obtain ⟨a, b, c⟩ := U8_orth (pd i).d
    have ht := pT_ge (hlam i)
    have e : volume (Pset (pd i)) = ENNReal.ofReal ((pT (pd i) * (s / 2)) * ((pT (pd i) * (1 + s)) - (pT (pd i) * (s / 2)) * 1)) :=
      volume_frImg_trap a b c zero_le_one (by positivity) (by nlinarith)
    rw [e]
    congr 1
    unfold pT
    nlinarith
  have hvol : ∑ i, volume (Pset (pd i)) = volume (regPoly 8 (toReal Aq)) := by
    rw [volume_regPoly8 hρ]
    simp_rw [hvolP]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => by positivity)]
    congr 1
    rw [← Finset.sum_mul, ← toReal_sumLam2]
    have h2 := congrArg toReal harea
    simp only [toReal_mul, toReal_mk] at h2
    have hr : toReal Aq = 16 + 10 * s := by simp [Aq, toReal_mk] <;> rfl
    rw [hr]
    push_cast at h2
    nlinarith
  have hcover := cover_of_volume (R := regPoly 8 (toReal Aq)) (regPoly_convex 8 _) (regPoly_closed 8 _)
    (regPoly_interior_nonempty 8 hρ) (by rw [volume_regPoly8 hρ]; exact ENNReal.ofReal_ne_top)
    (P := fun i => Pset (pd i)) (fun i => Pset_convex) (fun i => Pset_closed (hlam i)) hsub hdisj hvol
  refine SimTrapDec_of_fin (P := fun i => Pset (pd i)) (c := 1) (b := 1 + s) (h := s / 2) (by positivity)
    (by positivity) (by nlinarith) (fun i => Pset_simtrap (hlam i)) hcover hdisj

end Erdos634.Draft.Wk56
