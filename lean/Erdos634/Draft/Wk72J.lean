import Erdos634.Draft.Wk72I

/-!
# Wk72J: witness-vertex variants of the exact tests, and the final generic theorem `thm2_of_cover_W`

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich, DCG 19 (1998) 411-425, Thm 2; family `C(n,k)` OURS (`internal notes`).
To keep the kernel computation small the corners of each piece and the Chebyshev table are given as DATA (untrusted literals) and checked once against the exact formulas
(`vtxOK`, `xyOK`, exact zero tests); all sign tests then use the data.  The polygon apothem is `ρ = ev R8 / 8` (`R8` an element of `A`).
* `thm2_cover_abs`: the cover argument from Prop hypotheses (pieces inside, disjoint interiors, the area sum).
* `thm2_of_cover_W`: from the Boolean tests to `Thm2Stmt n`.
-/

namespace Erdos634.Draft.Wk72

open Erdos634.Geometry Erdos634.Draft.Wk38 Erdos634.Draft.Wk56 MeasureTheory
open scoped RealInnerProductSpace Pointwise ENNReal

variable {A : Alg} {α : ℝ}

def vtxOK (C : Ctx A α) (p : PDg A) (W : Fin 4 → A.S × A.S) : Bool :=
  (List.finRange 4).all fun k => A.isZero (A.sub (W k).1 (vtx C p k).1) && A.isZero (A.sub (W k).2 (vtx C p k).2)

theorem vtxOK_sound {C : Ctx A α} {p : PDg A} {W : Fin 4 → A.S × A.S} (h : vtxOK C p W = true) (k : Fin 4) :
    A.ev (W k).1 = A.ev (vtx C p k).1 ∧ A.ev (W k).2 = A.ev (vtx C p k).2 := by
  unfold vtxOK at h
  simp only [List.all_eq_true, List.mem_finRange, true_implies, Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h k
  have a := A.isZero_sound _ h1
  have b := A.isZero_sound _ h2
  rw [A.ev_sub] at a b
  exact ⟨by linarith, by linarith⟩

theorem ev_dotA_W {C : Ctx A α} {p : PDg A} {W : Fin 4 → A.S × A.S} (h : vtxOK C p W = true) (m : A.S × A.S) (k : Fin 4) :
    A.ev (dotA A m (W k)) = A.ev (dotA A m (vtx C p k)) := by
  obtain ⟨a, b⟩ := vtxOK_sound h k
  simp only [dotA, A.ev_add, A.ev_mul, a, b]

theorem side_leW (C : Ctx A α) {p : PDg A} (hl : 0 < A.ev p.lam) {W : Fin 4 → A.S × A.S} (hW : vtxOK C p W = true)
    (m : A.S × A.S) (r : A.S) (hm : ∀ k : Fin 4, A.nonneg (A.sub r (dotA A m (W k))) = true) :
    Pset C p ⊆ {z | ⟪pt (A.ev m.1) (A.ev m.2), z⟫ ≤ A.ev r / 4} := by
  obtain ⟨h1, h2, h3, h4⟩ := Pset_params C p hl
  obtain ⟨c0, c1, c2, c3⟩ := corner_inner C p m
  have g : ∀ k : Fin 4, A.ev (dotA A m (vtx C p k)) / 4 ≤ A.ev r / 4 := by
    intro k
    have := A.nonneg_sound (hm k)
    rw [A.ev_sub, ev_dotA_W hW m k] at this
    linarith
  refine frImg_trap_subset h1 h3 h4 ?_ ?_ ?_ ?_
  · rw [c0]; exact g 0
  · rw [c1]; exact g 1
  · rw [c2]; exact g 2
  · rw [c3]; exact g 3

theorem side_geW (C : Ctx A α) {p : PDg A} (hl : 0 < A.ev p.lam) {W : Fin 4 → A.S × A.S} (hW : vtxOK C p W = true)
    (m : A.S × A.S) (r : A.S) (hm : ∀ k : Fin 4, A.nonneg (A.sub (dotA A m (W k)) r) = true) :
    Pset C p ⊆ {z | A.ev r / 4 ≤ ⟪pt (A.ev m.1) (A.ev m.2), z⟫} := by
  obtain ⟨h1, h2, h3, h4⟩ := Pset_params C p hl
  obtain ⟨c0, c1, c2, c3⟩ := corner_inner C p m
  have g : ∀ k : Fin 4, A.ev r / 4 ≤ A.ev (dotA A m (vtx C p k)) / 4 := by
    intro k
    have := A.nonneg_sound (hm k)
    rw [A.ev_sub, ev_dotA_W hW m k] at this
    linarith
  refine frImg_trap_subset_ge h1 h3 h4 ?_ ?_ ?_ ?_
  · rw [c0]; exact g 0
  · rw [c1]; exact g 1
  · rw [c2]; exact g 2
  · rw [c3]; exact g 3

def edgeNormalW (A : Alg) (W : Fin 4 → A.S × A.S) (k : Fin 4) : A.S × A.S :=
  (A.sub (W (k + 1)).2 (W k).2, A.neg (A.sub (W (k + 1)).1 (W k).1))

def sepOneW (A : Alg) (Wp Wq : Fin 4 → A.S × A.S) (k : Fin 4) : Bool :=
  A.nonneg (A.sub (A.add (A.mul (edgeNormalW A Wp k).1 (edgeNormalW A Wp k).1) (A.mul (edgeNormalW A Wp k).2 (edgeNormalW A Wp k).2)) A.one) &&
  (List.finRange 4).all (fun l => A.nonneg (A.sub (dotA A (edgeNormalW A Wp k) (Wp k)) (dotA A (edgeNormalW A Wp k) (Wp l)))) &&
  (List.finRange 4).all (fun l => A.nonneg (A.sub (dotA A (edgeNormalW A Wp k) (Wq l)) (dotA A (edgeNormalW A Wp k) (Wp k))))

def sepOKW (A : Alg) (Wp Wq : Fin 4 → A.S × A.S) (e : ℕ) : Bool :=
  if e < 4 then sepOneW A Wp Wq ⟨e % 4, Nat.mod_lt _ (by norm_num)⟩ else sepOneW A Wq Wp ⟨e % 4, Nat.mod_lt _ (by norm_num)⟩

theorem sepOneW_sound (C : Ctx A α) {p q : PDg A} (hp : 0 < A.ev p.lam) (hq : 0 < A.ev q.lam)
    {Wp Wq : Fin 4 → A.S × A.S} (hWp : vtxOK C p Wp = true) (hWq : vtxOK C q Wq = true) {k : Fin 4}
    (h : sepOneW A Wp Wq k = true) : Disjoint (interior (Pset C p)) (interior (Pset C q)) := by
  unfold sepOneW at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies] at h
  obtain ⟨⟨h0, h1⟩, h2⟩ := h
  have hn := A.nonneg_sound h0
  simp only [A.ev_sub, A.ev_add, A.ev_mul, A.ev_one] at hn
  have hS := side_leW C hp hWp (edgeNormalW A Wp k) (dotA A (edgeNormalW A Wp k) (Wp k)) h1
  have hT := side_geW C hq hWq (edgeNormalW A Wp k) (dotA A (edgeNormalW A Wp k) (Wp k)) h2
  have hm : (pt (A.ev (edgeNormalW A Wp k).1) (A.ev (edgeNormalW A Wp k).2) : Plane) ≠ 0 := by
    intro hz
    have a := congrArg (fun w : Plane => w 0) hz
    have b := congrArg (fun w : Plane => w 1) hz
    simp only [pt_zero, pt_one] at a b
    simp only [PiLp.zero_apply] at a b
    rw [a, b] at hn
    norm_num at hn
  exact disjoint_interior_of_halfplanes hm hS hT

theorem sepOKW_sound (C : Ctx A α) {p q : PDg A} (hp : 0 < A.ev p.lam) (hq : 0 < A.ev q.lam)
    {Wp Wq : Fin 4 → A.S × A.S} (hWp : vtxOK C p Wp = true) (hWq : vtxOK C q Wq = true) {e : ℕ}
    (h : sepOKW A Wp Wq e = true) : Disjoint (interior (Pset C p)) (interior (Pset C q)) := by
  unfold sepOKW at h
  split_ifs at h with hc
  · exact sepOneW_sound C hp hq hWp hWq h
  · exact (sepOneW_sound C hq hp hWq hWp h).symm

def xyOK (C : Ctx A α) (n : ℕ) (XY : Fin n → A.S × A.S) : Bool :=
  (List.finRange n).all fun k => A.isZero (A.sub (XY k).1 (Xd C k)) && A.isZero (A.sub (XY k).2 (Yd C k))

def containOneW (A : Alg) (n : ℕ) (R8 : A.S) (XY : Fin n → A.S × A.S) (W : Fin 4 → A.S × A.S) : Bool :=
  (List.finRange n).all fun k => (List.finRange 4).all fun l => A.nonneg (A.sub R8 (dotA A (XY k) (W l)))

theorem contain_soundW {n : ℕ} (C : Ctx A (2 * Real.pi / n)) {p : PDg A} (hl : 0 < A.ev p.lam) {W : Fin 4 → A.S × A.S}
    (hW : vtxOK C p W = true) {XY : Fin n → A.S × A.S} (hxy : xyOK C n XY = true) {R8 : A.S}
    (h : containOneW A n R8 XY W = true) : Pset C p ⊆ regPoly n (A.ev R8 / 8) := by
  unfold containOneW at h
  simp only [List.all_eq_true, List.mem_finRange, true_implies] at h
  unfold xyOK at hxy
  simp only [List.all_eq_true, List.mem_finRange, true_implies, Bool.and_eq_true] at hxy
  intro z hz k
  obtain ⟨x1, x2⟩ := hxy k
  have a1 := A.isZero_sound _ x1
  have a2 := A.isZero_sound _ x2
  rw [A.ev_sub] at a1 a2
  have h1 := side_leW C hl hW (XY k) R8 (fun l => h k l) hz
  simp only [Set.mem_setOf_eq, inner_eq, pt_zero, pt_one] at h1
  have e1 : A.ev (XY k).1 = 2 * Real.cos ((k : ℕ) * (2 * Real.pi / n)) := by rw [← ev_Xd C k]; linarith
  have e2 : A.ev (XY k).2 = 2 * Real.sin ((k : ℕ) * (2 * Real.pi / n)) := by rw [← ev_Yd C k]; linarith
  rw [e1, e2] at h1
  have e : (k : ℕ) * (2 * Real.pi / n) = 2 * Real.pi * (k : ℕ) / n := by ring
  rw [e] at h1
  rw [inner_eq, wvec_zero, wvec_one]
  linarith

def areaOK16 (C : Ctx A α) (n : ℕ) (R8 : A.S) {m : ℕ} (pd : Fin m → PDg A) : Bool :=
  A.isZero (A.sub (A.mul (A.ofInt 16) (areaSum C pd)) (A.mul (A.ofInt n) (A.mul (A.mul R8 R8) (A.sub (A.ofInt 2) C.tE))))

theorem sum_identity_ρ (n : ℕ) (hn : 3 ≤ n) (C : Ctx A (2 * Real.pi / n)) {m : ℕ} (pd : Fin m → PDg A) (ρ : ℝ)
    (harea : ∑ i, A.ev (pd i).lam ^ 2 * (2 * Real.sin (2 * Real.pi / n)) ^ 2 * (2 * A.ev C.xE + 2 * Real.cos (2 * Real.pi / n))
      = 4 * n * ρ ^ 2 * (2 - 2 * Real.cos (2 * Real.pi / n))) :
    ∑ i, A.ev (pd i).lam ^ 2 * Real.sin (2 * Real.pi / n) * (A.ev C.xE + Real.cos (2 * Real.pi / n))
      = n * (ρ ^ 2 * TT (2 * Real.pi / n)) := by
  obtain ⟨hs, hc⟩ := alpha_facts hn
  have e1 : ∑ i, A.ev (pd i).lam ^ 2 * Real.sin (2 * Real.pi / n) * (A.ev C.xE + Real.cos (2 * Real.pi / n))
      = Real.sin (2 * Real.pi / n) * ∑ i, A.ev (pd i).lam ^ 2 * (A.ev C.xE + Real.cos (2 * Real.pi / n)) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun i _ => by ring)
  have e2 : ∑ i, A.ev (pd i).lam ^ 2 * (2 * Real.sin (2 * Real.pi / n)) ^ 2 * (2 * A.ev C.xE + 2 * Real.cos (2 * Real.pi / n))
      = 8 * Real.sin (2 * Real.pi / n) ^ 2 * ∑ i, A.ev (pd i).lam ^ 2 * (A.ev C.xE + Real.cos (2 * Real.pi / n)) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun i _ => by ring)
  rw [e2] at harea
  rw [e1]
  unfold TT
  field_simp
  nlinarith [harea]

/-- the cover argument, with the hypotheses as propositions -/
theorem thm2_cover_abs (n : ℕ) (hn : 3 ≤ n) (C : Ctx A (2 * Real.pi / n)) (ρ : ℝ) (hρ : 0 < ρ) {m : ℕ}
    (pd : Fin m → PDg A) (hl : ∀ i, 0 < A.ev (pd i).lam) (hsub : ∀ i, Pset C (pd i) ⊆ regPoly n ρ)
    (hdisj : ∀ i j : Fin m, i ≠ j → Disjoint (interior (Pset C (pd i))) (interior (Pset C (pd j))))
    (hsum : ∑ i, A.ev (pd i).lam ^ 2 * Real.sin (2 * Real.pi / n) * (A.ev C.xE + Real.cos (2 * Real.pi / n))
      = n * (ρ ^ 2 * TT (2 * Real.pi / n))) : SimTrapDec (regPoly n ρ) := by
  obtain ⟨hs, hc⟩ := alpha_facts hn
  have hRc := regPoly_convex n ρ
  have hRcl := regPoly_closed n ρ
  have hPc : ∀ i, Convex ℝ (Pset C (pd i)) := fun i => Pset_convex C (pd i)
  have hPcl : ∀ i, IsClosed (Pset C (pd i)) := fun i => Pset_closed C (hl i)
  have hpos_i : ∀ i, 0 ≤ A.ev (pd i).lam ^ 2 * Real.sin (2 * Real.pi / n) * (A.ev C.xE + Real.cos (2 * Real.pi / n)) := by
    intro i
    have := C.x_pos
    have hc0 : 0 < Real.cos (2 * Real.pi / n) := C.cos_pos
    positivity
  have hA : ∑ i, volume (Pset C (pd i)) = ENNReal.ofReal (n * (ρ ^ 2 * TT (2 * Real.pi / n))) := by
    simp_rw [volume_Pset C (hl _)]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hpos_i i), hsum]
  have hB : ∑ _k : Fin n, ENNReal.ofReal (ρ ^ 2 * TT (2 * Real.pi / n)) =
      ENNReal.ofReal (n * (ρ ^ 2 * TT (2 * Real.pi / n))) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg n),
      ENNReal.ofReal_natCast]
  have hge := volume_regPoly_le hn hρ
  rw [hB] at hge
  have hle : ∑ i, volume (Pset C (pd i)) ≤ volume (regPoly n ρ) := by
    rw [← volume_iUnion_sum hPc hPcl hdisj]
    exact measure_mono (Set.iUnion_subset hsub)
  have hvol : ∑ i, volume (Pset C (pd i)) = volume (regPoly n ρ) :=
    le_antisymm hle (by rw [hA]; exact hge)
  have hfin : volume (regPoly n ρ) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hge
  have hcover := cover_of_volume (R := regPoly n ρ) hRc hRcl (regPoly_interior_nonempty n hρ) hfin
    (P := fun i => Pset C (pd i)) hPc hPcl hsub hdisj hvol
  have hx := C.x_pos
  refine SimTrapDec_of_fin (P := fun i => Pset C (pd i)) (c := cMod (2 * Real.pi / n))
    (b := bMod (2 * Real.pi / n) (A.ev C.xE)) (h := 1) one_pos ?_ ?_ (fun i => Pset_simtrap C (hl i)) hcover hdisj
  · unfold bMod; have := C.cos_pos; positivity
  · have : bMod (2 * Real.pi / n) (A.ev C.xE) - 2 * 1 * cMod (2 * Real.pi / n) = A.ev C.xE / Real.sin (2 * Real.pi / n) := by
      unfold bMod cMod; field_simp; ring
    rw [this]; positivity

/-- DCG 19, Thm 2 (geometric half) for `regPoly n`, from exact data with witness vertices -/
theorem thm2_of_cover_W (n : ℕ) (hn : 3 ≤ n) (C : Ctx A (2 * Real.pi / n)) (R8 : A.S) (hR : A.pos R8 = true) {m : ℕ}
    (pd : Fin m → PDg A) (W : Fin m → Fin 4 → A.S × A.S) (XY : Fin n → A.S × A.S)
    (hpos : ∀ i, A.pos (pd i).lam = true) (hxy : xyOK C n XY = true) (hW : ∀ i, vtxOK C (pd i) (W i) = true)
    (hcont : ∀ i, containOneW A n R8 XY (W i) = true)
    (hsep : ∀ i j : Fin m, i < j → ∃ e, sepOKW A (W i) (W j) e = true) (harea : areaOK16 C n R8 pd = true) :
    Thm2Stmt n := by
  have hl : ∀ i, 0 < A.ev (pd i).lam := fun i => A.pos_sound (hpos i)
  have hR0 := A.pos_sound hR
  have hρ : 0 < A.ev R8 / 8 := by positivity
  have hdisj : ∀ i j : Fin m, i ≠ j → Disjoint (interior (Pset C (pd i))) (interior (Pset C (pd j))) := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · obtain ⟨e, he⟩ := hsep i j hlt
      exact sepOKW_sound C (hl i) (hl j) (hW i) (hW j) he
    · obtain ⟨e, he⟩ := hsep j i hlt
      exact (sepOKW_sound C (hl j) (hl i) (hW j) (hW i) he).symm
  have hsub : ∀ i, Pset C (pd i) ⊆ regPoly n (A.ev R8 / 8) := fun i => contain_soundW C (hl i) (hW i) hxy (hcont i)
  have harea' := A.isZero_sound _ harea
  rw [A.ev_sub, A.ev_mul, A.ev_ofInt, ev_areaSum, A.ev_mul, A.ev_ofInt, A.ev_mul, A.ev_mul, A.ev_sub, A.ev_ofInt, C.ev_t, C.ev_s] at harea'
  have hsum := sum_identity_ρ n hn C pd (A.ev R8 / 8) (by
    push_cast at harea'
    have : ∑ i, A.ev (pd i).lam ^ 2 * (2 * Real.sin (2 * Real.pi / n)) ^ 2 * (2 * A.ev C.xE + 2 * Real.cos (2 * Real.pi / n))
        = n * A.ev R8 ^ 2 * (2 - 2 * Real.cos (2 * Real.pi / n)) / 16 := by
      linarith
    rw [this]
    ring)
  intro ρ' hρ'
  have h0 := thm2_cover_abs n hn C (A.ev R8 / 8) hρ pd hl hsub hdisj hsum
  have hs : 0 < ρ' / (A.ev R8 / 8) := div_pos hρ' hρ
  have := SimTrapDec_smul h0 hs
  rw [regPoly_smul hs, div_mul_cancel₀ _ hρ.ne'] at this
  exact this

end Erdos634.Draft.Wk72
