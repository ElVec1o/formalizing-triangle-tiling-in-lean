import Erdos634.Draft.LaczFormal1990F4a
import Erdos634.Draft.LaczFormal1990F3

/-!
# Laczkovich 1990, Lemma 3 geometry (blocker B1), part F4b: vertical sections of a convex compact set are concave

NOTE, UNAUDITED.  Credit: Miklos Laczkovich (Combinatorica 10 (1990), Lemma 3).

`lsec_concave`: for a convex compact `K ⊆ Plane`, `p L(u) + q L(w) ≤ (p+q) L((p u + q w)/(p+q))`, where `L = Lsec K`, as long
as the sections at `u` and `w` are nonempty.  `secSet_nonempty_of_between`: sections between two points of `K` are nonempty.
-/

namespace Erdos634.Laczkovich.L1990F4b

open MeasureTheory Erdos634.Geometry Erdos634.CertCoord Erdos634.Laczkovich.L1990F3

theorem mkPt_apply_eq (z : Plane) : mkPt (z 0) (z 1) = z := by
  ext i; fin_cases i <;> simp

theorem isCompact_secSet (K : Set Plane) (hK : IsCompact K) (x : ℝ) : IsCompact (secSet K x) := by
  have h1 : IsCompact (K ∩ {z : Plane | z 0 = x}) := by
    refine hK.inter_right ?_
    exact isClosed_eq (by fun_prop) continuous_const
  have h2 : IsCompact ((fun z : Plane => z 1) '' (K ∩ {z : Plane | z 0 = x})) :=
    h1.image (by fun_prop)
  convert h2 using 1
  ext y
  simp only [secSet, Set.mem_setOf_eq, Set.mem_image, Set.mem_inter_iff]
  constructor
  · intro hy; exact ⟨mkPt x y, ⟨hy, by simp⟩, by simp⟩
  · rintro ⟨z, ⟨hz, hz0⟩, rfl⟩
    rw [← hz0, mkPt_apply_eq]; exact hz

theorem convex_secSet (K : Set Plane) (hK : Convex ℝ K) (x : ℝ) : Convex ℝ (secSet K x) := by
  intro y1 h1 y2 h2 a b ha hb hab
  have := hK h1 h2 ha hb hab
  show mkPt x (a • y1 + b • y2) ∈ K
  convert this using 1
  ext i; fin_cases i
  · simp [mkPt]
    first | linear_combination (-x) * hab | linear_combination x * hab
  · simp [mkPt]

theorem set_eq_Icc {S : Set ℝ} (hc : IsCompact S) (hne : S.Nonempty) (hcv : Convex ℝ S) :
    S = Set.Icc (sInf S) (sSup S) := by
  ext y
  constructor
  · intro hy; exact ⟨csInf_le hc.bddBelow hy, le_csSup hc.bddAbove hy⟩
  · rintro ⟨h1, h2⟩
    exact hcv.ordConnected.out (hc.sInf_mem hne) (hc.sSup_mem hne) ⟨h1, h2⟩

/-- sections of a convex set between two points of it are nonempty. -/
theorem secSet_nonempty_of_between (K : Set Plane) (hK : Convex ℝ K) {z z' : Plane} (hz : z ∈ K) (hz' : z' ∈ K)
    {x : ℝ} (h1 : z 0 ≤ x) (h2 : x ≤ z' 0) : (secSet K x).Nonempty := by
  by_cases heq : z 0 = z' 0
  · have : x = z 0 := by linarith
    refine ⟨z 1, ?_⟩
    show mkPt x (z 1) ∈ K
    rw [this, mkPt_apply_eq]; exact hz
  · have hlt : z 0 < z' 0 := lt_of_le_of_ne (h1.trans h2) heq
    set l := (x - z 0) / (z' 0 - z 0) with hl
    have hl0 : 0 ≤ l := div_nonneg (by linarith) (by linarith)
    have hl1 : l ≤ 1 := by rw [hl, div_le_one (by linarith)]; linarith
    refine ⟨(1 - l) * z 1 + l * z' 1, ?_⟩
    have hm := hK hz hz' (by linarith : 0 ≤ 1 - l) hl0 (by ring)
    show mkPt x ((1 - l) * z 1 + l * z' 1) ∈ K
    convert hm using 1
    ext i; fin_cases i
    · simp [mkPt]
      rw [hl]; field_simp; ring
    · simp [mkPt]

theorem toReal_vol {S : Set ℝ} (hc : IsCompact S) (hne : S.Nonempty) (hcv : Convex ℝ S) :
    (volume S).toReal = sSup S - sInf S := by
  have hle : sInf S ≤ sSup S := csInf_le hc.bddBelow (hc.sSup_mem hne)
  have e := set_eq_Icc hc hne hcv
  calc (volume S).toReal = (volume (Set.Icc (sInf S) (sSup S))).toReal := by rw [← e]
    _ = sSup S - sInf S := by rw [Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.2 hle)]

theorem comb_mem (K : Set Plane) (hKc : Convex ℝ K) {u w y1 y2 p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hpq : 0 < p + q) (h1 : mkPt u y1 ∈ K) (h2 : mkPt w y2 ∈ K) :
    mkPt ((p * u + q * w) / (p + q)) ((p * y1 + q * y2) / (p + q)) ∈ K := by
  have hm := hKc h1 h2 (div_nonneg hp hpq.le) (div_nonneg hq hpq.le) (by field_simp)
  convert hm using 1
  ext i; fin_cases i
  · simp [mkPt]; field_simp
  · simp [mkPt]; field_simp

/-- **The vertical section length of a convex compact set is concave.** -/
theorem lsec_concave (K : Set Plane) (hK : IsCompact K) (hKc : Convex ℝ K) {u w p q : ℝ}
    (hu : (secSet K u).Nonempty) (hw : (secSet K w).Nonempty) (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : 0 < p + q) :
    p * Lsec K u + q * Lsec K w ≤ (p + q) * Lsec K ((p * u + q * w) / (p + q)) := by
  set x := (p * u + q * w) / (p + q) with hx
  have cu := isCompact_secSet K hK u
  have cw := isCompact_secSet K hK w
  have cx := isCompact_secSet K hK x
  have vu := toReal_vol cu hu (convex_secSet K hKc u)
  have vw := toReal_vol cw hw (convex_secSet K hKc w)
  have hu1 : sSup (secSet K u) ∈ secSet K u := cu.sSup_mem hu
  have hu2 : sInf (secSet K u) ∈ secSet K u := cu.sInf_mem hu
  have hw1 : sSup (secSet K w) ∈ secSet K w := cw.sSup_mem hw
  have hw2 : sInf (secSet K w) ∈ secSet K w := cw.sInf_mem hw
  have hh : mkPt x ((p * sSup (secSet K u) + q * sSup (secSet K w)) / (p + q)) ∈ K :=
    comb_mem K hKc hp hq hpq hu1 hw1
  have hl : mkPt x ((p * sInf (secSet K u) + q * sInf (secSet K w)) / (p + q)) ∈ K :=
    comb_mem K hKc hp hq hpq hu2 hw2
  have hxne : (secSet K x).Nonempty := ⟨_, hh⟩
  have vx := toReal_vol cx hxne (convex_secSet K hKc x)
  have a1 : (p * sSup (secSet K u) + q * sSup (secSet K w)) / (p + q) ≤ sSup (secSet K x) :=
    le_csSup cx.bddAbove hh
  have a2 : sInf (secSet K x) ≤ (p * sInf (secSet K u) + q * sInf (secSet K w)) / (p + q) :=
    csInf_le cx.bddBelow hl
  unfold Lsec
  rw [vu, vw, vx]
  have a3 : (p + q) * ((p * sSup (secSet K u) + q * sSup (secSet K w)) / (p + q)) =
      p * sSup (secSet K u) + q * sSup (secSet K w) := by field_simp
  have a4 : (p + q) * ((p * sInf (secSet K u) + q * sInf (secSet K w)) / (p + q)) =
      p * sInf (secSet K u) + q * sInf (secSet K w) := by field_simp
  have b1 := mul_le_mul_of_nonneg_left a1 hpq.le
  have b2 := mul_le_mul_of_nonneg_left a2 hpq.le
  rw [a3] at b1
  rw [a4] at b2
  nlinarith

end Erdos634.Laczkovich.L1990F4b
