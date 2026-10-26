import Mathlib
import Erdos634.Draft.BRPFW4Orient
import Erdos634.Draft.BRPFW4Win
import Erdos634.Draft.ThmDRowFarGeom
import Erdos634.Draft.ThmDRowIntervals

/-!
# BRPF W4, session S3: the far side of a diagonal: the far edges are the lattice a-edges

NOTE, UNAUDITED.  Credit: Michael Beeson and Rosu (Lemmas 32, 33), Laczkovich, Bonfioli, Zhang, Paliy, Herdt.  Formalization debt.
Script port of `_tmp_rowfar.lean` (gamma = 2alpha tile) to the paper's tile (lattice `lpG`, frame `CtxBase`, fan layer `BRPFW4Fan`).
-/

open scoped Classical
open Metric
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Erdos634.Draft.BRPFW4

open Erdos634.Geometry Erdos634.CertCoord Erdos634.MarchKillsFan Erdos634.MarchSlots
  Erdos634.MarchInduction Erdos634.RunPartition Erdos634.TilePlacement Erdos634.Draft.SideRun Set
  Erdos634.Draft.ThmDHalf Erdos634.Draft.SideRunG Erdos634.Draft.APrimeSeat1 Erdos634.Draft.ThmDRowFar Erdos634.Draft.ThmDRowIntervals

variable {N : ℕ} {D : CongruentDissection N} {e f : ℕ} {α β γ L ax ay ε x : ℝ}

theorem fin3_cases : ∀ m j : Fin 3, m ≠ j → j = m + 1 ∨ m = j + 1 := by decide
theorem fin3_ne : ∀ m : Fin 3, m ≠ m + 1 := by decide

theorem max_eq_min_add_one {a b : ℝ} (h : |a - b| = 1) : max a b = min a b + 1 := by
  rcases le_total a b with h1 | h1
  · rw [abs_of_nonpos (by linarith)] at h
    rw [max_eq_right h1, min_eq_left h1]; linarith
  · rw [abs_of_nonneg (by linarith)] at h
    rw [max_eq_left h1, min_eq_right h1]; linarith

theorem near_wall (C : CtxBase D e f α β γ L ax ay ε x) (w : ℕ) (hw0 : 0 < w)
    (hnear : ∀ i : ℕ, i < w → ∃ t, HasV D t (lpG (e : ℝ) (f : ℝ) ε x (i : ℝ) (ηw w i))
      (lpG (e : ℝ) (f : ℝ) ε x ((i : ℝ) + 1) (ηw w i)) (lpG (e : ℝ) (f : ℝ) ε x (i : ℝ) (ηw w i + 1))) :
    ∀ y ∈ openSegment ℝ (lpG (e : ℝ) (f : ℝ) ε x 0 (w : ℝ)) (lpG (e : ℝ) (f : ℝ) ε x (w : ℝ) 0),
      ∀ j, y ∉ interior (D.tile j).carrier := by
  set P := lpG (e : ℝ) (f : ℝ) ε x 0 (w : ℝ) with hPdef
  set Q := lpG (e : ℝ) (f : ℝ) ε x (w : ℝ) 0 with hQdef
  intro y hy j
  have hys : y ∈ segment ℝ P Q := openSegment_subset_segment ℝ P Q hy
  have hQe : Q = lpG (e : ℝ) (f : ℝ) ε x (0 + (w : ℝ) * 1) ((w : ℝ) + (w : ℝ) * (-1)) :=
    lpG_congr (by ring) (by ring)
  rw [hQe] at hys
  obtain ⟨i, hi, hyi⟩ := seg_split_lpG (e := (e : ℝ)) (f := (f : ℝ)) (ε := ε) (x := x) (ξ := 0)
    (η := (w : ℝ)) (dξ := 1) (dη := -1) (q := w) hw0 hys
  obtain ⟨t, k, m, j', hkm, hkj, hmj, hk, hm, hj⟩ := hnear i hi
  have eB : lpG (e : ℝ) (f : ℝ) ε x (0 + ((i : ℝ) + 1) * 1) ((w : ℝ) + ((i : ℝ) + 1) * (-1))
      = lpG (e : ℝ) (f : ℝ) ε x ((i : ℝ) + 1) (ηw w i) := lpG_congr (by ring) (by unfold ηw; ring)
  have eC : lpG (e : ℝ) (f : ℝ) ε x (0 + (i : ℝ) * 1) ((w : ℝ) + (i : ℝ) * (-1))
      = lpG (e : ℝ) (f : ℝ) ε x (i : ℝ) (ηw w i + 1) := lpG_congr (by ring) (by unfold ηw; ring)
  rw [eB, eC] at hyi
  rcases fin3_cases m j' hmj with h | h
  · -- j' = m + 1 : edge m = segment B C
    have hyE : y ∈ (D.tile t).edge m := by
      show y ∈ segment ℝ ((D.tile t).pts m) ((D.tile t).pts (m + 1))
      rw [← h, hj, hm, segment_symm]
      exact hyi
    exact D.toDissection.edge_point_not_interior hyE j
  · have hyE : y ∈ (D.tile t).edge j' := by
      rw [Tri.edge, ← h, hj, hm]
      exact hyi
    exact D.toDissection.edge_point_not_interior hyE j

theorem hfar_of_near_data (C : CtxBase D e f α β γ L ax ay ε x) (w : ℕ) (hw0 : 0 < w) (hwv : w < f)
    (hnear : ∀ i : ℕ, i < w → ∃ t, HasV D t (lpG (e : ℝ) (f : ℝ) ε x (i : ℝ) (ηw w i))
      (lpG (e : ℝ) (f : ℝ) ε x ((i : ℝ) + 1) (ηw w i)) (lpG (e : ℝ) (f : ℝ) ε x (i : ℝ) (ηw w i + 1)))
    (A : Finset (Fin N × Fin 3))
    (hAch : ∀ ed ∈ A, ed ∈ D.toDissection.lineChain (GSG (e : ℝ) (f : ℝ) ε) (-lvG (e : ℝ) (f : ℝ) ε x (w : ℝ)))
    (hsub : ∀ ed ∈ A, (D.tile ed.1).edge ed.2 ⊆
      segment ℝ (lpG (e : ℝ) (f : ℝ) ε x 0 (w : ℝ)) (lpG (e : ℝ) (f : ℝ) ε x (w : ℝ) 0))
    (hsum : ∑ ed ∈ A, dist ((D.tile ed.1).pts ed.2) ((D.tile ed.1).pts (ed.2 + 1)) =
      dist (lpG (e : ℝ) (f : ℝ) ε x 0 (w : ℝ)) (lpG (e : ℝ) (f : ℝ) ε x (w : ℝ) 0))
    (hdisj : ∀ e₁ ∈ A, ∀ e₂ ∈ A, e₁ ≠ e₂ → ((D.tile e₁.1).edge e₁.2 ∩ (D.tile e₂.1).edge e₂.2).Subsingleton) :
    ∀ i : ℕ, i < w → ∃ (t : Fin N) (k m : Fin 3), k ≠ m ∧
      (D.tile t).pts k = lpG (e : ℝ) (f : ℝ) ε x ((i : ℝ) + 1) (ηw w i) ∧
      (D.tile t).pts m = lpG (e : ℝ) (f : ℝ) ε x (i : ℝ) (ηw w i + 1) ∧
      ∀ j, GSG (e : ℝ) (f : ℝ) ε ((D.tile t).pts j) ≤ -lvG (e : ℝ) (f : ℝ) ε x (w : ℝ) := by
  have S := C.S
  have hε := C.e2
  have hu := S.e0
  have huv := S.hef'
  have hh := hhG_pos hu huv
  have hwR : (0 : ℝ) < w := by exact_mod_cast hw0
  set P := lpG (e : ℝ) (f : ℝ) ε x 0 (w : ℝ) with hPdef
  set Q := lpG (e : ℝ) (f : ℝ) ε x (w : ℝ) 0 with hQdef
  set g := GSG (e : ℝ) (f : ℝ) ε with hgdef
  set c : ℝ := -lvG (e : ℝ) (f : ℝ) ε x (w : ℝ) with hcdef
  have hg : g ≠ 0 := GSG_ne hu huv hε
  have hPQ : P ≠ Q := by
    rw [hPdef, hQdef]; exact lpG_ne_eta hu huv hwR.ne'
  have hdiag : ∀ η : ℝ, g (lpG (e : ℝ) (f : ℝ) ε x ((w : ℝ) - η) η) = c := by
    intro η
    rw [hgdef, GSG_lp hε, show (w : ℝ) - η + η = w by ring]
  have hP' : P = lpG (e : ℝ) (f : ℝ) ε x ((w : ℝ) - w) w := lpG_congr (by ring) rfl
  have hQ' : Q = lpG (e : ℝ) (f : ℝ) ε x ((w : ℝ) - 0) 0 := lpG_congr (by ring) rfl
  -- parametrisation of the diagonal segment
  have hparam : ∀ y ∈ segment ℝ P Q, ∃ η : ℝ, 0 ≤ η ∧ η ≤ w ∧
      y = lpG (e : ℝ) (f : ℝ) ε x ((w : ℝ) - η) η := by
    intro y hy
    rw [hP', hQ'] at hy
    obtain ⟨η, h1, h2, h3⟩ := diag_seg_paramG hy
    refine ⟨η, ?_, ?_, h3⟩
    · simpa using h1
    · simpa using h2
    -- total length
  have hdistPQ : dist P Q = (w : ℝ) * ((e : ℝ) * (f : ℝ)) := by
    refine dist_lpG hu huv hε (mul_nonneg hwR.le (mul_pos hu (hu.trans huv)).le) ?_
    unfold QfG; ring
  -- all edges have length a
  have hlen : ∀ ed ∈ A, dist ((D.tile ed.1).pts ed.2) ((D.tile ed.1).pts (ed.2 + 1)) = ((e : ℝ) * (f : ℝ)) := by
    have hcs : ∀ ed ∈ A, dist ((D.tile ed.1).pts ed.2) ((D.tile ed.1).pts (ed.2 + 1)) = (f : ℝ) * e ∨
        dist ((D.tile ed.1).pts ed.2) ((D.tile ed.1).pts (ed.2 + 1)) = (f : ℝ) ^ 2 - (e : ℝ) ^ 2 ∨
        dist ((D.tile ed.1).pts ed.2) ((D.tile ed.1).pts (ed.2 + 1)) = (f : ℝ) ^ 2 := by
      intro ed _
      rcases edge_length_casesG D S.hM ed.1 ed.2 with h | h | h
      · exact Or.inl (by rw [h]; ring)
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    have := all_len_a A (fun ed => dist ((D.tile ed.1).pts ed.2) ((D.tile ed.1).pts (ed.2 + 1))) S.he S.hef S.hco hw0 hwv hcs
      (by rw [hsum, hdistPQ]; ring)
    intro ed hed
    have h' := this ed hed
    simp only at h'
    rw [h']; ring
  -- coordinates of the endpoints
  set ηp : Fin N × Fin 3 → ℝ := fun ed => (D.tile ed.1).pts ed.2 1 / hhG (e : ℝ) (f : ℝ) with hηp
  set ηq : Fin N × Fin 3 → ℝ := fun ed => (D.tile ed.1).pts (ed.2 + 1) 1 / hhG (e : ℝ) (f : ℝ) with hηq
  have hpe : ∀ ed ∈ A, (D.tile ed.1).pts ed.2 = lpG (e : ℝ) (f : ℝ) ε x ((w : ℝ) - ηp ed) (ηp ed) := by
    intro ed he
    obtain ⟨h1, -, -⟩ := Dissection.mem_lineChain.mp (hAch ed he)
    exact onL_eqG hu huv hε (s := w) h1
  have hqe : ∀ ed ∈ A, (D.tile ed.1).pts (ed.2 + 1) = lpG (e : ℝ) (f : ℝ) ε x ((w : ℝ) - ηq ed) (ηq ed) := by
    intro ed he
    obtain ⟨-, h2, -⟩ := Dissection.mem_lineChain.mp (hAch ed he)
    exact onL_eqG hu huv hε (s := w) h2
  have hunit : ∀ ed ∈ A, |ηp ed - ηq ed| = 1 := by
    intro ed he
    have h1 := dist_diagG (x := x) hu huv hε (w : ℝ) (ηp ed) (ηq ed)
    rw [← hpe ed he, ← hqe ed he, hlen ed he] at h1
    have h2 : (0 : ℝ) < ((e : ℝ) * (f : ℝ)) := mul_pos hu (hu.trans huv)
    nlinarith
  have hrange : ∀ ed ∈ A, 0 ≤ ηp ed ∧ ηp ed ≤ w ∧ 0 ≤ ηq ed ∧ ηq ed ≤ w := by
    intro ed he
    have hpm : (D.tile ed.1).pts ed.2 ∈ segment ℝ P Q := hsub ed he (left_mem_segment ℝ _ _)
    have hqm : (D.tile ed.1).pts (ed.2 + 1) ∈ segment ℝ P Q := hsub ed he (right_mem_segment ℝ _ _)
    obtain ⟨η, h0, h1, hη⟩ := hparam _ hpm
    obtain ⟨η', h0', h1', hη'⟩ := hparam _ hqm
    have ed1 : ηp ed = η := by
      show (D.tile ed.1).pts ed.2 1 / hhG (e : ℝ) (f : ℝ) = η
      rw [hη, lp_snd_eqG]; field_simp
    have ed2 : ηq ed = η' := by
      show (D.tile ed.1).pts (ed.2 + 1) 1 / hhG (e : ℝ) (f : ℝ) = η'
      rw [hη', lp_snd_eqG]; field_simp
    exact ⟨by rw [ed1]; exact h0, by rw [ed1]; exact h1, by rw [ed2]; exact h0', by rw [ed2]; exact h1'⟩
  set lo : Fin N × Fin 3 → ℝ := fun ed => min (ηp ed) (ηq ed) with hlo
  have hmax : ∀ ed ∈ A, max (ηp ed) (ηq ed) = lo ed + 1 := fun ed he => max_eq_min_add_one (hunit ed he)
  have hne : ∀ ed ∈ A, ηp ed ≠ ηq ed := by
    intro ed he h
    have := hunit ed he
    rw [h, sub_self] at this
    simp at this
  have hedge_pt : ∀ ed ∈ A, ∀ η : ℝ, lo ed ≤ η → η ≤ lo ed + 1 →
      lpG (e : ℝ) (f : ℝ) ε x ((w : ℝ) - η) η ∈ (D.tile ed.1).edge ed.2 := by
    intro ed he η h1 h2
    have := lp_diag_mem_segG (e := (e : ℝ)) (f := (f : ℝ)) (ε := ε) (x := x) (s := (w : ℝ)) (hne ed he)
      (η := η) h1 (by rw [hmax ed he]; exact h2)
    rw [← hpe ed he, ← hqe ed he] at this
    exact this
  have hedge_param : ∀ ed ∈ A, ∀ y ∈ (D.tile ed.1).edge ed.2, ∃ η : ℝ, lo ed ≤ η ∧ η ≤ lo ed + 1 ∧
      y = lpG (e : ℝ) (f : ℝ) ε x ((w : ℝ) - η) η := by
    intro ed he y hy
    have hy' : y ∈ segment ℝ (lpG (e : ℝ) (f : ℝ) ε x ((w : ℝ) - ηp ed) (ηp ed))
        (lpG (e : ℝ) (f : ℝ) ε x ((w : ℝ) - ηq ed) (ηq ed)) := by
      rw [← hpe ed he, ← hqe ed he]; exact hy
    obtain ⟨η, h1, h2, h3⟩ := diag_seg_paramG hy'
    exact ⟨η, h1, by rw [← hmax ed he]; exact h2, h3⟩
  have hsep : ∀ e₁ e₂ : A, e₁ ≠ e₂ → 1 ≤ |lo e₁.1 - lo e₂.1| := by
    intro e₁ e₂ hne12
    by_contra hlt
    push_neg at hlt
    have hne' : e₁.1 ≠ e₂.1 := fun h => hne12 (Subtype.ext h)
    have h1 := e₁.2
    have h2 := e₂.2
    obtain ⟨hl1, hl2⟩ := abs_lt.mp hlt
    set m := max (lo e₁.1) (lo e₂.1) with hm
    set M := min (lo e₁.1 + 1) (lo e₂.1 + 1) with hM
    have hmM : m < M := by
      apply lt_min <;> apply max_lt <;> linarith
    have mem1 : ∀ η : ℝ, lo e₁.1 ≤ η → η ≤ lo e₁.1 + 1 → lpG (e : ℝ) (f : ℝ) ε x ((w : ℝ) - η) η ∈
        (D.tile e₁.1.1).edge e₁.1.2 := fun η a b => hedge_pt e₁.1 h1 η a b
    have mem2 : ∀ η : ℝ, lo e₂.1 ≤ η → η ≤ lo e₂.1 + 1 → lpG (e : ℝ) (f : ℝ) ε x ((w : ℝ) - η) η ∈
        (D.tile e₂.1.1).edge e₂.1.2 := fun η a b => hedge_pt e₂.1 h2 η a b
    have hsub1 := hdisj e₁.1 h1 e₂.1 h2 hne'
    have z1 : lpG (e : ℝ) (f : ℝ) ε x ((w : ℝ) - m) m ∈
        (D.tile e₁.1.1).edge e₁.1.2 ∩ (D.tile e₂.1.1).edge e₂.1.2 :=
      ⟨mem1 m (le_max_left _ _) (max_le (by linarith) (by linarith)),
       mem2 m (le_max_right _ _) (max_le (by linarith) (by linarith))⟩
    have z2 : lpG (e : ℝ) (f : ℝ) ε x ((w : ℝ) - M) M ∈
        (D.tile e₁.1.1).edge e₁.1.2 ∩ (D.tile e₂.1.1).edge e₂.1.2 :=
      ⟨mem1 M (le_min (by linarith) (by linarith)) (min_le_left _ _),
       mem2 M (le_min (by linarith) (by linarith)) (min_le_right _ _)⟩
    have := lpG_eta_eq hu huv (hsub1 z1 z2)
    linarith
  have hrng : ∀ ed : A, 0 ≤ lo ed.1 ∧ lo ed.1 + 1 ≤ w := by
    intro ed
    obtain ⟨a1, a2, a3, a4⟩ := hrange ed.1 ed.2
    constructor
    · exact le_min a1 a3
    · rw [← hmax ed.1 ed.2]; exact max_le a2 a4
  have hcardA : A.card = w := by
    have h1 : ∑ ed ∈ A, dist ((D.tile ed.1).pts ed.2) ((D.tile ed.1).pts (ed.2 + 1)) = (A.card : ℝ) * ((e : ℝ) * (f : ℝ)) := by
      rw [Finset.sum_congr rfl (fun ed he => hlen ed he), Finset.sum_const, nsmul_eq_mul]
    have h2 : (A.card : ℝ) * ((e : ℝ) * (f : ℝ)) = (w : ℝ) * ((e : ℝ) * (f : ℝ)) := by rw [← h1, hsum, hdistPQ]
    have hu2 : (0 : ℝ) < ((e : ℝ) * (f : ℝ)) := mul_pos hu (hu.trans huv)
    exact_mod_cast mul_right_cancel₀ hu2.ne' h2
  have key := interval_tiling_card (ι := A) (fun ed : A => lo ed.1) w (by simpa using hcardA) hsep hrng
  intro i hi
  have hmR : ((w - 1 - i : ℕ) : ℝ) = (w : ℝ) - 1 - i := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
  obtain ⟨⟨ed, he⟩, hloe⟩ := key (w - 1 - i) (by omega)
  simp only at hloe
  have hfs : ∀ j, g ((D.tile ed.1).pts j) ≤ c := fun j => (Dissection.mem_lineChain.mp (hAch ed he)).2.2 j
  rcases le_total (ηp ed) (ηq ed) with hle | hle
  · have hp : ηp ed = lo ed := by simp [hlo, min_eq_left hle]
    have hq : ηq ed = lo ed + 1 := by rw [← hmax ed he, max_eq_right hle]
    refine ⟨ed.1, ed.2, ed.2 + 1, fin3_ne ed.2, ?_, ?_, hfs⟩
    · rw [hpe ed he]
      exact lpG_congr (by rw [hp, hloe, hmR]; ring) (by rw [hp, hloe, hmR]; unfold ηw; ring)
    · rw [hqe ed he]
      exact lpG_congr (by rw [hq, hloe, hmR]; ring) (by rw [hq, hloe, hmR]; unfold ηw; ring)
  · have hq : ηq ed = lo ed := by simp [hlo, min_eq_right hle]
    have hp : ηp ed = lo ed + 1 := by rw [← hmax ed he, max_eq_left hle]
    refine ⟨ed.1, ed.2 + 1, ed.2, (fin3_ne ed.2).symm, ?_, ?_, hfs⟩
    · rw [hqe ed he]
      exact lpG_congr (by rw [hq, hloe, hmR]; ring) (by rw [hq, hloe, hmR]; unfold ηw; ring)
    · rw [hpe ed he]
      exact lpG_congr (by rw [hp, hloe, hmR]; ring) (by rw [hp, hloe, hmR]; unfold ηw; ring)

theorem hfar_of_near_blocked (C : CtxBase D e f α β γ L ax ay ε x) (w : ℕ) (hw0 : 0 < w) (hwv : w < f)
    (hnear : ∀ i : ℕ, i < w → ∃ t, HasV D t (lpG (e : ℝ) (f : ℝ) ε x (i : ℝ) (ηw w i))
      (lpG (e : ℝ) (f : ℝ) ε x ((i : ℝ) + 1) (ηw w i)) (lpG (e : ℝ) (f : ℝ) ε x (i : ℝ) (ηw w i + 1)))
    (hint : openSegment ℝ (lpG (e : ℝ) (f : ℝ) ε x 0 (w : ℝ)) (lpG (e : ℝ) (f : ℝ) ε x (w : ℝ) 0) ⊆
      interior D.target.carrier)
    (hblock : ∀ ed ∈ D.toDissection.lineChain (GSG (e : ℝ) (f : ℝ) ε) (-lvG (e : ℝ) (f : ℝ) ε x (w : ℝ)),
      (D.tile ed.1).edge ed.2 ⊆ segment ℝ (lpG (e : ℝ) (f : ℝ) ε x 0 (w : ℝ)) (lpG (e : ℝ) (f : ℝ) ε x (w : ℝ) 0)) :
    ∀ i : ℕ, i < w → ∃ (t : Fin N) (k m : Fin 3), k ≠ m ∧
      (D.tile t).pts k = lpG (e : ℝ) (f : ℝ) ε x ((i : ℝ) + 1) (ηw w i) ∧
      (D.tile t).pts m = lpG (e : ℝ) (f : ℝ) ε x (i : ℝ) (ηw w i + 1) ∧
      ∀ j, GSG (e : ℝ) (f : ℝ) ε ((D.tile t).pts j) ≤ -lvG (e : ℝ) (f : ℝ) ε x (w : ℝ) := by
  have S := C.S
  have hε := C.e2
  have hu := S.e0
  have huv := S.hef'
  have hwR : (0 : ℝ) < w := by exact_mod_cast hw0
  set P := lpG (e : ℝ) (f : ℝ) ε x 0 (w : ℝ) with hPdef
  set Q := lpG (e : ℝ) (f : ℝ) ε x (w : ℝ) 0 with hQdef
  set g := GSG (e : ℝ) (f : ℝ) ε with hgdef
  set c : ℝ := -lvG (e : ℝ) (f : ℝ) ε x (w : ℝ) with hcdef
  have hg : g ≠ 0 := GSG_ne hu huv hε
  have hPQ : P ≠ Q := by
    rw [hPdef, hQdef]; exact lpG_ne_eta hu huv hwR.ne'
  have hdiag : ∀ η : ℝ, g (lpG (e : ℝ) (f : ℝ) ε x ((w : ℝ) - η) η) = c := by
    intro η
    rw [hgdef, GSG_lp hε, show (w : ℝ) - η + η = w by ring]
  have hP' : P = lpG (e : ℝ) (f : ℝ) ε x ((w : ℝ) - w) w := lpG_congr (by ring) rfl
  have hQ' : Q = lpG (e : ℝ) (f : ℝ) ε x ((w : ℝ) - 0) 0 := lpG_congr (by ring) rfl
  have hS : segment ℝ P Q ⊆ {y | g y = c} := by
    intro y hy
    rw [hP', hQ'] at hy
    obtain ⟨η, -, -, rfl⟩ := diag_seg_paramG hy
    exact hdiag η
  have hwall : ∀ y ∈ openSegment ℝ P Q, ∀ j, y ∉ interior (D.tile j).carrier :=
    near_wall C w hw0 hnear
  obtain ⟨hsum, -, hdisj⟩ := far_chain_blocked D.toDissection g c hg hPQ hS hint hwall hblock
  exact hfar_of_near_data C w hw0 hwv hnear _ (fun ed he => he) hblock hsum hdisj


theorem hfar_of_near (C : CtxBase D e f α β γ L ax ay ε x) (w : ℕ) (hw0 : 0 < w) (hwv : w < f)
    (hnear : ∀ i : ℕ, i < w → ∃ t, HasV D t (lpG (e : ℝ) (f : ℝ) ε x (i : ℝ) (ηw w i))
      (lpG (e : ℝ) (f : ℝ) ε x ((i : ℝ) + 1) (ηw w i)) (lpG (e : ℝ) (f : ℝ) ε x (i : ℝ) (ηw w i + 1)))
    (hP : lpG (e : ℝ) (f : ℝ) ε x ((0 : ℕ) : ℝ) (ηw w 0 + 1) ∈ frontier D.target.carrier)
    (hQ : lpG (e : ℝ) (f : ℝ) ε x (w : ℝ) 0 ∈ frontier D.target.carrier)
    (hint : openSegment ℝ (lpG (e : ℝ) (f : ℝ) ε x 0 (w : ℝ)) (lpG (e : ℝ) (f : ℝ) ε x (w : ℝ) 0) ⊆
      interior D.target.carrier) :
    ∀ i : ℕ, i < w → ∃ (t : Fin N) (k m : Fin 3), k ≠ m ∧
      (D.tile t).pts k = lpG (e : ℝ) (f : ℝ) ε x ((i : ℝ) + 1) (ηw w i) ∧
      (D.tile t).pts m = lpG (e : ℝ) (f : ℝ) ε x (i : ℝ) (ηw w i + 1) ∧
      ∀ j, GSG (e : ℝ) (f : ℝ) ε ((D.tile t).pts j) ≤ -lvG (e : ℝ) (f : ℝ) ε x (w : ℝ) := by
  have hS := C.S
  have hε := C.e2
  have hu := hS.e0
  have huv := hS.hef'
  have hwR : (0 : ℝ) < w := by exact_mod_cast hw0
  have hPeq : lpG (e : ℝ) (f : ℝ) ε x ((0 : ℕ) : ℝ) (ηw w 0 + 1) = lpG (e : ℝ) (f : ℝ) ε x 0 (w : ℝ) :=
    lpG_congr (by simp) (by unfold ηw; simp)
  rw [hPeq] at hP
  have hPQ : lpG (e : ℝ) (f : ℝ) ε x 0 (w : ℝ) ≠ lpG (e : ℝ) (f : ℝ) ε x (w : ℝ) 0 :=
    lpG_ne_eta hu huv hwR.ne'
  have hseg : segment ℝ (lpG (e : ℝ) (f : ℝ) ε x 0 (w : ℝ)) (lpG (e : ℝ) (f : ℝ) ε x (w : ℝ) 0) ⊆
      {y | GSG (e : ℝ) (f : ℝ) ε y = -lvG (e : ℝ) (f : ℝ) ε x (w : ℝ)} := by
    intro y hy
    have hP' : lpG (e : ℝ) (f : ℝ) ε x 0 (w : ℝ) = lpG (e : ℝ) (f : ℝ) ε x ((w : ℝ) - w) w := lpG_congr (by ring) rfl
    have hQ' : lpG (e : ℝ) (f : ℝ) ε x (w : ℝ) 0 = lpG (e : ℝ) (f : ℝ) ε x ((w : ℝ) - 0) 0 := lpG_congr (by ring) rfl
    rw [hP', hQ'] at hy
    obtain ⟨η, -, -, rfl⟩ := diag_seg_paramG hy
    show GSG (e : ℝ) (f : ℝ) ε (lpG (e : ℝ) (f : ℝ) ε x ((w : ℝ) - η) η) = _
    rw [GSG_lp hε, show (w : ℝ) - η + η = w by ring]
  exact hfar_of_near_blocked C w hw0 hwv hnear hint
    (chain_sub_of_frontier D.toDissection (GSG (e : ℝ) (f : ℝ) ε) (-lvG (e : ℝ) (f : ℝ) ε x (w : ℝ))
      (GSG_ne hu huv hε) hPQ hseg hint hP hQ)


end Erdos634.Draft.BRPFW4
