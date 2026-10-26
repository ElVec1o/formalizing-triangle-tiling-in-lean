import Mathlib
import Erdos634.Draft.BRPFW4PGoodSector
import Erdos634.Draft.BRPFW4Step33b
import Erdos634.Draft.BRPFW4PGoodCorner

/-!
# BRPF W4, session S3: Lemma 33, the induction step H(w) => H(w+1)

NOTE, UNAUDITED.  Credit: Michael Beeson and Rosu (Lemmas 32, 33), Laczkovich, Bonfioli, Zhang, Paliy, Herdt.  Formalization debt.
Script port of `_tmp.lean` (gamma = 2alpha tile) to the paper's tile (lattice `lpG`, frame `CtxBase`, fan layer `BRPFW4Fan`).
-/

open scoped Classical
open Metric
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Erdos634.Draft.BRPFW4

open Erdos634.Geometry Erdos634.CertCoord Erdos634.MarchKillsFan Erdos634.MarchSlots
  Erdos634.MarchInduction Erdos634.RunPartition Erdos634.TilePlacement Erdos634.Draft.SideRun Set
  Erdos634.Draft.ThmDHalf Erdos634.Draft.SideRunG Erdos634.Draft.APrimeSeat1 Erdos634.Draft.ThmDRowFar

variable {N : ℕ} {D : CongruentDissection N} {e f : ℕ} {α β γ L ax ay ε x : ℝ}

theorem step33_genG (C : CtxBase D e f α β γ L ax ay ε x) {n : ℕ} (L32 : L32HypG D (e : ℝ) (f : ℝ) ε x α n)
    {w : ℕ} (hw1 : 1 ≤ w) (hwn : w < n) (hnv : n < f)
    (HTw : HG D (e : ℝ) (f : ℝ) ε x w)
    (hrun : UTG D (e : ℝ) (f : ℝ) ε x (w : ℝ) 0)
    (hPG : PGood D (e : ℝ) (f : ℝ) ε x α β (w : ℝ))
    (hQf : lpG (e : ℝ) (f : ℝ) ε x (w : ℝ) 0 ∈ frontier D.target.carrier)
    (hint : openSegment ℝ (lpG (e : ℝ) (f : ℝ) ε x 0 (w : ℝ)) (lpG (e : ℝ) (f : ℝ) ε x (w : ℝ) 0) ⊆
      interior D.target.carrier) :
    HG D (e : ℝ) (f : ℝ) ε x (w + 1) := by
  have S := C.S
  have hε := C.e2
  have hwv : w < f := by omega
  have hw0 : 0 < w := by omega
  have hwR : (0 : ℝ) < w := by exact_mod_cast hw0
  have hcast : ∀ a b : ℕ, b ≤ a → ((a - b : ℕ) : ℝ) = (a : ℝ) - b := fun a b h => Nat.cast_sub h
  -- the near towers
  have hnear : ∀ i : ℕ, i < w → ∃ t, HasV D t (lpG (e : ℝ) (f : ℝ) ε x (i : ℝ) (ηw w i))
      (lpG (e : ℝ) (f : ℝ) ε x ((i : ℝ) + 1) (ηw w i)) (lpG (e : ℝ) (f : ℝ) ε x (i : ℝ) (ηw w i + 1)) := by
    intro i hi
    have hU := HTw.1 i (w - 1 - i) (by omega) (by omega)
    have hj : ((w - 1 - i : ℕ) : ℝ) = ηw w i := by
      unfold ηw; rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
    obtain ⟨t, ht⟩ := hU
    exact ⟨t, hasV_congr ht (lpG_congr rfl hj) (lpG_congr rfl hj) (lpG_congr rfl (by rw [hj]))⟩
  -- the far row
  have hP1 : lpG (e : ℝ) (f : ℝ) ε x ((0 : ℕ) : ℝ) (ηw w 0 + 1) = lpG (e : ℝ) (f : ℝ) ε x 0 (w : ℝ) :=
    lpG_congr (by simp) (by unfold ηw; simp)
  have hfar := row_orient_full_genG C w hw0 hwv hnear hPG hQf hint
  -- nabla row as `DTG`
  have hDN : ∀ i : ℕ, i < w → DTG D (e : ℝ) (f : ℝ) ε x (i : ℝ) ((w - 1 - i : ℕ) : ℝ) := by
    intro i hi
    have hj : ((w - 1 - i : ℕ) : ℝ) = ηw w i := by
      unfold ηw; rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
    rw [hj]
    exact hfar i hi
  -- the alpha tiles G_j
  have hG : ∀ j : ℕ, j ≤ w → UTG D (e : ℝ) (f : ℝ) ε x ((w - j : ℕ) : ℝ) (j : ℝ) ∨
      BEastG D (e : ℝ) (f : ℝ) ε x α ((w - j : ℕ) : ℝ) (j : ℝ) := by
    intro j hj
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · left
      simpa using hrun
    · rcases Nat.lt_or_ge j w with hjw | hjw
      · -- interior diagonal vertex
        have hjR : (j : ℝ) < w := by exact_mod_cast hjw
        have hj0R : (0 : ℝ) < j := by exact_mod_cast hj0
        have hξ : ((w - j : ℕ) : ℝ) = (w : ℝ) - j := hcast w j hj
        have hxi := diag_vertex_interior S hε hw0 hj0R hjR hint
        have ed1 : ((w - j - 1 : ℕ) : ℝ) = ((w - j : ℕ) : ℝ) - 1 := by
          rw [hξ]; rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
        have e5 : ((w - 1 - (w - j) : ℕ) : ℝ) = (j : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
        have e4 : ((w - 1 - (w - j - 1) : ℕ) : ℝ) = (j : ℝ) := by
          have : w - 1 - (w - j - 1) = j := by omega
          rw [this]
        have u1 : UTG D (e : ℝ) (f : ℝ) ε x (((w - j : ℕ) : ℝ) - 1) (j : ℝ) :=
          UTG_congr (HTw.1 (w - j - 1) j (by omega) (by omega)) ed1 rfl
        have u2 : UTG D (e : ℝ) (f : ℝ) ε x ((w - j : ℕ) : ℝ) ((j : ℝ) - 1) := by
          have := HTw.1 (w - j) (j - 1) (by omega) (by omega)
          exact UTG_congr this rfl (by rw [Nat.cast_sub (by omega)]; simp)
        have d3 : DTG D (e : ℝ) (f : ℝ) ε x (((w - j : ℕ) : ℝ) - 1) ((j : ℝ) - 1) := by
          have := HTw.2 (w - j - 1) (j - 1) (by omega) (by omega)
          exact DTG_congr this ed1 (by rw [Nat.cast_sub (by omega)]; simp)
        have d4 : DTG D (e : ℝ) (f : ℝ) ε x (((w - j : ℕ) : ℝ) - 1) (j : ℝ) :=
          DTG_congr (hDN (w - j - 1) (by omega)) ed1 e4
        have d5 : DTG D (e : ℝ) (f : ℝ) ε x ((w - j : ℕ) : ℝ) ((j : ℝ) - 1) :=
          DTG_congr (hDN (w - j) (by omega)) rfl e5
        have hx' : lpG (e : ℝ) (f : ℝ) ε x ((w - j : ℕ) : ℝ) (j : ℝ) ∈ interior D.target.carrier := by
          rw [hξ]; exact hxi
        exact sector_dichotomy_UDG C hx' u1 u2 d3 d4 d5
      · -- the end P on the side
        have hjw' : j = w := le_antisymm hj hjw
        subst hjw'
        have hη : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj0
        have uD : UTG D (e : ℝ) (f : ℝ) ε x 0 ((j : ℝ) - 1) := by
          have := HTw.1 0 (j - 1) (by omega) (by omega)
          exact UTG_congr this (by simp) (by rw [Nat.cast_sub (by omega)]; simp)
        have dN : DTG D (e : ℝ) (f : ℝ) ε x 0 ((j : ℝ) - 1) := by
          have := hDN 0 (by omega)
          exact DTG_congr this (by simp) (by rw [Nat.sub_zero, Nat.cast_pred hj0])
        have := sector_dichotomy_PDG_good C hη hPG uD dN
        simpa using this
  -- the conclusion
  by_cases hall : ∀ j : ℕ, j ≤ w → UTG D (e : ℝ) (f : ℝ) ε x ((w - j : ℕ) : ℝ) (j : ℝ)
  · -- every G_j is Delta: H(w+1)
    refine ⟨fun i j hj hij => ?_, fun i j hj hij => ?_⟩
    · by_cases hlt : i + j + 1 ≤ w
      · exact HTw.1 i j (by omega) hlt
      · have hij' : i = w - j := by omega
        have := hall j (by omega)
        rw [← hij'] at this
        exact this
    · by_cases hlt : i + j + 2 ≤ w
      · exact HTw.2 i j (by omega) hlt
      · have hij' : j = w - 1 - i := by omega
        have := hDN i (by omega)
        rw [← hij'] at this
        exact this
  · exfalso
    push_neg at hall
    have hex : ∃ j : ℕ, j ≤ w ∧ ¬ UTG D (e : ℝ) (f : ℝ) ε x ((w - j : ℕ) : ℝ) (j : ℝ) := hall
    obtain ⟨js, hjsw, hjsU, hmin⟩ : ∃ js : ℕ, js ≤ w ∧ ¬ UTG D (e : ℝ) (f : ℝ) ε x ((w - js : ℕ) : ℝ) (js : ℝ) ∧
        ∀ j : ℕ, j < js → UTG D (e : ℝ) (f : ℝ) ε x ((w - j : ℕ) : ℝ) (j : ℝ) := by
      refine ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2, fun j hj => ?_⟩
      by_contra hn
      exact Nat.find_min hex hj ⟨by have := (Nat.find_spec hex).1; omega, hn⟩
    have hjs1 : 1 ≤ js := by
      rcases Nat.eq_zero_or_pos js with h0 | h0
      · exfalso; apply hjsU; rw [h0]; simpa using hrun
      · exact h0
    have hBE := (hG js hjsw).resolve_left hjsU
    have hTrap : TrapG D (e : ℝ) (f : ℝ) ε x (w + 1) js := by
      refine ⟨fun i j hj hij => ?_, fun i j hj hij => ?_⟩
      · by_cases hlt : i + j + 1 ≤ w
        · exact HTw.1 i j (by omega) hlt
        · have hij' : i = w - j := by omega
          have := hmin j hj
          rw [← hij'] at this
          exact this
      · by_cases hlt : i + j + 2 ≤ w
        · exact HTw.2 i j (by omega) hlt
        · have hij' : j = w - 1 - i := by omega
          have := hDN i (by omega)
          rw [← hij'] at this
          exact this
    exact L32 (w + 1) js (w - js) hjs1 (by omega) (by omega) (by omega) hTrap hBE

theorem step33G (C : CtxBase D e f α β γ L ax ay ε x) {n : ℕ} (L32 : L32HypG D (e : ℝ) (f : ℝ) ε x α n)
    {w : ℕ} (hw1 : 1 ≤ w) (hwn : w < n) (hnv : n < f)
    (HTw : HG D (e : ℝ) (f : ℝ) ε x w)
    (hrun : UTG D (e : ℝ) (f : ℝ) ε x (w : ℝ) 0)
    (hPf : lpG (e : ℝ) (f : ℝ) ε x 0 (w : ℝ) ∈ frontier D.target.carrier)
    (hPnv : lpG (e : ℝ) (f : ℝ) ε x 0 (w : ℝ) ∉ Set.range D.target.pts)
    (hside : (ε = 1 ∧ gA ax ay (lpG (e : ℝ) (f : ℝ) ε x 0 (w : ℝ)) = 0) ∨
      (ε = -1 ∧ gB L ax ay (lpG (e : ℝ) (f : ℝ) ε x 0 (w : ℝ)) = 0))
    (hQf : lpG (e : ℝ) (f : ℝ) ε x (w : ℝ) 0 ∈ frontier D.target.carrier)
    (hint : openSegment ℝ (lpG (e : ℝ) (f : ℝ) ε x 0 (w : ℝ)) (lpG (e : ℝ) (f : ℝ) ε x (w : ℝ) 0) ⊆
      interior D.target.carrier) :
    HG D (e : ℝ) (f : ℝ) ε x (w + 1) :=
  step33_genG C L32 hw1 hwn hnv HTw hrun
    (PGood_of_frontierG C (by exact_mod_cast (by omega : 0 < w)) hPf hPnv hside hint) hQf hint


end Erdos634.Draft.BRPFW4
