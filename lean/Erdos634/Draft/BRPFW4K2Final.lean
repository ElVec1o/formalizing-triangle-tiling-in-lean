import Mathlib
import Erdos634.Draft.BRPFW4K2
import Erdos634.Draft.BRPFW4L32

/-!
# BRPF W4, session S3: Lemma 33 with Lemma 32 supplied (final lattice form)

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

theorem lemma33_final (C : CtxBase D e f α β γ L ax ay ε x) {n : ℕ} (hn1 : 1 ≤ n) (hnv : n < f)
    (hrun : ∀ i : ℕ, i < n → UTG D (e : ℝ) (f : ℝ) ε x (i : ℝ) 0)
    (hPf : ∀ w : ℕ, 1 ≤ w → w ≤ n → lpG (e : ℝ) (f : ℝ) ε x 0 (w : ℝ) ∈ frontier D.target.carrier ∧
      lpG (e : ℝ) (f : ℝ) ε x 0 (w : ℝ) ∉ Set.range D.target.pts ∧
      ((ε = 1 ∧ gA ax ay (lpG (e : ℝ) (f : ℝ) ε x 0 (w : ℝ)) = 0) ∨
        (ε = -1 ∧ gB L ax ay (lpG (e : ℝ) (f : ℝ) ε x 0 (w : ℝ)) = 0)))
    (hQf : ∀ w : ℕ, 1 ≤ w → w ≤ n → lpG (e : ℝ) (f : ℝ) ε x (w : ℝ) 0 ∈ frontier D.target.carrier)
    (hint : ∀ w : ℕ, 1 ≤ w → w ≤ n →
      openSegment ℝ (lpG (e : ℝ) (f : ℝ) ε x 0 (w : ℝ)) (lpG (e : ℝ) (f : ℝ) ε x (w : ℝ) 0) ⊆
        interior D.target.carrier)
    (hVnv : (∃ (t' : Fin N) (k m : Fin 3), k ≠ m ∧ (D.tile t').pts k = lpG (e : ℝ) (f : ℝ) ε x (n : ℝ) 0 ∧
        (D.tile t').pts m 1 = 0 ∧ (D.tile t').pts m ≠ lpG (e : ℝ) (f : ℝ) ε x (n : ℝ) 0 ∧
        (D.tile t').localAngle (lpG (e : ℝ) (f : ℝ) ε x (n : ℝ) 0) = γ) →
      lpG (e : ℝ) (f : ℝ) ε x (n : ℝ) 0 ∉ Set.range D.target.pts)
    (hnoγ : ∀ (t : Fin N) (k : Fin 3), (D.tile t).pts k ∈ Set.range D.target.pts →
      (D.tile t).localAngle ((D.tile t).pts k) ≠ γ)
    (hstop : lpG (e : ℝ) (f : ℝ) ε x (n : ℝ) 0 ∈ Set.range D.target.pts ∨
      ∃ (t' : Fin N) (k m : Fin 3), k ≠ m ∧ (D.tile t').pts k = lpG (e : ℝ) (f : ℝ) ε x (n : ℝ) 0 ∧
        (D.tile t').pts m 1 = 0 ∧ (D.tile t').pts m ≠ lpG (e : ℝ) (f : ℝ) ε x (n : ℝ) 0 ∧
        (D.tile t').localAngle (lpG (e : ℝ) (f : ℝ) ε x (n : ℝ) 0) = γ) : False :=
  lemma33G C hn1 hnv (lemma32 C hn1 hnv hrun hPf (hQf n hn1 le_rfl) hVnv hnoγ hstop) hrun hPf hQf hint hVnv hnoγ hstop


/-- **Lemma K (K2) with good ends**: the same, for ends `P_w` that need not be frontier points (interior start, `PGood`). -/
theorem lemma33_final_gen (C : CtxBase D e f α β γ L ax ay ε x) {n : ℕ} (hn1 : 1 ≤ n) (hnv : n < f)
    (hrun : ∀ i : ℕ, i < n → UTG D (e : ℝ) (f : ℝ) ε x (i : ℝ) 0)
    (hPG : ∀ w : ℕ, 1 ≤ w → w ≤ n → (∀ j : ℕ, j < w → UTG D (e : ℝ) (f : ℝ) ε x 0 (j : ℝ)) →
      PGood D (e : ℝ) (f : ℝ) ε x α β (w : ℝ))
    (hQf : ∀ w : ℕ, 1 ≤ w → w ≤ n → lpG (e : ℝ) (f : ℝ) ε x (w : ℝ) 0 ∈ frontier D.target.carrier)
    (hint : ∀ w : ℕ, 1 ≤ w → w ≤ n → (∀ j : ℕ, j < w → UTG D (e : ℝ) (f : ℝ) ε x 0 (j : ℝ)) →
      openSegment ℝ (lpG (e : ℝ) (f : ℝ) ε x 0 (w : ℝ)) (lpG (e : ℝ) (f : ℝ) ε x (w : ℝ) 0) ⊆
        interior D.target.carrier)
    (hVnv : (∃ (t' : Fin N) (k m : Fin 3), k ≠ m ∧ (D.tile t').pts k = lpG (e : ℝ) (f : ℝ) ε x (n : ℝ) 0 ∧
        (D.tile t').pts m 1 = 0 ∧ (D.tile t').pts m ≠ lpG (e : ℝ) (f : ℝ) ε x (n : ℝ) 0 ∧
        (D.tile t').localAngle (lpG (e : ℝ) (f : ℝ) ε x (n : ℝ) 0) = γ) →
      lpG (e : ℝ) (f : ℝ) ε x (n : ℝ) 0 ∉ Set.range D.target.pts)
    (hnoγ : ∀ (t : Fin N) (k : Fin 3), (D.tile t).pts k ∈ Set.range D.target.pts →
      (D.tile t).localAngle ((D.tile t).pts k) ≠ γ)
    (hstop : lpG (e : ℝ) (f : ℝ) ε x (n : ℝ) 0 ∈ Set.range D.target.pts ∨
      ∃ (t' : Fin N) (k m : Fin 3), k ≠ m ∧ (D.tile t').pts k = lpG (e : ℝ) (f : ℝ) ε x (n : ℝ) 0 ∧
        (D.tile t').pts m 1 = 0 ∧ (D.tile t').pts m ≠ lpG (e : ℝ) (f : ℝ) ε x (n : ℝ) 0 ∧
        (D.tile t').localAngle (lpG (e : ℝ) (f : ℝ) ε x (n : ℝ) 0) = γ) : False :=
  lemma33_gen C hn1 hnv
    (lemma32_gen C hn1 hnv hrun (fun w h1 h2 hr => (hPG w h1 h2 hr).toRow) (hQf n hn1 le_rfl) hVnv hnoγ hstop)
    hrun hPG hQf hint hVnv hnoγ hstop


end Erdos634.Draft.BRPFW4
