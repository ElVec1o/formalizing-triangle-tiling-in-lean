import Mathlib
import Erdos634.Draft.BRPFW4Mixed4
import Erdos634.Draft.BRPFW4Interior

/-!
Credit: Michael Beeson and Rosu (Lemma 33 and its Remark), Laczkovich, Bonfioli, Zhang, Paliy, Herdt.
# BRPF W4, blocker 2: Lemma 33 for an interior start, MIXED orientations, lattice form  (NOTE/UNAUDITED)
`lemma33_interiorG2` : `lemma33_interiorG` with `hrun` replaced by `hT1` and `hcr` (see `BRPFW4Mixed4`).
-/

open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Erdos634.Draft.BRPFW4

open Erdos634.Geometry Erdos634.CertCoord Erdos634.MarchKillsFan Erdos634.MarchSlots
  Erdos634.MarchInduction Erdos634.RunPartition Erdos634.Draft.SideRun Set Erdos634.Draft.APrimeSeat1
  Erdos634.Draft.APrimeLeg Erdos634.Draft.SideRunG

variable {N : ℕ} {D : CongruentDissection N} {e f : ℕ} {α β γ L ax ay ε x : ℝ}

theorem pts_mem_target' (D : CongruentDissection N) (t : Fin N) (k : Fin 3) : (D.tile t).pts k ∈ D.target.carrier :=
  pts_mem_target D.toDissection t k

theorem lemma33_interiorG2 (C : CtxBase D e f α β γ L ax ay ε x) {n : ℕ} (hn1 : 1 ≤ n) (hnu : n < f)
    (hT1 : UTG D (e : ℝ) (f : ℝ) ε x 0 0)
    (hcr : ∀ i : ℕ, i < n → ∃ (t : Fin N) (k m : Fin 3), k ≠ m ∧ (D.tile t).pts k = lpG (e : ℝ) (f : ℝ) ε x (i : ℝ) 0 ∧
      (D.tile t).pts m = lpG (e : ℝ) (f : ℝ) ε x ((i : ℝ) + 1) 0)
    (hQnv : ∀ w : ℕ, 1 ≤ w → w < n → lpG (e : ℝ) (f : ℝ) ε x (w : ℝ) 0 ∉ Set.range D.target.pts)
    (hch : ∀ j : ℕ, 1 ≤ j → lpG (e : ℝ) (f : ℝ) ε x 0 (j : ℝ) ∈ D.target.carrier →
      openSegment ℝ (lpG (e : ℝ) (f : ℝ) ε x 0 0) (lpG (e : ℝ) (f : ℝ) ε x 0 (j : ℝ)) ⊆
        interior D.target.carrier)
    (hT0 : ∃ (ed : Fin N) (k m : Fin 3) (t : ℝ), k ≠ m ∧ (D.tile ed).pts k = lpG (e : ℝ) (f : ℝ) ε x 0 0 ∧ 0 < t ∧
        (D.tile ed).pts m = lpG (e : ℝ) (f : ℝ) ε x 0 t ∧
        (dist ((D.tile ed).pts k) ((D.tile ed).pts m) = ((e : ℝ) * f) ∨
          dist ((D.tile ed).pts k) ((D.tile ed).pts m) = (f : ℝ) ^ 2) ∧
        (∀ i, FXG (e : ℝ) (f : ℝ) ε ((D.tile ed).pts i) ≤ lvG (e : ℝ) (f : ℝ) ε x 0))
    (hVnv : (∃ (t' : Fin N) (k m : Fin 3), k ≠ m ∧ (D.tile t').pts k = lpG (e : ℝ) (f : ℝ) ε x (n : ℝ) 0 ∧
        (D.tile t').pts m 1 = 0 ∧ (D.tile t').pts m ≠ lpG (e : ℝ) (f : ℝ) ε x (n : ℝ) 0 ∧
        (D.tile t').localAngle (lpG (e : ℝ) (f : ℝ) ε x (n : ℝ) 0) = γ) →
      lpG (e : ℝ) (f : ℝ) ε x (n : ℝ) 0 ∉ Set.range D.target.pts)
    (hnoγ : ∀ (t : Fin N) (k : Fin 3), (D.tile t).pts k ∈ Set.range D.target.pts →
      (D.tile t).localAngle ((D.tile t).pts k) ≠ γ)
    (hstop : lpG (e : ℝ) (f : ℝ) ε x (n : ℝ) 0 ∈ Set.range D.target.pts ∨
      ∃ (t' : Fin N) (k m : Fin 3), k ≠ m ∧ (D.tile t').pts k = lpG (e : ℝ) (f : ℝ) ε x (n : ℝ) 0 ∧
        (D.tile t').pts m 1 = 0 ∧ (D.tile t').pts m ≠ lpG (e : ℝ) (f : ℝ) ε x (n : ℝ) 0 ∧
        (D.tile t').localAngle (lpG (e : ℝ) (f : ℝ) ε x (n : ℝ) 0) = γ) : False := by
  have S := C.S
  have hnv : n < f := hnu
  have hQmem : ∀ w : ℕ, 1 ≤ w → w ≤ n → lpG (e : ℝ) (f : ℝ) ε x (w : ℝ) 0 ∈ D.target.carrier := by
    intro w hw1 hwn
    obtain ⟨t, k', m', -, -, hm'⟩ := hcr (w - 1) (by omega)
    have := Erdos634.Draft.BRPFW4.pts_mem_target' D t m'
    have ed : ((w - 1 : ℕ) : ℝ) + 1 = (w : ℝ) := by rw [Nat.cast_sub hw1]; simp
    rwa [hm', ed] at this
  have hQf : ∀ w : ℕ, 1 ≤ w → w ≤ n → lpG (e : ℝ) (f : ℝ) ε x (w : ℝ) 0 ∈ frontier D.target.carrier := by
    intro w hw1 hwn
    have h0 : (lpG (e : ℝ) (f : ℝ) ε x (w : ℝ) 0) 1 = 0 := by rw [lpG_snd]; ring
    refine Erdos634.Draft.ThmDRun.frontier_of_dir (f := fun q => q 1) D.target.isCompact.isClosed
      (fun y hy => (S.mem hy).1) (hQmem w hw1 hwn) h0 (EuclideanSpace.single 1 (-1)) ?_
    intro s hs
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, EuclideanSpace.single_apply]
    simp [h0, hs]
  refine lemma33_final_gen2 C hn1 hnv hT1 hcr hQnv
    (fun w h1 h2 hr => (PGood_at_ray_intG C h1 (by omega) hr hch hT0).2) hQf
    (fun w h1 h2 hr => ?_) hVnv hnoγ hstop
  have hPi := (PGood_at_ray_intG C h1 (by omega) hr hch hT0).1
  exact D.target.convex.openSegment_interior_closure_subset_interior hPi (subset_closure (hQmem w h1 h2))




end Erdos634.Draft.BRPFW4
