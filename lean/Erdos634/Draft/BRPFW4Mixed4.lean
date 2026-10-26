import Mathlib
import Erdos634.Draft.BRPFW4Mixed2
import Erdos634.Draft.BRPFW4Mixed3
import Erdos634.Draft.BRPFW4K2Final

/-!
Credit: Michael Beeson and Rosu (Lemma 33 and its Remark), Laczkovich, Bonfioli, Zhang, Paliy, Herdt.
# BRPF W4, blocker 2: Lemma 33 (lattice form) with MIXED orientations  (NOTE/UNAUDITED)
`lemma33_final_gen2` : as `lemma33_final_gen` but the run is given only by the printed data: `hT1` (T_1 = Delta_{0,0}, i.e. `alpha` at `U`) and for each `i < n` SOME tile with the
`c` edge `[x(i,0), x(i+1,0)]` north of the base (`hcr`, any orientation); the interior points `x(w,0)`, `w<n`, are not vertices of `T` (`hQnv`).  The orientation of every `T_{i+1}` is DERIVED (printed Remark).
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

theorem lemma33_gen2 (C : CtxBase D e f α β γ L ax ay ε x) {n : ℕ} (hn1 : 1 ≤ n) (hnv : n < f)
    (L32 : L32HypG D (e : ℝ) (f : ℝ) ε x α n)
    (hT1 : UTG D (e : ℝ) (f : ℝ) ε x 0 0)
    (hcr : ∀ i : ℕ, i < n → ∃ (t : Fin N) (k m : Fin 3), k ≠ m ∧ (D.tile t).pts k = lpG (e : ℝ) (f : ℝ) ε x (i : ℝ) 0 ∧
      (D.tile t).pts m = lpG (e : ℝ) (f : ℝ) ε x ((i : ℝ) + 1) 0)
    (hQnv : ∀ w : ℕ, 1 ≤ w → w < n → lpG (e : ℝ) (f : ℝ) ε x (w : ℝ) 0 ∉ Set.range D.target.pts)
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
        (D.tile t').localAngle (lpG (e : ℝ) (f : ℝ) ε x (n : ℝ) 0) = γ) : False := by
  have S := C.S
  have hε := C.e2
  have hu := S.e0
  have huv := S.hef'
  have hnvR : n < f := hnv
  -- H(w) for all 1 ≤ w ≤ n
  have hH : ∀ w : ℕ, 1 ≤ w → w ≤ n → HG D (e : ℝ) (f : ℝ) ε x w := by
    intro w hw1 hwn
    induction w with
    | zero => omega
    | succ k ih =>
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · refine ⟨fun i j hj hij => ?_, fun i j hj hij => ?_⟩
        · have hj0 : j = 0 := by omega
          have hi0 : i = 0 := by omega
          subst hj0 hi0
          simpa using hT1
        · omega
      · exact step33_genG2 C L32 hk (by omega) hnv (ih hk (by omega)) (hcr k (by omega)) (hQnv k hk (by omega))
          (hPG k hk (by omega) (fun j hj => by simpa using (ih hk (by omega)).1 0 j hj (by omega)))
          (hQf k hk (by omega)) (hint k hk (by omega) (fun j hj => by simpa using (ih hk (by omega)).1 0 j hj (by omega)))
  have HTn := hH n hn1 le_rfl
  -- the far row at w = n
  have hnear : ∀ i : ℕ, i < n → ∃ t, HasV D t (lpG (e : ℝ) (f : ℝ) ε x (i : ℝ) (ηw n i))
      (lpG (e : ℝ) (f : ℝ) ε x ((i : ℝ) + 1) (ηw n i)) (lpG (e : ℝ) (f : ℝ) ε x (i : ℝ) (ηw n i + 1)) := by
    intro i hi
    have hU := HTn.1 i (n - 1 - i) (by omega) (by omega)
    have hj : ((n - 1 - i : ℕ) : ℝ) = ηw n i := by
      unfold ηw; rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
    obtain ⟨t, ht⟩ := hU
    exact ⟨t, hasV_congr ht (lpG_congr rfl hj) (lpG_congr rfl hj) (lpG_congr rfl (by rw [hj]))⟩
  have hPn := hPG n hn1 le_rfl (fun j hj => by simpa using HTn.1 0 j hj (by omega))
  have hP1 : lpG (e : ℝ) (f : ℝ) ε x ((0 : ℕ) : ℝ) (ηw n 0 + 1) = lpG (e : ℝ) (f : ℝ) ε x 0 (n : ℝ) :=
    lpG_congr (by simp) (by unfold ηw; simp)
  have hfar := row_orient_full_genG C n (by omega) hnv hnear hPn
    (hQf n hn1 le_rfl) (hint n hn1 le_rfl (fun j hj => by simpa using HTn.1 0 j hj (by omega)))
  obtain ⟨tD, hD⟩ := hfar (n - 1) (by omega)
  -- ∇_{n-1,0}: lp (n) 0, lp (n-1) 1, lp n 1
  have e0 : ηw n (n - 1) = 0 := by
    unfold ηw; rw [Nat.cast_sub (by omega)]; push_cast; ring
  have ed1 : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hD' : HasV D tD (lpG (e : ℝ) (f : ℝ) ε x (((n - 1 : ℕ) : ℝ) + 1) 0)
      (lpG (e : ℝ) (f : ℝ) ε x ((n - 1 : ℕ) : ℝ) (0 + 1))
      (lpG (e : ℝ) (f : ℝ) ε x (((n - 1 : ℕ) : ℝ) + 1) (0 + 1)) :=
    hasV_congr hD (lpG_congr rfl e0) (lpG_congr rfl (by rw [e0])) (lpG_congr rfl (by rw [e0]))
  have hgam := (D_anglesG S hε hD').1
  rw [ed1] at hgam
  -- the stop
  have hVmem : lpG (e : ℝ) (f : ℝ) ε x (n : ℝ) 0 ∈ D.target.carrier := by
    have := (hQf n hn1 le_rfl).1
    exact D.target.isCompact.isClosed.closure_eq ▸ this
  have hVf : lpG (e : ℝ) (f : ℝ) ε x (n : ℝ) 0 ∈ frontier D.target.carrier := hQf n hn1 le_rfl
  obtain ⟨k, m, j, hkm, hkj, hmj, hk, hm, hj⟩ := hD'
  have hkV : (D.tile tD).pts k = lpG (e : ℝ) (f : ℝ) ε x (n : ℝ) 0 := by rw [hk, ed1]
  rcases hstop with hvert | ⟨t', k', m', hk'm', hk', hm1, hmV, hang⟩
  · exact hnoγ tD k (by rw [hkV]; exact hvert) (by rw [hkV]; exact hgam)
  · have hne : tD ≠ t' := by
      rintro rfl
      have hy : ∀ i, (D.tile tD).pts i 1 = 0 → (D.tile tD).pts i = lpG (e : ℝ) (f : ℝ) ε x (n : ℝ) 0 := by
        intro i hi
        rcases fin3_cover k m j hkm hkj hmj i with h | h | h
        · rw [h, hkV]
        · exfalso
          rw [h, hm] at hi
          have : (lpG (e : ℝ) (f : ℝ) ε x ((n - 1 : ℕ) : ℝ) (0 + 1)) 1 = ((0 : ℝ) + 1) * hhG (e : ℝ) (f : ℝ) := lp_snd_eqG
          rw [this] at hi
          have := hhG_pos hu huv
          linarith
        · exfalso
          rw [h, hj] at hi
          have : (lpG (e : ℝ) (f : ℝ) ε x (((n - 1 : ℕ) : ℝ) + 1) (0 + 1)) 1 = ((0 : ℝ) + 1) * hhG (e : ℝ) (f : ℝ) := lp_snd_eqG
          rw [this] at hi
          have := hhG_pos hu huv
          linarith
      exact hmV (hy m' hm1)
    obtain ⟨mm, hfan⟩ := pinfanB_ang D S.hA.hrel S.hA.hirr S.hA.hα S.hA.hβ S.hM.hα' S.hM.hβ' (S.hM.hγ'.trans S.hA.hγdef)
      hVf (hVnv ⟨t', k', m', hk'm', hk', hm1, hmV, hang⟩) tD t' hne Ang.ga Ang.ga (by rw [hgam, S.hA.hγdef]; simp [angValB]) (by rw [hang, S.hA.hγdef]; simp [angValB])
    exact no_two_gammaB _ _ mm hfan ⟨rfl, rfl⟩


/-- **Lemma K (K2) with good ends**: the same, for ends `P_w` that need not be frontier points (interior start, `PGood`). -/
theorem lemma33_final_gen2 (C : CtxBase D e f α β γ L ax ay ε x) {n : ℕ} (hn1 : 1 ≤ n) (hnv : n < f)
    (hT1 : UTG D (e : ℝ) (f : ℝ) ε x 0 0)
    (hcr : ∀ i : ℕ, i < n → ∃ (t : Fin N) (k m : Fin 3), k ≠ m ∧ (D.tile t).pts k = lpG (e : ℝ) (f : ℝ) ε x (i : ℝ) 0 ∧
      (D.tile t).pts m = lpG (e : ℝ) (f : ℝ) ε x ((i : ℝ) + 1) 0)
    (hQnv : ∀ w : ℕ, 1 ≤ w → w < n → lpG (e : ℝ) (f : ℝ) ε x (w : ℝ) 0 ∉ Set.range D.target.pts)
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
  lemma33_gen2 C hn1 hnv
    (lemma32_gen2 C hn1 hnv hcr hQf hQnv (fun w h1 h2 hr => (hPG w h1 h2 hr).toRow) (hQf n hn1 le_rfl) hVnv hnoγ hstop)
    hT1 hcr hQnv hPG hQf hint hVnv hnoγ hstop



end Erdos634.Draft.BRPFW4
