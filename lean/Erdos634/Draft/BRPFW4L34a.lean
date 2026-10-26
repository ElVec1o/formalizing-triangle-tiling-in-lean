import Mathlib
import Erdos634.Draft.SideRunGSourcesB
import Erdos634.Draft.BRPFW4Vertex
import Erdos634.Draft.BRPFW4Pig

/-!
Credit: Michael Beeson and Rosu (Lemma 34, the decomposition of a side into edges and the pigeonhole of stopped ends), Laczkovich, Bonfioli, Zhang, Paliy, Herdt.
# BRPF W4 S6: the typed chain of a side as a chain of oriented edges with fans at the junctions  (NOTE/UNAUDITED, DRAFT)
`Ty.oe`: the letter `A1, A2, B1, B2, C1, C2` as the oriented edge `a>, a<, b>, b<, c>, c<`.  `baseTile_angles`: the angles at the two ends of a base tile.  `chain_junction`: consecutive tiles of
the typed chain `ChainG` of a side carry a fan at their common vertex (`CompatB`, via `pinfanB_ang`).
-/

open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Erdos634.Draft.BRPFW4

open Erdos634.Geometry Erdos634.CertCoord Erdos634.Draft.SideRun Set Erdos634.Draft.SideRunG Erdos634.Draft.APrimeSeat1
  Erdos634.Draft.W2E1 Erdos634.Draft.ThmD

variable {N : ℕ} {D : CongruentDissection N} {e f : ℕ} {α β γ L ax ay : ℝ}

def tyOE : Ty → OE
  | .A1 => .ap | .A2 => .am | .B1 => .bp | .B2 => .bm | .C1 => .cp | .C2 => .cm

theorem baseTile_angles (S : SetupG D e f α β γ L ax ay) {i : Fin N} {t : Ty} {x : ℝ}
    (h : BaseTileG D (e : ℝ) (f : ℝ) i t x) :
    (D.tile i).localAngle (mkPt x 0) = angValB α β (tyOE t).l ∧
    (D.tile i).localAngle (mkPt (x + t.lenG (e : ℝ) (f : ℝ)) 0) = angValB α β (tyOE t).r := by
  obtain ⟨k, m, j, hkm, hkj, hmj, hk, hm, hL, hR⟩ := h
  have hV : HasV D i (mkPt x 0) (mkPt (x + t.lenG (e : ℝ) (f : ℝ)) 0) ((D.tile i).pts j) :=
    ⟨k, m, j, hkm, hkj, hmj, hk, hm, rfl⟩
  have h1 := hV.anglesG S.tile S.hM
  have h2 := hV.rot.anglesG S.tile S.hM
  have hR' : dist (mkPt (x + t.lenG (e : ℝ) (f : ℝ)) 0) ((D.tile i).pts j) = t.sRG (e : ℝ) (f : ℝ) := by
    rw [dist_comm, ← hm]; exact hR
  have hL' : dist ((D.tile i).pts j) (mkPt x 0) = t.sLG (e : ℝ) (f : ℝ) := by
    rw [← hk]; exact hL
  have hγ : γ = 2 * α + β := S.hA.hγdef
  cases t <;> simp only [tyOE, OE.l, OE.r, angValB, Ty.sRG, Ty.sLG] at hR' hL' ⊢
  · -- A1: left beta, right gamma
    exact ⟨by simpa using h1.2.1 hR', by rw [← hγ]; exact h2.2.2 hL'⟩
  · exact ⟨by rw [← hγ]; exact h1.2.2 hR', h2.2.1 hL'⟩
  · exact ⟨h1.1 hR', by rw [← hγ]; exact h2.2.2 hL'⟩
  · exact ⟨by rw [← hγ]; exact h1.2.2 hR', h2.1 hL'⟩
  · exact ⟨h1.1 hR', h2.2.1 hL'⟩
  · exact ⟨h1.2.1 hR', h2.1 hL'⟩

theorem chain_junction (S : SetupG D e f α β γ L ax ay) {m : ℕ} {X : ℕ → ℝ} {tile : ℕ → Fin N} {τ : ℕ → Ty}
    (Ch : ChainG D e f L m X tile τ) {k : ℕ} (hk0 : 0 < k) (hk : k < m) :
    CompatB (tyOE (τ (k - 1))) (tyOE (τ k)) := by
  have hprev := Ch.prev hk0 hk.le
  have hxk0 : 0 < X k := Ch.pos S hk0 hk.le
  have hxkL : X k < L := Ch.lt_L S hk
  obtain ⟨hp, hv⟩ := S.base_frontier hxk0 hxkL
  have hWt := Ch.htile (k - 1) (by omega)
  have hEt := Ch.htile k hk
  have hang1 := (baseTile_angles S hWt).2
  have hang2 := (baseTile_angles S hEt).1
  rw [hprev] at hang1
  have hne : tile (k - 1) ≠ tile k := by
    refine S.baseTile_ne hWt hEt ?_
    have := Ty.lenG_pos S.e0 S.hef' (τ (k - 1))
    intro h; linarith [hprev]
  exact pinfanB_ang D S.hA.hrel S.hA.hirr S.hA.hα S.hA.hβ S.hM.hα' S.hM.hβ' (S.hM.hγ'.trans S.hA.hγdef) hp hv
    (tile (k - 1)) (tile k) hne _ _ hang1 hang2

theorem tyOE_isC {t : Ty} (h : isC (tyOE t) = true) : t = Ty.C1 ∨ t = Ty.C2 := by
  cases t <;> simp [tyOE, isC] at h ⊢

theorem ChB_of_get : ∀ l : List OE, (∀ i (hi : i + 1 < l.length), CompatB l[i] l[i + 1]) → ChB l
  | [], _ => trivial
  | [_], _ => trivial
  | e :: e' :: t, h => by
      refine ⟨h 0 (by simp), ChB_of_get (e' :: t) (fun i hi => ?_)⟩
      have := h (i + 1) (by simpa using hi)
      simpa using this

/-- **The stopped run of the chain** (first half of the proof of Lemma 34): in the typed chain of a side whose first tile does not show `γ` at its left end and whose last tile does not show `γ` at its right
end, there is a maximal block of `c` letters `τ a, …, τ (a+h-1)` (`h ≥ 1`) stopped at both ends: at the start of the side or after a letter with `γ` at its right end; at the end of the side or before a letter with `γ`
at its left end. -/
theorem chain_pig (S : SetupG D e f α β γ L ax ay) {m : ℕ} {X : ℕ → ℝ} {tile : ℕ → Fin N} {τ : ℕ → Ty}
    (Ch : ChainG D e f L m X tile τ)
    (hfirst : (tyOE (τ 0)).l ≠ Ang.ga) (hlast : (tyOE (τ (m - 1))).r ≠ Ang.ga) :
    ∃ a h : ℕ, 0 < h ∧ a + h ≤ m ∧ (∀ i, i < h → τ (a + i) = Ty.C1 ∨ τ (a + i) = Ty.C2) ∧
      (a = 0 ∨ (0 < a ∧ (tyOE (τ (a - 1))).r = Ang.ga)) ∧
      (a + h = m ∨ (a + h < m ∧ (tyOE (τ (a + h))).l = Ang.ga)) := by
  have hm0 := Ch.hm0
  set l : List OE := (List.range m).map (fun i => tyOE (τ i)) with hl
  have hlen : l.length = m := by simp [hl]
  have hget : ∀ i (hi : i < m), l[i]? = some (tyOE (τ i)) := by
    intro i hi; simp [hl, hi]
  have hget' : ∀ i (hi : i < l.length), l[i] = tyOE (τ i) := by
    intro i hi
    have := hget i (by omega)
    rw [List.getElem?_eq_getElem hi] at this
    exact Option.some.inj this
  have hne : l ≠ [] := by
    intro h; have := congrArg List.length h; simp [hlen] at this; omega
  have hch : ChB l := by
    refine ChB_of_get l (fun i hi => ?_)
    rw [hget' i (by omega), hget' (i + 1) hi]
    exact chain_junction S Ch (k := i + 1) (by omega) (by rw [hlen] at hi; omega)
  have hh : ∀ e t, l = e :: t → e.l ≠ Ang.ga := by
    intro e t h
    have h0 := hget 0 (by omega)
    rw [h] at h0
    have : e = tyOE (τ 0) := Option.some.inj (by simpa using h0)
    rw [this]; exact hfirst
  have hl' : ∀ q e, l = q ++ [e] → e.r ≠ Ang.ga := by
    intro q e h
    have hl2 : q.length + 1 = m := by rw [← hlen, h]; simp
    have h0 := hget (m - 1) (by omega)
    rw [h, List.getElem?_append_right (by omega)] at h0
    have h3 : m - 1 - q.length = 0 := by omega
    rw [h3] at h0
    have : e = tyOE (τ (m - 1)) := Option.some.inj (by simpa using h0)
    rw [this]; exact hlast
  obtain ⟨pre, run, post, hdec, hrne, hrc, hpre, hpost⟩ := pigB l hne hch hh hl'
  have hlen2 : m = pre.length + run.length + post.length := by
    rw [← hlen, hdec]; simp; omega
  refine ⟨pre.length, run.length, List.length_pos_iff.mpr hrne, by omega, ?_, ?_, ?_⟩
  · intro i hi
    have h1 := hget (pre.length + i) (by omega)
    rw [hdec, List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
      List.getElem?_append_left hi, List.getElem?_eq_getElem hi] at h1
    have h2 := hrc run[i] (List.getElem_mem hi)
    have h4 : run[i] = tyOE (τ (pre.length + i)) := Option.some.inj h1
    rw [h4] at h2
    exact tyOE_isC h2
  · rcases hpre with h0 | ⟨q, e', hq, her⟩
    · left; simpa using h0
    · right
      have hlq : pre.length = q.length + 1 := by rw [hq]; simp
      refine ⟨by omega, ?_⟩
      have hpq : l[q.length]? = some e' := by
        rw [hdec, hq]; simp [List.getElem?_append_right]
      have h1 := hget q.length (by omega)
      rw [hpq] at h1
      have h4 : e' = tyOE (τ q.length) := Option.some.inj h1
      have h3 : pre.length - 1 = q.length := by omega
      rw [h3, ← h4]; exact her
  · rcases hpost with h0 | ⟨e', q, hq, hel⟩
    · left; rw [h0] at hlen2; simp at hlen2; omega
    · right
      have hlq : post.length = q.length + 1 := by rw [hq]; simp
      refine ⟨by omega, ?_⟩
      have hpq : l[pre.length + run.length]? = some e' := by
        rw [hdec, hq]; simp [List.getElem?_append_right]
      have h1 := hget (pre.length + run.length) (by omega)
      rw [hpq] at h1
      have h4 : e' = tyOE (τ (pre.length + run.length)) := Option.some.inj h1
      rw [← h4]; exact hel

end Erdos634.Draft.BRPFW4
