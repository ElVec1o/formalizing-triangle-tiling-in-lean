import Mathlib
import Erdos634.Draft.BRPFW4PGoodWall
import Erdos634.Draft.BRPFW4A2
import Erdos634.Draft.BRPFW4Win
import Erdos634.Draft.ThmDWallEdge

/-!
# BRPF W4, session S3: west edge at the ray UW (window b)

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
  Erdos634.Draft.ThmDHalf Erdos634.Draft.SideRunG Erdos634.Draft.APrimeSeat1

variable {N : ℕ} {D : CongruentDissection N} {e f : ℕ} {α β γ L ax ay ε x : ℝ}

/-- a point strictly between two points of a segment is interior to it -/
theorem openSeg_of_between {a b y1 y2 Q : Plane} (hy1 : y1 ∈ segment ℝ a b) (hy2 : y2 ∈ segment ℝ a b)
    (hne : y1 ≠ y2) (hQ : Q ∈ openSegment ℝ y1 y2) : Q ∈ openSegment ℝ a b := by
  rw [segment_eq_image_lineMap] at hy1 hy2
  obtain ⟨s1, ⟨h10, h11⟩, rfl⟩ := hy1
  obtain ⟨s2, ⟨h20, h21⟩, rfl⟩ := hy2
  rw [openSegment_eq_image_lineMap] at hQ ⊢
  obtain ⟨r, ⟨hr0, hr1⟩, rfl⟩ := hQ
  have hs : s1 ≠ s2 := fun h => hne (by rw [h])
  refine ⟨(1 - r) * s1 + r * s2, ⟨?_, ?_⟩, ?_⟩
  · rcases lt_or_gt_of_ne hs with h | h <;> nlinarith
  · rcases lt_or_gt_of_ne hs with h | h <;> nlinarith
  · simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, smul_eq_mul]
    module

theorem west_edge_at_rayG (C : CtxBase D e f α β γ L ax ay ε x) {w : ℕ} (hw1 : 1 ≤ w) (hwu : w < f)
    (hray : ∀ j : ℕ, j < w → UTG D (e : ℝ) (f : ℝ) ε x 0 (j : ℝ))
    (hint : openSegment ℝ (lpG (e : ℝ) (f : ℝ) ε x 0 0) (lpG (e : ℝ) (f : ℝ) ε x 0 (w : ℝ)) ⊆
      interior D.target.carrier)
    (hT0 : ∃ (ed : Fin N) (k m : Fin 3) (t : ℝ), k ≠ m ∧ (D.tile ed).pts k = lpG (e : ℝ) (f : ℝ) ε x 0 0 ∧ 0 < t ∧
        (D.tile ed).pts m = lpG (e : ℝ) (f : ℝ) ε x 0 t ∧
        (dist ((D.tile ed).pts k) ((D.tile ed).pts m) = ((e : ℝ) * f) ∨
          dist ((D.tile ed).pts k) ((D.tile ed).pts m) = (f : ℝ) ^ 2) ∧
        (∀ i, FXG (e : ℝ) (f : ℝ) ε ((D.tile ed).pts i) ≤ lvG (e : ℝ) (f : ℝ) ε x 0)) :
    ∃ (tE : Fin N) (k m : Fin 3), k ≠ m ∧ FXG (e : ℝ) (f : ℝ) ε ((D.tile tE).pts k) = lvG (e : ℝ) (f : ℝ) ε x 0 ∧
      FXG (e : ℝ) (f : ℝ) ε ((D.tile tE).pts m) = lvG (e : ℝ) (f : ℝ) ε x 0 ∧
      (∀ i, FXG (e : ℝ) (f : ℝ) ε ((D.tile tE).pts i) ≤ lvG (e : ℝ) (f : ℝ) ε x 0) ∧
      lpG (e : ℝ) (f : ℝ) ε x 0 (w : ℝ) ∈ openSegment ℝ ((D.tile tE).pts k) ((D.tile tE).pts m) := by
  by_contra hno
  push_neg at hno
  have S := C.S
  have hε := C.e2
  have hu := S.e0
  have huv := S.hef'
  have hwR : (1 : ℝ) ≤ w := by exact_mod_cast hw1
  set g := FXG (e : ℝ) (f : ℝ) ε with hg
  set c : ℝ := lvG (e : ℝ) (f : ℝ) ε x 0 with hc
  set P := lpG (e : ℝ) (f : ℝ) ε x 0 0 with hPdef
  set Q := lpG (e : ℝ) (f : ℝ) ε x 0 (w : ℝ) with hQdef
  have hgne : g ≠ 0 := FXG_ne hu huv hε
  have hPQ : P ≠ Q := lpG_ne_eta hu huv (by intro h; linarith)
  have hgl : ∀ η : ℝ, g (lpG (e : ℝ) (f : ℝ) ε x 0 η) = c := fun η => FXG_lp hε 0 η
  have hS : segment ℝ P Q ⊆ {y | g y = c} :=
    Erdos634.RunPartition.CSlot.segment_subset_level _ _ (hgl 0) (hgl w)
  -- the ends
  set P' := lpG (e : ℝ) (f : ℝ) ε x 0 (-1) with hP'def
  set Q' := lpG (e : ℝ) (f : ℝ) ε x 0 ((w : ℝ) + 1) with hQ'def
  have hP'm : P ∈ openSegment ℝ P' Q := by
    rw [openSegment_eq_image_lineMap]
    refine ⟨1 / ((w : ℝ) + 1), ⟨by positivity, ?_⟩, ?_⟩
    · rw [div_lt_one (by positivity)]; linarith
    · rw [hP'def, hQdef, lineMap_lpG, hPdef]
      refine lpG_congr (by ring) ?_
      field_simp; ring
  have hQ'm : Q ∈ openSegment ℝ P Q' := by
    rw [openSegment_eq_image_lineMap]
    refine ⟨(w : ℝ) / ((w : ℝ) + 1), ⟨by positivity, ?_⟩, ?_⟩
    · rw [div_lt_one (by positivity)]; linarith
    · rw [hQ'def, hPdef, hQdef, lineMap_lpG]
      refine lpG_congr (by ring) ?_
      field_simp; ring
  -- the wall: the `b`-edges of `Δ_{0,j}`
  have hwall : ∀ y ∈ openSegment ℝ P Q, ∀ j, y ∉ interior (D.tile j).carrier := by
    intro y hy j
    have hys : y ∈ segment ℝ P Q := openSegment_subset_segment ℝ P Q hy
    have hQe : Q = lpG (e : ℝ) (f : ℝ) ε x (0 + (w : ℝ) * 0) (0 + (w : ℝ) * 1) := lpG_congr (by ring) (by ring)
    rw [hQe] at hys
    obtain ⟨i, hi, hyi⟩ := seg_split_lpG (e := (e : ℝ)) (f := (f : ℝ)) (ε := ε) (x := x) (ξ := 0) (η := 0)
      (dξ := 0) (dη := 1) (q := w) hw1 hys
    obtain ⟨t, ht⟩ := hray i hi
    obtain ⟨k, m, j', hkm, hkj, hmj, hk, hm, hj⟩ := ht
    have hseg : y ∈ segment ℝ ((D.tile t).pts k) ((D.tile t).pts j') := by
      rw [hk, hj]
      have ed1 : lpG (e : ℝ) (f : ℝ) ε x (0 + (i : ℝ) * 0) (0 + (i : ℝ) * 1) = lpG (e : ℝ) (f : ℝ) ε x 0 (i : ℝ) :=
        lpG_congr (by ring) (by ring)
      have ed2 : lpG (e : ℝ) (f : ℝ) ε x (0 + ((i : ℝ) + 1) * 0) (0 + ((i : ℝ) + 1) * 1)
          = lpG (e : ℝ) (f : ℝ) ε x 0 ((i : ℝ) + 1) := lpG_congr (by ring) (by ring)
      rw [ed1, ed2] at hyi
      exact hyi
    exact seg_wall D.toDissection hkj hseg j
  -- clamp at `P`: below the base is outside
  have hout : ∀ y ∈ openSegment ℝ P' P, y ∉ D.target.carrier := by
    intro y hy hmem
    rw [openSegment_eq_image_lineMap] at hy
    obtain ⟨τ, ⟨h0, h1⟩, rfl⟩ := hy
    have := (S.mem hmem).1
    rw [hP'def, hPdef, lineMap_lpG, lpG_snd] at this
    have hh := hhG_pos hu huv
    nlinarith [mul_pos (show (0 : ℝ) < 1 - τ by linarith) hh]
  have hclP : ∀ ed ∈ D.toDissection.lineChain g c,
      ¬ Straddles ((D.tile ed.1).edge ed.2) P' P Q := fun ed _ =>
    not_straddles_of_outside D.toDissection hout ed.1 ed.2
  -- clamp at `Q`: from the negated conclusion
  have hclQ : ∀ ed ∈ D.toDissection.lineChain g c,
      ¬ Straddles ((D.tile ed.1).edge ed.2) Q' Q P := by
    intro ed he hstr
    obtain ⟨⟨y1, hy1E, hy1⟩, ⟨y2, hy2E, hy2⟩⟩ := hstr
    obtain ⟨h1, h2, hle⟩ := Dissection.mem_lineChain.mp he
    have hE : (D.tile ed.1).edge ed.2 = segment ℝ ((D.tile ed.1).pts ed.2) ((D.tile ed.1).pts (ed.2 + 1)) := rfl
    rw [hE] at hy1E hy2E
    rw [hQ'def, hQdef, openSegment_eq_image_lineMap] at hy1
    rw [hQdef, hPdef, openSegment_eq_image_lineMap] at hy2
    obtain ⟨τ1, ⟨a1, b1⟩, hy1e⟩ := hy1
    obtain ⟨τ2, ⟨a2, b2⟩, hy2e⟩ := hy2
    rw [lineMap_lpG] at hy1e hy2e
    set η1 : ℝ := ((w : ℝ) + 1) + τ1 * ((w : ℝ) - ((w : ℝ) + 1)) with hη1
    set η2 : ℝ := (w : ℝ) + τ2 * (0 - (w : ℝ)) with hη2
    have hη1w : (w : ℝ) < η1 := by rw [hη1]; nlinarith
    have hηw2 : η2 < (w : ℝ) := by rw [hη2]; nlinarith
    have hy1' : y1 = lpG (e : ℝ) (f : ℝ) ε x 0 η1 := by rw [← hy1e]; exact lpG_congr (by ring) rfl
    have hy2' : y2 = lpG (e : ℝ) (f : ℝ) ε x 0 η2 := by rw [← hy2e]; exact lpG_congr (by ring) rfl
    refine hno ed.1 ed.2 (ed.2 + 1) (fin3_succ_ne ed.2).2.1.symm h1 h2 hle ?_
    refine openSeg_of_between (a := (D.tile ed.1).pts ed.2) (b := (D.tile ed.1).pts (ed.2 + 1)) hy1E hy2E ?_ ?_
    · intro hEq
      rw [hy1', hy2'] at hEq
      have := lpG_eta_eq hu huv hEq
      linarith
    · rw [hy1', hy2', openSegment_eq_image_lineMap]
      refine ⟨(η1 - (w : ℝ)) / (η1 - η2), ⟨div_pos (by linarith) (by linarith), ?_⟩, ?_⟩
      · rw [div_lt_one (by linarith)]; linarith
      · rw [lineMap_lpG, hQdef]
        refine lpG_congr (by ring) ?_
        have hne : η1 - η2 ≠ 0 := (by linarith : 0 < η1 - η2).ne'
        field_simp; ring
  have hrun := run_partition D.toDissection g hgne c hPQ (hgl (-1)) (hgl ((w : ℝ) + 1)) hP'm hQ'm hS hint hwall
    hclP hclQ
  -- the first edge, from `T₀`
  obtain ⟨e0t, k0, m0, t0, hk0m0, hk0, ht0, hm0, hd0, hle0⟩ := hT0
  have hν : t0 ≤ w := by
    by_contra hlt
    push_neg at hlt
    refine hno e0t k0 m0 hk0m0 (by rw [hk0]; exact hgl 0) (by rw [hm0]; exact hgl t0) hle0 ?_
    rw [hk0, hm0, openSegment_eq_image_lineMap]
    refine ⟨(w : ℝ) / t0, ⟨by positivity, ?_⟩, ?_⟩
    · rw [div_lt_one ht0]; exact hlt
    · rw [lineMap_lpG, hQdef]
      refine lpG_congr (by ring) ?_
      field_simp; ring
  have hg0 : g ((D.tile e0t).pts k0) = c := by rw [hk0]; exact hgl 0
  have hg1 : g ((D.tile e0t).pts m0) = c := by rw [hm0]; exact hgl t0
  obtain ⟨e0, he0, hedge0, hdist0⟩ : ∃ e0 ∈ D.toDissection.lineChain g c,
      (D.tile e0.1).edge e0.2 = segment ℝ P (lpG (e : ℝ) (f : ℝ) ε x 0 t0) ∧
      dist ((D.tile e0.1).pts e0.2) ((D.tile e0.1).pts (e0.2 + 1)) =
        dist ((D.tile e0t).pts k0) ((D.tile e0t).pts m0) := by
    rcases pair_index k0 m0 hk0m0 with h | h
    · refine ⟨(e0t, k0), Dissection.mem_lineChain.mpr ⟨?_, ?_, hle0⟩, ?_, ?_⟩
      · exact hg0
      · show g ((D.tile e0t).pts (k0 + 1)) = c
        rw [← h]; exact hg1
      · show segment ℝ ((D.tile e0t).pts k0) ((D.tile e0t).pts (k0 + 1)) = _
        rw [← h, hk0, hm0]
      · show dist ((D.tile e0t).pts k0) ((D.tile e0t).pts (k0 + 1)) = _
        rw [← h]
    · refine ⟨(e0t, m0), Dissection.mem_lineChain.mpr ⟨?_, ?_, hle0⟩, ?_, ?_⟩
      · exact hg1
      · show g ((D.tile e0t).pts (m0 + 1)) = c
        rw [← h]; exact hg0
      · show segment ℝ ((D.tile e0t).pts m0) ((D.tile e0t).pts (m0 + 1)) = _
        rw [← h, hk0, hm0, segment_symm]
      · show dist ((D.tile e0t).pts m0) ((D.tile e0t).pts (m0 + 1)) = _
        rw [← h, dist_comm]
  have hsub0 : (D.tile e0.1).edge e0.2 ⊆ segment ℝ P Q := by
    rw [hedge0]
    refine (convex_segment P Q).segment_subset (left_mem_segment ℝ P Q) ?_
    rw [segment_eq_image_lineMap]
    refine ⟨t0 / (w : ℝ), ⟨by positivity, ?_⟩, ?_⟩
    · rw [div_le_one (by linarith)]; exact hν
    · rw [lineMap_lpG]
      refine lpG_congr (by ring) ?_
      field_simp; ring
  obtain ⟨x', y', z', hxyz⟩ := Erdos634.Draft.W2E1.sum_split_semigroup _
    (fun ed : Fin N × Fin 3 => dist ((D.tile ed.1).pts ed.2) ((D.tile ed.1).pts (ed.2 + 1)))
    ((e : ℝ) * f) ((f : ℝ) ^ 2 - (e : ℝ) ^ 2) ((f : ℝ) ^ 2)
    (dist P Q) (fun ed _ => edge_length_casesG D S.hM ed.1 ed.2)
    (Finset.mem_filter.mpr ⟨he0, hsub0⟩) hrun
  have hdPQ : dist P Q = (w : ℝ) * ((f : ℝ) ^ 2 - (e : ℝ) ^ 2) := by
    rw [hPdef, hQdef]
    exact dist_lpG hu huv hε (by have := S.b_pos; positivity) (by unfold QfG; ring)
  rw [hdist0, hdPQ] at hxyz
  have hℓ : dist ((D.tile e0t).pts k0) ((D.tile e0t).pts m0) = ((e : ℝ) * f) ∨
      dist ((D.tile e0t).pts k0) ((D.tile e0t).pts m0) = (f : ℝ) ^ 2 - (e : ℝ) ^ 2 ∨
      dist ((D.tile e0t).pts k0) ((D.tile e0t).pts m0) = (f : ℝ) ^ 2 := by
    rcases hd0 with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
  have hb := first_len_jbB S.he S.hef S.hco hw1 hwu hℓ hxyz
  rcases hd0 with h | h
  · exact (lens_distinct S.he S.hef S.hco).1 (by have := h.symm.trans hb; linarith)
  · exact (lens_distinct S.he S.hef S.hco).2.2 (hb.symm.trans h)


end Erdos634.Draft.BRPFW4
