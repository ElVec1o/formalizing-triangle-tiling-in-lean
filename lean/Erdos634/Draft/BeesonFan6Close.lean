import Erdos634.Draft.BeesonFan5L8PR
import Erdos634.Draft.BeesonMap33b
import Erdos634.RouteOneThroughEdge

/-!
# VertexFan 6, part 1: Beeson-Rosu (2607.23453 v2) Lemma 31, facts (D), (E) and the pigeonhole: the common closing step of the case tree

NOTE, UNAUDITED.  Credit: Michael Beeson and Rosu (2607.23453 v2, Lemma 31, facts (B), (D), (E) and "the pigeon-hole argument"; improved
version of Lemma 8 of Beeson 1206.2229 v4), Zhang, Laczkovich, Paliy.  Formalization debt, not progress on the /goal outcomes.

Every branch of the printed case tree of Lemma 31 (the "neither of `P`, `Q` is a vertex" step, Case 1a, Case 1b, the first sub-branch of
Case 1c, Case 2) ends the same way: "by (E) the hypothesis of (D) holds, so by (D) every tile northwest of `PR` has its `a` edge on `PR`,
and the pigeon-hole argument gives a contradiction".  The hypothesis of (D) is: `R` lies on a side of `ABC`, or `R` lies strictly inside an
edge of a tile that does not lie along the line `PR`.

On a real `CongruentDissection` (Tile 1 = tile `i₁`, `PR` its `b` edge, `gamma` of Tile 1 at `R`, line `f = c`, northwest tiles = the chain
`lineChain (-f) (-c)`) this file proves that closing step, with printed (E) as a theorem:

* `no_straddle_P`: no northwest chain edge has `P` (a boundary point) in its interior (Tile 1 contributes a positive angle at `P`).
* `no_straddle_R_side` (printed (E), "`R` on a side", `pi + gamma > pi`) and `no_straddle_R_int` (printed (E), "`R` inside an edge of a
  tile not along `PR`", `pi + gamma + pi > 2 pi`): no northwest chain edge has `R` in its interior.
* `lemma31_close_side`, `lemma31_close_interior`: the contradiction, for the two printed forms of the hypothesis of (D).  The
  printed (B) (no northwest tile has its `gamma` at `P`) stays a hypothesis `hPγ`; `hRγ` ("none at `R`") is DERIVED in both.

NOT here (the residual of R-L31): printed (A) (which supplies `hPγ`: tile-by-tile description of the boundary segment `AP`), printed (C)
(a tile adjacent to `PR` at `P`; corner angle sum), the derivations that put each case into one of the two hypotheses (`Q` a corner with
angle `beta`: `R` on the side `CB`; Tile 4 with its `alpha` angle at `Q` and an edge longer than `|QR|` along `QR`: `R` inside that edge;
`lemma31_R_in_edge` below gives that last step), the final branch of Case 1c, and hypothesis (iv).
-/

open Erdos634.Geometry Erdos634.BeesonMap22a Erdos634.BeesonFan3 Erdos634.BeesonFan5 MeasureTheory Set

namespace Erdos634.BeesonFan6

variable {N : ℕ}

/-- the local angle of the target at a boundary point is at most `pi`. -/
theorem target_localAngle_le_pi (D : Dissection N) {p : Plane} (hp : p ∈ frontier D.target.carrier) :
    D.target.localAngle p ≤ Real.pi := by
  by_cases hv : p ∈ Set.range D.target.pts
  · obtain ⟨j, rfl⟩ := hv
    rw [Tri.localAngle_vertex]
    exact (Erdos634.RouteOneVertexKill.cornerAngle_lt_pi D.target j).le
  · rw [D.target.localAngle_frontier hp hv]

/-- two distinct tiles have local angles summing to at most `pi` at any boundary point (corners included). -/
theorem pair_le_pi_frontier (D : Dissection N) {p : Plane} (hp : p ∈ frontier D.target.carrier) {i j : Fin N}
    (hij : i ≠ j) : (D.tile i).localAngle p + (D.tile j).localAngle p ≤ Real.pi := by
  have htot := D.sum_localAngle_eq p
  have h1 := target_localAngle_le_pi D hp
  have hle : ∑ k ∈ ({i, j} : Finset (Fin N)), (D.tile k).localAngle p ≤ ∑ k, (D.tile k).localAngle p :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun k _ _ => Tri.localAngle_nonneg _ _)
  rw [Finset.sum_pair hij] at hle
  linarith

/-- a point in the open edge `(pts m, pts (m+1))` of a tile has local angle `pi`. -/
theorem localAngle_pi_of_open_edge (T : Tri) (m : Fin 3) {W : Plane}
    (hW : W ∈ openSegment ℝ (T.pts m) (T.pts (m + 1))) : T.localAngle W = Real.pi := by
  have h1 : ∀ m : Fin 3, m + 2 + 1 = m := by decide
  have h2 : ∀ m : Fin 3, m + 2 + 2 = m + 1 := by decide
  exact Erdos634.RouteOne.openSegment_localAngle_pi T (m + 2) (by rw [h1, h2]; exact hW)

/-- a chain tile of the northwest line is not Tile 1. -/
theorem chain_ne_tile1 (D : Dissection N) (i₁ : Fin N) (f : Plane →ₗ[ℝ] ℝ) (c : ℝ) (hf : f ≠ 0)
    (hle1 : ∀ j, f ((D.tile i₁).pts j) ≤ c) {e : Fin N × Fin 3} (he : e ∈ D.lineChain (-f) (-c)) : e.1 ≠ i₁ := by
  intro h
  obtain ⟨-, -, hle⟩ := Dissection.mem_lineChain.mp he
  apply hf
  refine tri_not_on_line (D.tile i₁) f c (fun j => ?_)
  have h1 := hle1 j
  have h2 := hle j
  rw [h] at h2
  simp only [LinearMap.neg_apply] at h2
  linarith

theorem both_eq_of_conv {s t a b c : ℝ} (hs : 0 < s) (ht : 0 < t) (hst : s + t = 1) (ha : c ≤ a) (hb : c ≤ b)
    (h : s * a + t * b = c) : a = c ∧ b = c := by
  have hc : s * c + t * c = c := by rw [← add_mul, hst, one_mul]
  have e : s * (a - c) + t * (b - c) = 0 := by linarith
  have p0 := mul_nonneg hs.le (sub_nonneg.2 ha)
  have q0 := mul_nonneg ht.le (sub_nonneg.2 hb)
  have h1 : s * (a - c) = 0 := by linarith
  have h2 : t * (b - c) = 0 := by linarith
  refine ⟨?_, ?_⟩
  · have := (mul_eq_zero.mp h1).resolve_left hs.ne'; linarith
  · have := (mul_eq_zero.mp h2).resolve_left ht.ne'; linarith

section
variable (D : CongruentDissection N) (hγ : Real.pi / 2 < mA D 2) (i₁ : Fin N) (k₁ : Fin 3)
  (f : Plane →ₗ[ℝ] ℝ) (c : ℝ) (hf : f ≠ 0)

include hf in
/-- **No northwest chain edge has `P` in its interior** (`P` a boundary point). -/
theorem no_straddle_P (hle1 : ∀ j, f ((D.tile i₁).pts j) ≤ c)
    (hPfr : (D.tile i₁).pts k₁ ∈ frontier D.target.carrier) {e : Fin N × Fin 3} (he : e ∈ D.lineChain (-f) (-c)) :
    (D.tile i₁).pts k₁ ∉ openSegment ℝ ((D.tile e.1).pts e.2) ((D.tile e.1).pts (e.2 + 1)) := by
  intro hmem
  have hpi := localAngle_pi_of_open_edge (D.tile e.1) e.2 hmem
  have hne := chain_ne_tile1 D.toDissection i₁ f c hf hle1 he
  have hpair := pair_le_pi_frontier D.toDissection hPfr hne.symm
  have hpos : 0 < (D.tile i₁).localAngle ((D.tile i₁).pts k₁) := by
    rw [Tri.localAngle_vertex]; exact Erdos634.MarchFlank.cornerAngle_pos _ _
  linarith

include hf in
/-- **Printed (E), `R` on a side:** `R` a boundary point, `Tile 1` has its `gamma` at `R`: no northwest chain edge has `R` in its interior. -/
theorem no_straddle_R_side (hle1 : ∀ j, f ((D.tile i₁).pts j) ≤ c)
    (hRfr : (D.tile i₁).pts (k₁ + 1) ∈ frontier D.target.carrier)
    (hγR : (D.tile i₁).localAngle ((D.tile i₁).pts (k₁ + 1)) = mA D 2)
    {e : Fin N × Fin 3} (he : e ∈ D.lineChain (-f) (-c)) :
    (D.tile i₁).pts (k₁ + 1) ∉ openSegment ℝ ((D.tile e.1).pts e.2) ((D.tile e.1).pts (e.2 + 1)) := by
  intro hmem
  have hpi := localAngle_pi_of_open_edge (D.tile e.1) e.2 hmem
  have hne := chain_ne_tile1 D.toDissection i₁ f c hf hle1 he
  have hpair := pair_le_pi_frontier D.toDissection hRfr hne.symm
  have hpos : 0 < mA D 2 := Erdos634.MarchFlank.cornerAngle_pos D.model 2
  linarith

include hγ hf in
/-- **Printed (E), `R` strictly inside an edge of a tile not along `PR`:** `R` interior to the target, tile `k` has `R` in the open edge
`(pts m, pts (m+1))`, not lying on the line.  Then no northwest chain edge has `R` in its interior. -/
theorem no_straddle_R_int (hle1 : ∀ j, f ((D.tile i₁).pts j) ≤ c)
    (hR : f ((D.tile i₁).pts (k₁ + 1)) = c)
    (hRint : (D.tile i₁).pts (k₁ + 1) ∈ interior D.target.carrier)
    (hγR : (D.tile i₁).localAngle ((D.tile i₁).pts (k₁ + 1)) = mA D 2)
    (k : Fin N) (m : Fin 3)
    (hRk : (D.tile i₁).pts (k₁ + 1) ∈ openSegment ℝ ((D.tile k).pts m) ((D.tile k).pts (m + 1)))
    (hoff : ¬ (f ((D.tile k).pts m) = c ∧ f ((D.tile k).pts (m + 1)) = c))
    {e : Fin N × Fin 3} (he : e ∈ D.lineChain (-f) (-c)) :
    (D.tile i₁).pts (k₁ + 1) ∉ openSegment ℝ ((D.tile e.1).pts e.2) ((D.tile e.1).pts (e.2 + 1)) := by
  intro hmem
  have hpj := localAngle_pi_of_open_edge (D.tile e.1) e.2 hmem
  have hpk := localAngle_pi_of_open_edge (D.tile k) m hRk
  have hlt : mA D 2 < Real.pi := Erdos634.RouteOneVertexKill.cornerAngle_lt_pi D.model 2
  have hj1 : e.1 ≠ i₁ := chain_ne_tile1 D.toDissection i₁ f c hf hle1 he
  have hk1 : k ≠ i₁ := by
    intro h; rw [h, hγR] at hpk; linarith
  have hjk : e.1 ≠ k := by
    intro h
    rw [h] at hmem
    obtain ⟨-, -, hle⟩ := Dissection.mem_lineChain.mp he
    rw [h] at hle
    obtain ⟨s, t, hs, ht, hst, hst'⟩ := hmem
    have e1 : f (s • (D.tile k).pts e.2 + t • (D.tile k).pts (e.2 + 1)) = c := by rw [hst']; exact hR
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at e1
    -- edge `m` of the same tile through `R` has both endpoints in `f >= c` and `R` on the line: it lies on the line
    obtain ⟨s', t', hs', ht', hst2, hR2⟩ := hRk
    have e2 : f (s' • (D.tile k).pts m + t' • (D.tile k).pts (m + 1)) = c := by rw [hR2]; exact hR
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at e2
    have c1 := hle m
    have c2 := hle (m + 1)
    simp only [LinearMap.neg_apply] at c1 c2
    exact hoff (both_eq_of_conv hs' ht' hst2 (by linarith) (by linarith) e2)
  have h3 := Erdos634.BeesonMap33.three_le_total_interior D.toDissection hRint hj1 hjk hk1.symm
  have hpos := Real.pi_pos
  rw [hpj, hγR, hpk] at h3
  linarith

include hγ hf in
/-- **Closing step, `R` on a side (printed Case 1a and the `R`-on-a-side form of the hypothesis of (D)).**  `hPγ` is printed (B). -/
theorem lemma31_close_side (hle1 : ∀ j, f ((D.tile i₁).pts j) ≤ c)
    (hP : f ((D.tile i₁).pts k₁) = c) (hR : f ((D.tile i₁).pts (k₁ + 1)) = c)
    (hb : dist ((D.tile i₁).pts k₁) ((D.tile i₁).pts (k₁ + 1)) = dist (D.model.pts 0) (D.model.pts 2))
    (hint : openSegment ℝ ((D.tile i₁).pts k₁) ((D.tile i₁).pts (k₁ + 1)) ⊆ interior D.target.carrier)
    (hPfr : (D.tile i₁).pts k₁ ∈ frontier D.target.carrier)
    (hRfr : (D.tile i₁).pts (k₁ + 1) ∈ frontier D.target.carrier)
    (hγR : (D.tile i₁).localAngle ((D.tile i₁).pts (k₁ + 1)) = mA D 2)
    (hPγ : ∀ e ∈ D.lineChain (-f) (-c), (D.tile e.1).edge e.2 ⊆ segment ℝ ((D.tile i₁).pts k₁) ((D.tile i₁).pts (k₁ + 1)) →
      (D.tile e.1).localAngle ((D.tile i₁).pts k₁) ≠ mA D 2) : False := by
  refine lemma8_pigeonhole_PR D hγ i₁ k₁ f c hf hP hR hb hint
    (fun e he => ⟨no_straddle_P D i₁ k₁ f c hf hle1 hPfr he, no_straddle_R_side D i₁ k₁ f c hf hle1 hRfr hγR he⟩) hPγ ?_
  intro e he _ hang
  have hne := chain_ne_tile1 D.toDissection i₁ f c hf hle1 he
  have hpair := pair_le_pi_frontier D.toDissection hRfr hne
  rw [hang, hγR] at hpair
  have hpos := Real.pi_pos
  linarith

include hγ hf in
/-- **Closing step, `R` strictly inside an edge of a tile not along `PR` (printed Cases 1b, 1c first branch, 2, and "neither `P` nor `Q`
is a vertex").** -/
theorem lemma31_close_interior (hle1 : ∀ j, f ((D.tile i₁).pts j) ≤ c)
    (hP : f ((D.tile i₁).pts k₁) = c) (hR : f ((D.tile i₁).pts (k₁ + 1)) = c)
    (hb : dist ((D.tile i₁).pts k₁) ((D.tile i₁).pts (k₁ + 1)) = dist (D.model.pts 0) (D.model.pts 2))
    (hint : openSegment ℝ ((D.tile i₁).pts k₁) ((D.tile i₁).pts (k₁ + 1)) ⊆ interior D.target.carrier)
    (hPfr : (D.tile i₁).pts k₁ ∈ frontier D.target.carrier)
    (hRint : (D.tile i₁).pts (k₁ + 1) ∈ interior D.target.carrier)
    (hγR : (D.tile i₁).localAngle ((D.tile i₁).pts (k₁ + 1)) = mA D 2)
    (k : Fin N) (m : Fin 3)
    (hRk : (D.tile i₁).pts (k₁ + 1) ∈ openSegment ℝ ((D.tile k).pts m) ((D.tile k).pts (m + 1)))
    (hoff : ¬ (f ((D.tile k).pts m) = c ∧ f ((D.tile k).pts (m + 1)) = c))
    (hPγ : ∀ e ∈ D.lineChain (-f) (-c), (D.tile e.1).edge e.2 ⊆ segment ℝ ((D.tile i₁).pts k₁) ((D.tile i₁).pts (k₁ + 1)) →
      (D.tile e.1).localAngle ((D.tile i₁).pts k₁) ≠ mA D 2) : False := by
  have hlt : mA D 2 < Real.pi := Erdos634.RouteOneVertexKill.cornerAngle_lt_pi D.model 2
  refine lemma8_pigeonhole_PR D hγ i₁ k₁ f c hf hP hR hb hint
    (fun e he => ⟨no_straddle_P D i₁ k₁ f c hf hle1 hPfr he,
      no_straddle_R_int D hγ i₁ k₁ f c hf hle1 hR hRint hγR k m hRk hoff he⟩) hPγ ?_
  intro e he _ hang
  have hne := chain_ne_tile1 D.toDissection i₁ f c hf hle1 he
  have hpk := localAngle_pi_of_open_edge (D.tile k) m hRk
  have hk1 : k ≠ i₁ := by
    intro h; rw [h, hγR] at hpk; linarith
  have hek : e.1 ≠ k := by
    intro h; rw [h, hpk] at hang; linarith
  have h3 := Erdos634.BeesonMap33.three_le_total_interior D.toDissection hRint hne hek hk1.symm
  rw [hang, hγR, hpk] at h3
  have hpos := Real.pi_pos
  linarith

/-- **Printed step "its edge along `QR` extends past `R`":** if a tile `k` has an edge from `Q` to `W`, `W` on the ray from `Q` through `R`
and `|QW| > |QR|`, then `R` lies in the open edge. -/
theorem lemma31_R_in_edge {Q R W : Plane} (hQR : Q ≠ R) (hray : ∃ t : ℝ, 0 < t ∧ W - Q = t • (R - Q))
    (hlen : dist Q R < dist Q W) : R ∈ openSegment ℝ Q W := by
  obtain ⟨t, ht, hW⟩ := hray
  have hd : dist Q W = t * dist Q R := by
    rw [dist_comm Q W, dist_comm Q R, dist_eq_norm, dist_eq_norm, hW, norm_smul, Real.norm_of_nonneg ht.le]
  have hQRpos : 0 < dist Q R := dist_pos.mpr hQR
  have ht1 : 1 < t := by
    by_contra h
    push Not at h
    nlinarith
  refine ⟨1 - 1 / t, 1 / t, ?_, by positivity, by ring, ?_⟩
  · have : 1 / t < 1 := by rw [div_lt_one ht]; exact ht1
    linarith
  · have hW' : W = Q + t • (R - Q) := by rw [← hW]; abel
    have key : (1 / t) • (Q + t • (R - Q)) = (1 / t) • Q + (R - Q) := by
      rw [smul_add, smul_smul, one_div, inv_mul_cancel₀ ht.ne', one_smul]
    rw [hW', key]
    module

end

end Erdos634.BeesonFan6

#print axioms Erdos634.BeesonFan6.lemma31_close_side
#print axioms Erdos634.BeesonFan6.lemma31_close_interior
#print axioms Erdos634.BeesonFan6.lemma31_R_in_edge
