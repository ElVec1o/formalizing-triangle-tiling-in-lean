import Erdos634.Draft.BeesonL86C

/-!
# Beeson 1206.1974 v7, Cor. 7.3 boundary analogue, BM-L75, STEP B4: `BoundaryAnalogue D (sideLen D 2)` from the hypotheses of the printed Lemma 7.5

NOTE, UNAUDITED.  Credit: Michael Beeson (1206.1974 v7, Lemma 7.2, Corollary 7.3, Lemma 7.5), Beeson-Rosu, Zhang, Laczkovich, Paliy.  Formalization debt, not progress on the /goal outcomes.

`boundary_analogue`: for a congruent dissection by a right tile (`kR`, `L71Hyp`, `alpha <> beta`, `c` the hypotenuse, `c = sideLen D 2`) with `NoRelation D`: if a side of the target carries a `c` edge then
every tile edge on that side is a `c` edge.
Proof: otherwise (`adjacent_diff`) two adjacent side edges at a vertex `V` in the open side have different type; the side fan at `V` (`extFan_side`, `hvs_side`) has them as its end spokes (`end_lengths`),
so `boundary_mismatch` yields consecutive tiles `y`, `z` with a `c`-length mismatch on their common ray; `link_of_mismatch_print_g` (with `boundary_hseg`, `leftMax_boundary`) produces a link `V -> R` of `LinkCPrint`
starting at a boundary point, contradicting `no_boundary_start`.
There is no separate `boundary_analogue_of_inputs`: the reduction from the hypotheses of `Lemma75iInputs'''` (`kR = 1`, `IrrPi (mA 2)`, `NoRelation` from `noRelation_of_inputs`) is inlined in `BeesonL86E.lemma75iInputs'''_proved`.
-/

open Erdos634.Geometry Erdos634.Draft.LaczFormal.Graph Erdos634.Draft.BeesonL71 Erdos634.Draft.BeesonL83 Erdos634.Draft.BeesonFan
  Erdos634.Draft.BeesonFan9 Erdos634.Draft.BeesonL73 Erdos634.Draft.BeesonL77 Erdos634.EdgeWordConversion Erdos634.BeesonMap22a
  Erdos634.Draft.BeesonL85 Erdos634.BeesonL71

namespace Erdos634.Draft.BeesonL86

variable {N : ℕ}

theorem end_pt {T : Tri} {e : Fin 3} {V : Plane} (g : Plane →ₗ[ℝ] ℝ) (cm : Plane → ℝ) (h0 : cm (T.pts e) = 0)
    (h1 : cm (T.pts (e + 1)) = 0)
    (hv : (T.pts e = V ∧ g (T.pts (e + 1)) < g V) ∨ (T.pts (e + 1) = V ∧ g (T.pts e) < g V)) :
    ∃ A j, T.pts j = V ∧ (A = T.pts (j + 1) ∨ A = T.pts (j + 2)) ∧ g A < g V ∧ cm A = 0 ∧
      dist (T.pts e) (T.pts (e + 1)) = dist A V := by
  rcases hv with ⟨a, b⟩ | ⟨a, b⟩
  · exact ⟨T.pts (e + 1), e, a, Or.inl rfl, b, h1, by rw [a, dist_comm]⟩
  · exact ⟨T.pts e, e + 1, a, Or.inr (by rw [fin3_q12]), b, h0, by rw [a]⟩

theorem end_pt' {T : Tri} {e : Fin 3} {V : Plane} (g : Plane →ₗ[ℝ] ℝ) (cm : Plane → ℝ) (h0 : cm (T.pts e) = 0)
    (h1 : cm (T.pts (e + 1)) = 0)
    (hv : (T.pts e = V ∧ g V < g (T.pts (e + 1))) ∨ (T.pts (e + 1) = V ∧ g V < g (T.pts e))) :
    ∃ A j, T.pts j = V ∧ (A = T.pts (j + 1) ∨ A = T.pts (j + 2)) ∧ g V < g A ∧ cm A = 0 ∧
      dist (T.pts e) (T.pts (e + 1)) = dist A V := by
  rcases hv with ⟨a, b⟩ | ⟨a, b⟩
  · exact ⟨T.pts (e + 1), e, a, Or.inl rfl, b, h1, by rw [a, dist_comm]⟩
  · exact ⟨T.pts e, e + 1, a, Or.inr (by rw [fin3_q12]), b, h0, by rw [a]⟩

theorem boundary_analogue (hN : 0 < N) (D : CongruentDissection N) (kR : Fin 3) (hR : mA D kR = Real.pi / 2)
    (hαβ : mA D (kR + 1) ≠ mA D (kR + 2)) (hH : L71Hyp (mA D (kR + 1)) (mA D (kR + 2))) {c : ℝ}
    (hc : c = dist (D.model.pts (kR + 1)) (D.model.pts (kR + 2))) (hcs : c = sideLen D 2) (hno : NoRelation D) :
    BoundaryAnalogue D (sideLen D 2) := by
  classical
  intro k hk e he
  by_contra hne
  have hc0 : 0 ≤ c := by rw [hc]; exact dist_nonneg
  obtain ⟨V, m, e1, e2, g, hfr, h0, hpos, c10, c11, c20, c21, hv1, hv2, hxor⟩ :=
    adjacent_diff hN D k (sideLen D 2) hk ⟨e, he, hne⟩
  rw [← hcs] at hxor
  obtain ⟨A, j1, hj1, hA, hgA, hAm, hdA⟩ := end_pt g _ c10 c11 hv1
  obtain ⟨B, j2, hj2, hB, hgB, hBm, hdB⟩ := end_pt' g _ c20 c21 hv2
  have hcarr : ∀ (i : Fin N) (k : Fin 3), (D.tile i).pts k ∈ D.target.carrier := by
    intro i k; rw [← D.covers]; exact Set.mem_iUnion.mpr ⟨i, pts_mem_carrier _ k⟩
  have hAc : A ∈ D.target.carrier := by
    rcases hA with rfl | rfl <;> exact hcarr _ _
  have hBc : B ∈ D.target.carrier := by
    rcases hB with rfl | rfl <;> exact hcarr _ _
  have hAV : A ≠ V := fun h => by rw [h] at hgA; exact lt_irrefl _ hgA
  have hBV : B ≠ V := fun h => by rw [h] at hgB; exact lt_irrefl _ hgB
  have hAB : toV2 (A - V) ≠ toV2 (B - V) := by
    intro h
    have := toV2_inj2 h
    have hAB' : A = B := by simpa using this
    rw [hAB'] at hgA
    linarith
  have hmem1 : V ∈ (D.tile e1.1).carrier := by rw [← hj1]; exact pts_mem_carrier _ j1
  have hmem2 : V ∈ (D.tile e2.1).carrier := by rw [← hj2]; exact pts_mem_carrier _ j2
  obtain ⟨F⟩ := extFan_side D.toDissection V m h0 hpos ⟨e1.1, j1, hj1⟩
  have hvs := hvs_side F m h0 hpos ⟨e1.1, j1, hj1⟩
  set x1 : AtV D.toDissection V := ⟨e1.1, hmem1⟩ with hx1
  set x2 : AtV D.toDissection V := ⟨e2.1, hmem2⟩ with hx2
  have hn : 0 < Fintype.card (AtV D.toDissection V) := Fintype.card_pos_iff.mpr ⟨x1⟩
  obtain ⟨s, t, hs, ht, hmis⟩ := boundary_mismatch D F m h0 hpos hn kR hR hαβ hH hc hvs
  have hlen := end_lengths F m h0 hpos s t hs ht hAc hBc hAm hBm hAV hBV hAB x1 x2 hj1 hj2 hA hB
  have hsqA : dist A V ^ 2 = c ^ 2 ↔ elen D e1 = c := by
    unfold elen; rw [hdA]; exact sq_eq_sq₀ dist_nonneg hc0
  have hsqB : dist B V ^ 2 = c ^ 2 ↔ elen D e2 = c := by
    unfold elen; rw [hdB]; exact sq_eq_sq₀ dist_nonneg hc0
  have hend : (nsq (F.p s) ≠ c ^ 2 ∧ nsq (F.q t) = c ^ 2) ∨ (nsq (F.p s) = c ^ 2 ∧ nsq (F.q t) ≠ c ^ 2) := by
    rcases hlen with ⟨l1, l2⟩ | ⟨l1, l2⟩
    · rw [l1, l2]
      rcases hxor with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inr ⟨hsqA.mpr h1, fun h => h2 (hsqB.mp h)⟩
      · exact Or.inl ⟨fun h => h1 (hsqA.mp h), hsqB.mpr h2⟩
    · rw [l1, l2]
      rcases hxor with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨fun h => h2 (hsqB.mp h), hsqA.mpr h1⟩
      · exact Or.inr ⟨hsqB.mpr h2, fun h => h1 (hsqA.mp h)⟩
  obtain ⟨a, r, j, hj, y, z, hy, hz, hmm⟩ := hmis hend
  have hpar : Par (F.p z) (F.q y) := by
    have := F.hP (a + j)
    rw [hz, hy] at this
    simpa using this
  subst hcs
  obtain ⟨R, hR'⟩ := link_of_mismatch_print_g D hno F y z (hvs y) (hvs z) hpar hmm
    (fun d hd hdq t ht hW => boundary_hseg F m h0 hpos y z hpar (hvs y) d hd hdq t ht hW)
    (fun d _ x _ => leftMax_boundary D.toDissection m h0 _)
  refine no_boundary_start D kR hR hH hc rfl hno (q := V) ?_ ⟨R, hR'⟩
  intro hint
  have := (D.target.mem_interior_iff_coord_pos V).mp hint m
  rw [h0] at this
  exact lt_irrefl _ this

end Erdos634.Draft.BeesonL86

#print axioms Erdos634.Draft.BeesonL86.boundary_analogue
