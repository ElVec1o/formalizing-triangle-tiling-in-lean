import Mathlib
import Erdos634.Draft.Wk22PhiPar
import Erdos634.Draft.Wk22Z41Tiles
import Erdos634.Draft.LaczFormalGraphTypes
import Erdos634.Draft.LaczFormal9v

/-!
# Wk22Z51Real: Beeson-Zhang Lemma 5.1 (kites and parallelograms contribute 0 to `Phi`) for the PAIRED TILES of a real dissection (2026-11-22)

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.
Credit: Beeson-Zhang (arXiv 2604.01314v1, Lemma 4.1, Lemma 5.1 and its Remark), Zhang, Laczkovich (the invariant `Phi`, DCG 48 (2012) pp. 351, 365).
Row: Z-L5.1 (map v46: PARTIAL "gluing step done"; blocker "ccw edge directions of tiles of a tiling").

Setting: `D` a `CongruentDissection`, the model with angles `(beta, 2pi/3, alpha)` at its vertices `(0, 1, 2)` (so `c = sideLen D 2` is opposite the angle `2 pi/3`, `a = sideLen D 0` opposite `alpha`,
`b = sideLen D 1` opposite `beta = pi/3 - alpha`), `alpha` not a rational multiple of `pi`.  `phi e = +-1` is the sign (`(-1)^j`, `Phi` of the print) of the unit left-hand direction `D.eDir e` of the tile edge
`e` relative to a reference vector `u0` (`HasPar`, `Wk22PhiPar`).  The tile's `Phi` is `sum_k eLen (i,k) * phi (i,k)`, i.e. the sum over the counterclockwise directed sides, as printed.
* `step_tile`: round a tile the sign changes by `eps` of the model vertex (`pi - alpha`, `pi/3` odd turns, `pi - beta` even turn), for both orientations of the tile at once (`Wk22Turn.turn_leftDir`).
* `tile_phi`: for a tile `i` with `idx i (e+2) = 1` (the vertex opposite edge `e` has the angle `2 pi/3`, i.e. `e` is the c-edge): `Phi(tile i) = phi (i,e) * (a - b + c)`.
  This is the printed computation `Phi(PQRS) = Phi(theta)(b - a ... )` for both orientations of the tile at once.
* `z51_pair`: for the pairing `tau` of `Wk22Z41Tiles.lemma41_tiles` (c-internal tiles, c-edges on one line with opposite directions): `Phi(tile i) + Phi(tile (tau i)) = 0`: kites and parallelograms contribute 0.
* `phi_exists`: a sign function `phi` as in the hypothesis exists for every triangle target (Lemma 4.2 real form, `Wk22Z42Real`).
Non-vacuity (all hypotheses of `z51_pair` at once): `Wk22Z51Wit`.
NOT done (named): the summation `Phi(T) = sum over tiles = boundary` and Theorems 5.2, 5.3 (sawtooth tiles, boundary computation); the non-triangle polygon targets.
-/

open scoped Classical
open Erdos634.Geometry Erdos634.EdgeWordConversion Erdos634.Draft.BeesonRF23 Erdos634.Laczkovich.L1990G
  Erdos634.Draft.Wk22Z42Real Erdos634.Draft.Wk22Turn Erdos634.Draft.Wk22PhiPar Erdos634.Draft.Wk22Z41Real Erdos634.Draft.Wk22Z41Tiles

namespace Erdos634.Draft.Wk22Z51Real

variable {N : ℕ}

/-- the data: the model angles `(beta, 2pi/3, alpha)` at `(0,1,2)`, `alpha` irrational. -/
structure ZData (D : CongruentDissection N) (α : ℝ) : Prop where
  irr : ¬ ∃ q : ℚ, α = (q : ℝ) * Real.pi
  g : D.model.angleAt 1 = 2 * Real.pi / 3
  a : D.model.angleAt 2 = α

theorem ZData.b {D : CongruentDissection N} {α : ℝ} (h : ZData D α) : D.model.angleAt 0 = Real.pi / 3 - α := by
  have hs := Erdos634.Draft.LaczFormal.angleAt_sum D.model
  rw [h.g, h.a] at hs
  linarith

/-- the unit left-hand direction vector of a tile edge. -/
noncomputable def E (D : CongruentDissection N) (e : Fin N × Fin 3) : Plane := (D.toDissection.eDir e).1

theorem E_ne (D : CongruentDissection N) (e : Fin N × Fin 3) : E D e ≠ 0 := by
  intro h
  have := (D.toDissection.eDir e).2
  unfold E at h
  rw [h, norm_zero] at this
  norm_num at this

theorem E_eq (D : CongruentDissection N) (i : Fin N) (k : Fin 3) :
    E D (i, k) = ‖(D.tile i).leftDir k‖⁻¹ • (D.tile i).leftDir k := rfl

/-- positive scaling does not change the sign. -/
theorem hasPar_smul {α : ℝ} {u₀ v : Plane} {s : ℝ} (t : ℝ) (ht : 0 < t) (h : HasPar α u₀ v s) : HasPar α u₀ (t • v) s := by
  obtain ⟨r, k, hd, hs⟩ := h
  refine ⟨r, k, ?_, hs⟩
  have h1 := dirRot_smul 1 t one_pos ht hd
  simpa using h1

/-- one step round the tile: the sign of the next left-hand direction. -/
theorem step_unit (D : CongruentDissection N) {α : ℝ} {u₀ : Plane} {s : ℝ} (i : Fin N) (k : Fin 3) (r kk : ℤ)
    (hθ : Real.pi - (D.tile i).angleAt (k + 1) = (r : ℝ) * (Real.pi / 3) + (kk : ℝ) * α)
    (h : HasPar α u₀ (E D (i, k)) s) : HasPar α u₀ (E D (i, k + 1)) (par r * s) := by
  refine hasPar_step (E_ne D (i, k)) r kk ?_ h
  rw [← hθ]
  have hp : ∀ j : Fin 3, 0 < ‖(D.tile i).leftDir j‖⁻¹ := fun j =>
    inv_pos.mpr (norm_pos_iff.mpr ((D.tile i).leftDir_ne_zero j))
  rcases turn_leftDir (D.tile i) k with h1 | h2
  · left
    rw [E_eq, E_eq]
    exact dirRot_smul _ _ (hp k) (hp (k + 1)) h1
  · right
    rw [E_eq, E_eq]
    exact dirRot_smul _ _ (hp (k + 1)) (hp k) h2

/-- the sign multiplier of the exterior turn at a vertex with model index `m`. -/
def eps (m : Fin 3) : ℝ := if m = 0 then 1 else -1

theorem par_one : par 1 = -1 := by unfold par; rw [if_neg]; decide
theorem par_two : par 2 = 1 := by unfold par; rw [if_pos]; decide

theorem step_tile (D : CongruentDissection N) {α : ℝ} (hz : ZData D α) (idx : Fin N → Equiv.Perm (Fin 3))
    (hidxA : ∀ i v, D.model.angleAt (idx i v) = (D.tile i).angleAt v) {u₀ : Plane} {s : ℝ}
    (i : Fin N) (k : Fin 3) (h : HasPar α u₀ (E D (i, k)) s) :
    HasPar α u₀ (E D (i, k + 1)) (eps (idx i (k + 1)) * s) := by
  have hA : (D.tile i).angleAt (k + 1) = D.model.angleAt (idx i (k + 1)) := (hidxA i (k + 1)).symm
  have hm : idx i (k + 1) = 0 ∨ idx i (k + 1) = 1 ∨ idx i (k + 1) = 2 := by
    generalize idx i (k + 1) = m; revert m; decide
  rcases hm with hm | hm | hm
  · have hθ : Real.pi - (D.tile i).angleAt (k + 1) = ((2 : ℤ) : ℝ) * (Real.pi / 3) + ((1 : ℤ) : ℝ) * α := by
      rw [hA, hm, hz.b]; push_cast; ring
    have := step_unit D i k 2 1 hθ h
    rw [par_two] at this
    simpa [eps, hm] using this
  · have hθ : Real.pi - (D.tile i).angleAt (k + 1) = ((1 : ℤ) : ℝ) * (Real.pi / 3) + ((0 : ℤ) : ℝ) * α := by
      rw [hA, hm, hz.g]; push_cast; ring
    have := step_unit D i k 1 0 hθ h
    rw [par_one] at this
    simpa [eps, hm] using this
  · have hθ : Real.pi - (D.tile i).angleAt (k + 1) = ((3 : ℤ) : ℝ) * (Real.pi / 3) + ((-1 : ℤ) : ℝ) * α := by
      rw [hA, hm, hz.a]; push_cast; ring
    have := step_unit D i k 3 (-1) hθ h
    rw [par_three] at this
    simpa [eps, hm] using this

/-- the model side opposite the vertex `m`. -/
noncomputable def ell (D : CongruentDissection N) (m : Fin 3) : ℝ := D.model.oppLen m

theorem perm_cyc (g : Equiv.Perm (Fin 3)) (j : Fin 3) :
    (g (j + 1) = g j + 1 ∧ g (j + 2) = g j + 2) ∨ (g (j + 1) = g j + 2 ∧ g (j + 2) = g j + 1) := by
  revert g j; decide

theorem eLen_opp (D : CongruentDissection N) (idx : Fin N → Equiv.Perm (Fin 3))
    (hidx : ∀ i k k', dist ((D.tile i).pts k) ((D.tile i).pts k') = dist (D.model.pts (idx i k)) (D.model.pts (idx i k')))
    (i : Fin N) (k : Fin 3) : D.toDissection.eLen (i, k) = ell D (idx i (k + 2)) := by
  have e1 : (k + 2) + 1 = k := by revert k; decide
  have e2 : (k + 2) + 2 = k + 1 := by revert k; decide
  show dist ((D.tile i).pts k) ((D.tile i).pts (k + 1)) = _
  rw [hidx i k (k + 1)]
  rcases perm_cyc (idx i) (k + 2) with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [e1] at h1
    rw [e2] at h2
    rw [h1, h2]
    rfl
  · rw [e1] at h1
    rw [e2] at h2
    rw [h1, h2, dist_comm]
    rfl

/-- **The `Phi` of a tile**: with `idx i (e+2) = 1` (the edge `e` is opposite the `2 pi/3` vertex), `sum_k eLen (i,k) phi (i,k) = phi (i,e) (a - b + c)`. -/
theorem tile_phi (D : CongruentDissection N) {α : ℝ} (hz : ZData D α) (idx : Fin N → Equiv.Perm (Fin 3))
    (hidx : ∀ i k k', dist ((D.tile i).pts k) ((D.tile i).pts k') = dist (D.model.pts (idx i k)) (D.model.pts (idx i k')))
    (hidxA : ∀ i v, D.model.angleAt (idx i v) = (D.tile i).angleAt v) {u₀ : Plane}
    (φ : Fin N × Fin 3 → ℝ) (hφ : ∀ e, HasPar α u₀ (E D e) (φ e)) (i : Fin N) (e : Fin 3) (he : idx i (e + 2) = 1) :
    (∑ k : Fin 3, D.toDissection.eLen (i, k) * φ (i, k)) = φ (i, e) * (ell D 2 - ell D 0 + ell D 1) := by
  have R : ∀ k : Fin 3, φ (i, k + 1) = eps (idx i (k + 1)) * φ (i, k) := fun k =>
    hasPar_unique hz.irr (hφ (i, k + 1)) (step_tile D hz idx hidxA i k (hφ (i, k)))
  have R0 : φ (i, 1) = eps (idx i 1) * φ (i, 0) := R 0
  have R1 : φ (i, 2) = eps (idx i 2) * φ (i, 1) := R 1
  have L0 : D.toDissection.eLen (i, 0) = ell D (idx i 2) := eLen_opp D idx hidx i 0
  have L1 : D.toDissection.eLen (i, 1) = ell D (idx i 0) := eLen_opp D idx hidx i 1
  have L2 : D.toDissection.eLen (i, 2) = ell D (idx i 1) := eLen_opp D idx hidx i 2
  rw [Fin.sum_univ_three, L0, L1, L2]
  have p6 := Erdos634.Laczkovich9v.perm6 (idx i)
  have he3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
  rcases he3 e with rfl | rfl | rfl <;>
  · generalize φ (i, 0) = p0 at R0 R1 ⊢
    generalize φ (i, 1) = p1 at R0 R1 ⊢
    generalize φ (i, 2) = p2 at R0 R1 ⊢
    rcases p6 with ⟨s0, s1, s2⟩ | ⟨s0, s1, s2⟩ | ⟨s0, s1, s2⟩ | ⟨s0, s1, s2⟩ | ⟨s0, s1, s2⟩ | ⟨s0, s1, s2⟩ <;>
      simp [s0, s1, s2] at he <;>
      simp [s0, s1, s2, eps] at R0 R1 ⊢ <;>
      subst R1 <;> subst R0 <;> ring

/-- the unit direction of a reversed edge. -/
theorem E_neg (D : CongruentDissection N) (e e' : Fin N × Fin 3) (h : D.toDissection.eDir e' = Dir.neg (D.toDissection.eDir e)) :
    E D e' = (-1 : ℝ) • E D e := by
  unfold E
  rw [h]
  simp [Dir.neg]

/-- **Beeson-Zhang Lemma 5.1 for paired tiles: kites and parallelograms contribute 0 to `Phi`.** -/
theorem z51_pair (D : CongruentDissection N) {α : ℝ} (hz : ZData D α)
    (hab : ∃ q : ℚ, sideLen D 0 / sideLen D 1 = q) (hc : ¬ ∃ q : ℚ, sideLen D 2 / sideLen D 0 = q)
    {u₀ : Plane} (φ : Fin N × Fin 3 → ℝ) (hφ : ∀ e, HasPar α u₀ (E D e) (φ e)) :
    ∃ τ : Fin N → Fin N, ∀ i k, (i, k) ∈ D.toDissection.intEdges → D.toDissection.eLen (i, k) = sideLen D 2 →
      τ i ≠ i ∧ τ (τ i) = i ∧
      (∑ x : Fin 3, D.toDissection.eLen (i, x) * φ (i, x)) + (∑ x : Fin 3, D.toDissection.eLen (τ i, x) * φ (τ i, x)) = 0 := by
  obtain ⟨hca, hcb⟩ := c_ne D hab hc
  obtain ⟨τ, hτ⟩ := lemma41_tiles D hab hc
  obtain ⟨idx, hidx, hidxA⟩ := Erdos634.Draft.LaczFormal.Graph.exists_idx_both D
  refine ⟨τ, fun i k hint hl => ?_⟩
  obtain ⟨⟨k', hint', hl', -, hdir⟩, hinv, hne⟩ := hτ i k hint hl
  refine ⟨hne, hinv, ?_⟩
  have hell : ell D 1 = sideLen D 2 := rfl
  have hell0 : ell D 0 = sideLen D 1 := rfl
  have hell2 : ell D 2 = sideLen D 0 := rfl
  have key : ∀ (j : Fin N) (x : Fin 3), D.toDissection.eLen (j, x) = sideLen D 2 → idx j (x + 2) = 1 := by
    intro j x hx
    rw [eLen_opp D idx hidx j x] at hx
    have hm : idx j (x + 2) = 0 ∨ idx j (x + 2) = 1 ∨ idx j (x + 2) = 2 := by
      generalize idx j (x + 2) = m; revert m; decide
    rcases hm with hm | hm | hm
    · rw [hm, hell0] at hx; exact absurd hx.symm hcb
    · exact hm
    · rw [hm, hell2] at hx; exact absurd hx.symm hca
  have t1 := tile_phi D hz idx hidx hidxA φ hφ i k (key i k hl)
  have t2 := tile_phi D hz idx hidx hidxA φ hφ (τ i) k' (key (τ i) k' hl')
  have hneg : φ (τ i, k') = - φ (i, k) := by
    have hv : HasPar α u₀ (E D (τ i, k')) (-φ (i, k)) := by
      have := hasPar_neg (α := α) (u₀ := u₀) (u := E D (i, k)) (s := φ (i, k)) (E_ne D (i, k)) 1 one_pos (hφ (i, k))
      have e : E D (τ i, k') = (-(1 : ℝ)) • E D (i, k) := E_neg D (i, k) (τ i, k') hdir
      rw [e]
      exact this
    exact hasPar_unique hz.irr (hφ (τ i, k')) hv
  rw [t1, t2, hneg]
  ring

/-- a sign function exists for every triangle target (Lemma 4.2 real form): all tile edge directions have a representation relative to a reference tile side. -/
theorem phi_exists (D : CongruentDissection N) {α : ℝ} (hz : ZData D α) (i₀ : Fin N) (k₀ : Fin 3) :
    ∃ φ : Fin N × Fin 3 → ℝ, ∀ e, HasPar α (Erdos634.Laczkovich.L1990H.side (D.tile i₀) k₀) (E D e) (φ e) := by
  have hM : ∀ a ∈ Erdos634.Laczkovich.L1990H.modelAngles D.model, a = α ∨ a = Real.pi / 3 - α ∨ a = 2 * Real.pi / 3 := by
    rintro a ⟨j, hj⟩
    have hj' : a = D.model.angleAt j := hj
    have hjj3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
    rcases hjj3 j with rfl | rfl | rfl
    · right; left; rw [hj', hz.b]
    · right; right; rw [hj', hz.g]
    · left; rw [hj', hz.a]
  have rep : ∀ e : Fin N × Fin 3, ∃ s : ℝ,
      HasPar α (Erdos634.Laczkovich.L1990H.side (D.tile i₀) k₀) (E D e) s := by
    rintro ⟨j, l⟩
    obtain ⟨⟨r, k⟩, hr, -⟩ := lemma42_triangle D hz.irr hM i₀ j k₀ l
    have hsd : HasPar α (Erdos634.Laczkovich.L1990H.side (D.tile i₀) k₀)
        (Erdos634.Laczkovich.L1990H.side (D.tile j) l) (par ((r : ℕ) : ℤ)) :=
      ⟨((r : ℕ) : ℤ), k, by simpa using hr, rfl⟩
    have hL : (D.tile j).leftDir l = Erdos634.Laczkovich.L1990H.side (D.tile j) l ∨
        (D.tile j).leftDir l = (-1 : ℝ) • Erdos634.Laczkovich.L1990H.side (D.tile j) l := by
      unfold Tri.leftDir Erdos634.Laczkovich.L1990H.side
      split_ifs
      · left; rfl
      · right; simp
    obtain ⟨t, ht⟩ : ∃ t : ℝ, t = ‖(D.tile j).leftDir l‖⁻¹ := ⟨_, rfl⟩
    have hpos : 0 < t := by
      rw [ht]; exact inv_pos.mpr (norm_pos_iff.mpr ((D.tile j).leftDir_ne_zero l))
    have hE : E D (j, l) = t • (D.tile j).leftDir l := by rw [ht]; rfl
    rcases hL with h | h
    · refine ⟨par ((r : ℕ) : ℤ), ?_⟩
      rw [hE, h]
      exact hasPar_smul t hpos hsd
    · have hneg := hasPar_neg (α := α) (u₀ := Erdos634.Laczkovich.L1990H.side (D.tile i₀) k₀)
        (u := Erdos634.Laczkovich.L1990H.side (D.tile j) l) (s := par ((r : ℕ) : ℤ))
        (Erdos634.Laczkovich.L1990H.side_ne_zero _ _) 1 one_pos hsd
      refine ⟨-(par ((r : ℕ) : ℤ)), ?_⟩
      rw [hE, h]
      exact hasPar_smul t hpos hneg
  choose φ hφ using rep
  exact ⟨φ, hφ⟩

end Erdos634.Draft.Wk22Z51Real

#print axioms Erdos634.Draft.Wk22Z51Real.step_tile
#print axioms Erdos634.Draft.Wk22Z51Real.eLen_opp
#print axioms Erdos634.Draft.Wk22Z51Real.tile_phi
#print axioms Erdos634.Draft.Wk22Z51Real.z51_pair
#print axioms Erdos634.Draft.Wk22Z51Real.phi_exists
