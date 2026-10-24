import Erdos634.Draft.BeesonFan6SideA

/-!
# VertexFan 6, part 3: Beeson-Rosu Lemma 31, fact (B): the tile 0 cannot also lie along `PR` (repair of a printed gap)

NOTE, UNAUDITED.  Credit: Michael Beeson and Rosu (2607.23453 v2, Lemma 31, facts (B), (D)), Zhang, Laczkovich, Paliy.  Formalization debt,
not progress on the /goal outcomes.

Printed (B) says "no tile has its `gamma` angle at `P` except a tile with an edge on `AC`", and printed (D) then says that Tile 2 "does not
have its `gamma` angle at `P`, by (B)".  Printed (B) leaves open that Tile 2 (or any northwest tile with an edge on `PR`) is Tile 0 itself,
the tile on `AC` immediately west of `P`.  `tile0_not_on_PR` closes this: Tile 0 (with an edge `P'P` on `AC`, `P' P Q` in this order on `AC`,
and its `gamma` angle at `P`) has no edge along `PR`.  Proof: such an edge would be `PV` with `V` on `PR`, so the angle of Tile 0 at `P` is
`angle P' P V = pi - angle V P Q = pi - angle R P Q`, the supplement of Tile 1's angle at `P`; then the angles of Tile 1 sum to
`gamma + (pi - gamma) + angle at Q > pi`.
-/

open Erdos634.Geometry Erdos634.BeesonMap22a Erdos634.Geometry.Dissection Erdos634.BeesonFan3 Erdos634.BeesonFan5

namespace Erdos634.BeesonFan6

variable {N : ℕ}

theorem tile_angle_sum (T : Tri) (k : Fin 3) :
    T.localAngle (T.pts k) + T.localAngle (T.pts (k + 1)) + T.localAngle (T.pts (k + 2)) = Real.pi := by
  have := cornerAngle_sum T
  fin_cases k <;> simp only [Tri.localAngle_vertex] <;> simp <;> linarith

theorem supplement_tail {P P' Q R V : Plane} (hsb : Sbtw ℝ P' P Q) (hV : V ∈ segment ℝ P R) (hVP : V ≠ P) :
    EuclideanGeometry.angle V P P' + EuclideanGeometry.angle R P Q = Real.pi := by
  have h1 := EuclideanGeometry.angle_add_angle_eq_pi_of_angle_eq_pi V hsb.angle₁₂₃_eq_pi
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hV
  have hb0 : 0 < b := by
    rcases hb.eq_or_lt with h | h
    · exfalso; apply hVP
      have : a = 1 := by linarith
      rw [← h, this]; simp
    · exact h
  have hv : (a • P + b • R) -ᵥ P = b • (R -ᵥ P) := by
    simp only [vsub_eq_sub]
    have : a = 1 - b := by linarith
    rw [this]; module
  have : EuclideanGeometry.angle (a • P + b • R) P Q = EuclideanGeometry.angle R P Q := by
    unfold EuclideanGeometry.angle
    rw [hv, InnerProductGeometry.angle_smul_left_of_pos _ _ hb0]
  linarith

theorem tile0_not_on_PR (D : CongruentDissection N) (g : Plane →ᵃ[ℝ] ℝ) (f : Plane →ₗ[ℝ] ℝ) (c : ℝ) (hf : f ≠ 0)
    (i₁ : Fin N) (k₁ : Fin 3)
    (hP : f ((D.tile i₁).pts k₁) = c) (hR : f ((D.tile i₁).pts (k₁ + 1)) = c)
    (hgP : g ((D.tile i₁).pts k₁) = 0) (hgR : g ((D.tile i₁).pts (k₁ + 1)) < 0)
    (hγR : (D.tile i₁).localAngle ((D.tile i₁).pts (k₁ + 1)) = mA D 2)
    (i₀ : Fin N) (j : Fin 3) (hj0 : g ((D.tile i₀).pts j) = 0) (hj1 : g ((D.tile i₀).pts (j + 1)) = 0)
    (hPj : (D.tile i₁).pts k₁ = (D.tile i₀).pts j ∨ (D.tile i₁).pts k₁ = (D.tile i₀).pts (j + 1))
    (hsb : ∀ P', (P' = (D.tile i₀).pts j ∨ P' = (D.tile i₀).pts (j + 1)) → P' ≠ (D.tile i₁).pts k₁ →
      Sbtw ℝ P' ((D.tile i₁).pts k₁) ((D.tile i₁).pts (k₁ + 2)))
    (a : Fin 3) (ha0 : f ((D.tile i₀).pts a) = c) (ha1 : f ((D.tile i₀).pts (a + 1)) = c)
    (hein : (D.tile i₀).edge a ⊆ segment ℝ ((D.tile i₁).pts k₁) ((D.tile i₁).pts (k₁ + 1)))
    (hang : (D.tile i₀).localAngle ((D.tile i₁).pts k₁) = mA D 2) : False := by
  classical
  set P := (D.tile i₁).pts k₁ with hPdef
  set R := (D.tile i₁).pts (k₁ + 1) with hRdef
  set Q := (D.tile i₁).pts (k₁ + 2) with hQdef
  have hPR : P ≠ R := by
    intro h
    have h1 : k₁ = k₁ + 1 := (D.tile i₁).indep.injective h
    have h2 : ∀ m : Fin 3, m ≠ m + 1 := by decide
    exact h2 _ h1
  -- a point of both lines is `P`
  have hS1a : ∀ P', f P' = c → g P' = 0 → P' = P := by
    intro P' hf' hg'
    obtain ⟨t, ht⟩ := line_param f hf hPR (by rw [hR, hP]) (by rw [hf', hP])
    have hgl : g R = g P + g.linear (R - P) := by
      have := g.map_vadd P (R - P)
      simp only [vadd_eq_add] at this
      have e : R - P + P = R := by abel
      rw [e] at this
      linarith
    have hgP' : g P' = g P + t * g.linear (R - P) := by
      have := g.map_vadd P (t • (R - P))
      simp only [vadd_eq_add, map_smul, smul_eq_mul] at this
      rw [ht, add_comm P, this]; ring
    have hlin : g.linear (R - P) = g R := by rw [hgl, hgP]; ring
    rw [hgP', hgP, hlin] at hg'
    have ht0 : t = 0 := by
      have : t * g R = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h
      · exact h
      · exact absurd h hgR.ne
    rw [ht, ht0]; simp
  have hVmem : ∀ V, V ∈ (D.tile i₀).edge a → V ∈ segment ℝ P R := fun V hV => hein hV
  have hang1 := tile_angle_sum (D.tile i₁) k₁
  have hpos := Erdos634.MarchFlank.cornerAngle_pos (D.tile i₁) (k₁ + 2)
  have hθ : (D.tile i₁).localAngle P = EuclideanGeometry.angle R P Q := by
    rw [hPdef, Tri.localAngle_vertex]; rfl
  have hQang : (D.tile i₁).localAngle Q = Erdos634.Geometry.cornerAngle ((D.tile i₁).pts (k₁ + 2 + 1)) ((D.tile i₁).pts (k₁ + 2))
      ((D.tile i₁).pts (k₁ + 2 + 2)) := Tri.localAngle_vertex _ _
  have hQpos : 0 < (D.tile i₁).localAngle Q := by rw [hQang]; exact hpos
  -- final contradiction from `angle V P P' + angle R P Q = pi` with `angle V P P' = gamma`
  have fin : ∀ V P' : Plane, Sbtw ℝ P' P Q → V ∈ segment ℝ P R → V ≠ P →
      (EuclideanGeometry.angle V P P' = mA D 2 ∨ EuclideanGeometry.angle P' P V = mA D 2) → False := by
    intro V P' hsb' hV hVP hgam
    have hs := supplement_tail hsb' hV hVP
    have hg2 : EuclideanGeometry.angle V P P' = mA D 2 := by
      rcases hgam with h | h
      · exact h
      · rw [EuclideanGeometry.angle_comm]; exact h
    rw [hg2, ← hθ] at hs
    have := tile_angle_sum (D.tile i₁) k₁
    rw [← hPdef, ← hRdef, hγR] at this
    simp only [hQdef] at hQpos
    linarith
  have F1 : ∀ j : Fin 3, j ≠ j + 1 := by decide
  have F2 : ∀ j : Fin 3, j ≠ j + 2 := by decide
  have F3 : ∀ j : Fin 3, j + 1 ≠ j + 2 := by decide
  have F4 : ∀ a j : Fin 3, a ≠ j + 1 → a ≠ j → a = j + 2 := by decide
  have F5 : ∀ a j : Fin 3, a ≠ j → a ≠ j + 2 → a = j + 1 := by decide
  have F6 : ∀ j : Fin 3, j + 2 + 1 = j := by decide
  have F7 : ∀ j : Fin 3, j + 1 + 1 = j + 2 := by decide
  have F8 : ∀ j : Fin 3, j + 1 + 2 = j := by decide
  have hdist : ∀ x y : Fin 3, x ≠ y → (D.tile i₀).pts x ≠ (D.tile i₀).pts y :=
    fun x y h e => h ((D.tile i₀).indep.injective e)
  rcases hPj with hPj | hPj
  · -- `P = pts j`, `P' = pts (j+1)`, the edge along `PR` is `(pts (j+2), pts j)`, `V = pts (j+2)`
    have hP'ne : (D.tile i₀).pts (j + 1) ≠ P := by rw [hPj]; exact hdist _ _ (F1 j).symm
    have hfP' : f ((D.tile i₀).pts (j + 1)) ≠ c := fun h => hP'ne (hS1a _ h hj1)
    have hidx : a = j + 2 := by
      have h1 : a ≠ j + 1 := fun h => hfP' (by rw [← h]; exact ha0)
      have h2 : a ≠ j := fun h => hfP' (by
        have : a + 1 = j + 1 := by rw [h]
        rw [← this]; exact ha1)
      exact F4 a j h1 h2
    subst hidx
    have hV : (D.tile i₀).pts (j + 2) ∈ (D.tile i₀).edge (j + 2) := left_mem_segment _ _ _
    have hVP : (D.tile i₀).pts (j + 2) ≠ P := by rw [hPj]; exact hdist _ _ (F2 j).symm
    refine fin _ _ (hsb _ (Or.inr rfl) hP'ne) (hVmem _ hV) hVP ?_
    have hv : ∀ k : Fin 3, (D.tile i₀).localAngle ((D.tile i₀).pts k) =
        EuclideanGeometry.angle ((D.tile i₀).pts (k + 1)) ((D.tile i₀).pts k) ((D.tile i₀).pts (k + 2)) :=
      fun k => Tri.localAngle_vertex _ _
    rw [hPj, hv, ← hPj] at hang
    right; exact hang
  · -- `P = pts (j+1)`, `P' = pts j`, the edge along `PR` is `(pts (j+1), pts (j+2))`, `V = pts (j+2)`
    have hP'ne : (D.tile i₀).pts j ≠ P := by rw [hPj]; exact hdist _ _ (F1 j)
    have hfP' : f ((D.tile i₀).pts j) ≠ c := fun h => hP'ne (hS1a _ h hj0)
    have hidx : a = j + 1 := by
      have h1 : a ≠ j := fun h => hfP' (by rw [← h]; exact ha0)
      have h2 : a ≠ j + 2 := fun h => hfP' (by
        have : a + 1 = j := by rw [h]; exact F6 j
        rw [← this]; exact ha1)
      exact F5 a j h1 h2
    subst hidx
    have hV : (D.tile i₀).pts (j + 1 + 1) ∈ (D.tile i₀).edge (j + 1) := right_mem_segment _ _ _
    have hj2 : j + 1 + 1 = j + 2 := F7 j
    rw [hj2] at hV
    have hVP : (D.tile i₀).pts (j + 2) ≠ P := by rw [hPj]; exact hdist _ _ (F3 j).symm
    refine fin _ _ (hsb _ (Or.inl rfl) hP'ne) (hVmem _ hV) hVP ?_
    have hv : ∀ k : Fin 3, (D.tile i₀).localAngle ((D.tile i₀).pts k) =
        EuclideanGeometry.angle ((D.tile i₀).pts (k + 1)) ((D.tile i₀).pts k) ((D.tile i₀).pts (k + 2)) :=
      fun k => Tri.localAngle_vertex _ _
    rw [hPj, hv] at hang
    have h3 : j + 1 + 1 = j + 2 := hj2
    have h4 : j + 1 + 2 = j := F8 j
    rw [h3, h4, ← hPj] at hang
    left; exact hang

end Erdos634.BeesonFan6

#print axioms Erdos634.BeesonFan6.tile0_not_on_PR
