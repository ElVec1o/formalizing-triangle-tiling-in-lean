import Erdos634.Draft.Wk51R

/-!
# Wk51S: the zig-zag is a simple polygonal path (DCG 19 Lemma 7, atom R5s, part 1)

NOTE / UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  Credit: M. Laczkovich, DCG 19 (1998) 411-425, Lemma 7.
By heights only (`hgt k = ((k + 1) / 2) h`, `h = l sin gamma > 0`), for the (infinite) zig-zag `zig 0, zig 1, ...` of the frame `(V, u, l, gamma)` with `cos gamma != 0`:
* `Zdisj`: edges `k` and `l` with `k + 2 <= l` are disjoint (the only coincidence of height ranges is `W_{j+1}` against `X_{j+1}`, which differ by `2 l cos gamma`);
* `Zadj`: consecutive edges meet exactly in the common vertex;
* `Z_miss_high`/`Z_last`: a point at height `m h` misses the edges `k` with `k + 3 <= 2m` and meets the edge `2m - 2` only in `zig (2m - 1) = W_m`;
* `Z_miss_low`/`Z_first`: a point at height `0` misses the edges `k >= 1` and meets the edge `0` only in `zig 0 = X_0`.
These are the statements that make the zig-zag of the reduction simple and show that the two tails (on the lines `Y = 0` and `Y = m h`) meet it only at its ends.
-/

namespace Erdos634.Draft.Wk51

open scoped Classical RealInnerProductSpace
open Erdos634.Geometry Erdos634.Draft.LaczFormal.Thm21 Erdos634.Draft.LaczFormal4 Erdos634.Draft.LaczFormal4E Erdos634.Draft.Wk48 Erdos634.Draft.Wk48B Erdos634.Draft.Wk49 Erdos634.Draft.Wk50

theorem hgt_le_iff {ℓ γ : ℝ} (hh : 0 < ℓ * Real.sin γ) {a b : ℕ} : hgt ℓ γ a ≤ hgt ℓ γ b ↔ (a + 1) / 2 ≤ (b + 1) / 2 := by
  unfold hgt
  rw [mul_le_mul_iff_of_pos_right hh]
  exact_mod_cast Iff.rfl

theorem hgt_lt_iff {ℓ γ : ℝ} (hh : 0 < ℓ * Real.sin γ) {a b : ℕ} : hgt ℓ γ a < hgt ℓ γ b ↔ (a + 1) / 2 < (b + 1) / 2 := by
  unfold hgt
  rw [mul_lt_mul_iff_of_pos_right hh]
  exact_mod_cast Iff.rfl

theorem zig_odd_ne_even {u : Plane} (hu : ‖u‖ = 1) (V : Plane) {ℓ γ : ℝ} (hℓ : 0 < ℓ) (hc : Real.cos γ ≠ 0) (j : ℕ) :
    zig V u ℓ γ (2 * j + 1) ≠ zig V u ℓ γ (2 * j + 2) := by
  intro h
  have h1 : zig V u ℓ γ (2 * j + 1) = zW V u ℓ γ (j + 1) := zig_odd V u ℓ γ j
  have h2 : zig V u ℓ γ (2 * j + 2) = zX V u ℓ γ (j + 1) := by
    have := zig_even V u ℓ γ (j + 1)
    rwa [show 2 * (j + 1) = 2 * j + 2 by ring] at this
  rw [h1, h2] at h
  have := congrArg (fx V u) h
  rw [fx_zW hu, fx_zX hu] at this
  have : 2 * ℓ * Real.cos γ = 0 := by push_cast at this; linarith
  rcases mul_eq_zero.mp this with h | h
  · have := mul_eq_zero.mp h
    rcases this with h | h <;> [norm_num at h; exact absurd h hℓ.ne']
  · exact hc h

theorem Zdisj {u : Plane} (hu : ‖u‖ = 1) (V : Plane) {ℓ γ : ℝ} (hℓ : 0 < ℓ) (hh : 0 < ℓ * Real.sin γ) (hc : Real.cos γ ≠ 0) {k l : ℕ}
    (hkl : k + 2 ≤ l) :
    Disjoint (segment ℝ (zig V u ℓ γ k) (zig V u ℓ γ (k + 1))) (segment ℝ (zig V u ℓ γ l) (zig V u ℓ γ (l + 1))) := by
  rw [Set.disjoint_left]
  intro z hz1 hz2
  obtain ⟨a1, a2⟩ := edge_height hu V ℓ γ hh k hz1
  obtain ⟨b1, b2⟩ := edge_height hu V ℓ γ hh l hz2
  have h1 : hgt ℓ γ l ≤ hgt ℓ γ (k + 1) := le_trans b1 a2
  rw [hgt_le_iff hh] at h1
  have hk : k % 2 = 0 := by omega
  have hl : l = k + 2 := by omega
  obtain ⟨j, rfl⟩ : ∃ j, k = 2 * j := ⟨k / 2, by omega⟩
  subst hl
  have e1 : fy V u z = hgt ℓ γ (2 * j + 1) := by
    apply le_antisymm a2
    have : hgt ℓ γ (2 * j + 1) = hgt ℓ γ (2 * j + 2) := by
      unfold hgt; congr 2; omega
    rw [this]; exact b1
  have z1 := L_high hu V ℓ γ hh j hz1 e1
  have e2 : fy V u z = hgt ℓ γ (2 * (j + 1)) := by
    apply le_antisymm
    · have : hgt ℓ γ (2 * j + 1) = hgt ℓ γ (2 * (j + 1)) := by
        unfold hgt; congr 2; omega
      rw [← this]; exact e1.le
    · rw [show 2 * (j + 1) = 2 * j + 2 by ring]; exact b1
  have z2 := L_low hu V ℓ γ hh (j + 1) (by rw [show 2 * (j + 1) + 1 = 2 * j + 2 + 1 by ring, show 2 * (j + 1) = 2 * j + 2 by ring]; exact hz2) e2
  rw [show 2 * (j + 1) = 2 * j + 2 by ring] at z2
  exact zig_odd_ne_even hu V hℓ hc j (z1.symm.trans z2)

theorem Zadj {u : Plane} (hu : ‖u‖ = 1) (V : Plane) {ℓ γ : ℝ} (hh : 0 < ℓ * Real.sin γ) (k : ℕ) :
    segment ℝ (zig V u ℓ γ k) (zig V u ℓ γ (k + 1)) ∩ segment ℝ (zig V u ℓ γ (k + 1)) (zig V u ℓ γ (k + 2)) = {zig V u ℓ γ (k + 1)} := by
  apply Set.Subset.antisymm
  · rintro z ⟨hz1, hz2⟩
    obtain ⟨a1, a2⟩ := edge_height hu V ℓ γ hh k hz1
    obtain ⟨b1, b2⟩ := edge_height hu V ℓ γ hh (k + 1) hz2
    have e : fy V u z = hgt ℓ γ (k + 1) := le_antisymm a2 b1
    rcases Nat.even_or_odd' k with ⟨j, hj | hj⟩
    · subst hj
      exact L_high hu V ℓ γ hh j hz1 (by rw [e])
    · subst hj
      have := L_low hu V ℓ γ hh (j + 1) (by
        rw [show 2 * (j + 1) + 1 = 2 * j + 1 + 2 by ring, show 2 * (j + 1) = 2 * j + 1 + 1 by ring]; exact hz2)
        (by rw [show 2 * (j + 1) = 2 * j + 1 + 1 by ring]; exact e)
      rw [show 2 * (j + 1) = 2 * j + 1 + 1 by ring] at this
      exact this
  · intro z hz
    rw [Set.mem_singleton_iff] at hz
    subst hz
    exact ⟨right_mem_segment ℝ _ _, left_mem_segment ℝ _ _⟩

theorem Z_miss_high {u : Plane} (hu : ‖u‖ = 1) (V : Plane) {ℓ γ : ℝ} (hh : 0 < ℓ * Real.sin γ) {k m : ℕ} (hm : 1 ≤ m) (hk : k + 3 ≤ 2 * m)
    {p : Plane} (hp : fy V u p = m * (ℓ * Real.sin γ)) : p ∉ segment ℝ (zig V u ℓ γ k) (zig V u ℓ γ (k + 1)) := by
  intro hmem
  obtain ⟨-, a2⟩ := edge_height hu V ℓ γ hh k hmem
  rw [hp] at a2
  have : hgt ℓ γ (2 * (m - 1) + 1) = m * (ℓ * Real.sin γ) := by
    rw [hgt_odd]; congr 1; rw [Nat.cast_sub hm]; push_cast; ring
  have h2 : hgt ℓ γ (k + 1) < hgt ℓ γ (2 * (m - 1) + 1) := by
    rw [hgt_lt_iff hh]; omega
  linarith

theorem Z_last {u : Plane} (hu : ‖u‖ = 1) (V : Plane) {ℓ γ : ℝ} (hh : 0 < ℓ * Real.sin γ) {m : ℕ} (hm : 1 ≤ m)
    {p : Plane} (hp : fy V u p = m * (ℓ * Real.sin γ)) (hmem : p ∈ segment ℝ (zig V u ℓ γ (2 * (m - 1))) (zig V u ℓ γ (2 * (m - 1) + 1))) :
    p = zig V u ℓ γ (2 * (m - 1) + 1) := by
  apply L_high hu V ℓ γ hh (m - 1) hmem
  rw [hgt_odd, hp]; congr 1; rw [Nat.cast_sub hm]; push_cast; ring

theorem Z_miss_low {u : Plane} (hu : ‖u‖ = 1) (V : Plane) {ℓ γ : ℝ} (hh : 0 < ℓ * Real.sin γ) {k : ℕ} (hk : 1 ≤ k)
    {p : Plane} (hp : fy V u p = 0) : p ∉ segment ℝ (zig V u ℓ γ k) (zig V u ℓ γ (k + 1)) := by
  intro hmem
  obtain ⟨a1, -⟩ := edge_height hu V ℓ γ hh k hmem
  rw [hp] at a1
  have h0 : hgt ℓ γ 0 = 0 := by unfold hgt; simp
  have h2 : hgt ℓ γ 0 < hgt ℓ γ k := by rw [hgt_lt_iff hh]; omega
  linarith

theorem Z_first {u : Plane} (hu : ‖u‖ = 1) (V : Plane) {ℓ γ : ℝ} (hh : 0 < ℓ * Real.sin γ)
    {p : Plane} (hp : fy V u p = 0) (hmem : p ∈ segment ℝ (zig V u ℓ γ 0) (zig V u ℓ γ 1)) : p = zig V u ℓ γ 0 := by
  have := L_low hu V ℓ γ hh 0 (by simpa using hmem) (by rw [hgt_even]; simp [hp])
  simpa using this

end Erdos634.Draft.Wk51
