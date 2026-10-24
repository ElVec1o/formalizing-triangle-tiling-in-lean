-- Draft/LaczFormalDCG19Ear84.lean -- H2 (diagonal, part 1): `edge_interior_near` (every edge point of an injective SimpleLoop is a limit of interior edge points lying on no other edge) and
--   `overlap_aux`: an edge point z of Qa that is NOT on Qb and lies in closure{Wb = 1} (where Wa, Wb, WP satisfy WP = Wa + Wb off N0 ⊆ edgeQa ∪ edgeQb, WP ≤ 1) is impossible.
-- NOTE, UNAUDITED.  Credit: Laczkovich (DCG 19 (1998), Thm 4; DCG 48 (2012), Sect. 6), Beeson-Zhang.
import Erdos634.Draft.LaczFormalDCG19Ear83

open scoped Classical
open Erdos634.Geometry
open Erdos634.Draft.LaczFormal4
open Fin.NatCast
open Erdos634.Draft.LaczFormal.WN (windP edgeSetP)

namespace Erdos634.Draft.LaczFormal4E

theorem edge_interior_near {n : ℕ} [NeZero n] (Q : SimpleLoop n) (hinj : Function.Injective Q.v) (z : Plane) (hz : z ∈ edgeSetP Q.v)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ (i : Fin n) (X : Plane), X ∈ segment ℝ (Q.v i) (Q.v (i + 1)) ∧ X ≠ Q.v i ∧ X ≠ Q.v (i + 1) ∧ Q.v (i + 1) ≠ Q.v i ∧
      (∀ j, j ≠ i → X ∉ segment ℝ (Q.v j) (Q.v (j + 1))) ∧ dist X z < δ := by
  obtain ⟨i, hzi⟩ := Set.mem_iUnion.mp hz
  have hn := Q.three_le
  have hne : Q.v (i + 1) ≠ Q.v i := by
    intro h
    have := hinj h
    have h1 : (1 : Fin n) = 0 := by simpa using this
    have h2 := congrArg Fin.val h1
    rw [Fin.val_one' , Fin.val_zero] at h2
    rw [Nat.mod_eq_of_lt (by omega)] at h2; omega
  set p := Q.v i with hp
  set q := Q.v (i + 1) with hq
  set mid : Plane := (1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q with hmid
  have hmidseg : mid ∈ segment ℝ p q := ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
  obtain ⟨α, β, hα, hβ, hαβ, hzαβ⟩ := hzi
  -- X = (1-λ) z + λ mid with small λ
  set M : ℝ := dist mid z + 1 with hM
  set l : ℝ := min (1 / 2) (δ / (2 * M)) with hl
  have hlpos : 0 < l := lt_min (by norm_num) (by positivity)
  have hl1 : l ≤ 1 / 2 := min_le_left _ _
  have hl2 : l ≤ δ / (2 * M) := min_le_right _ _
  have hz' : z ∈ segment ℝ p q := ⟨α, β, hα, hβ, hαβ, hzαβ⟩
  set c2 : ℝ := (1 - l) * β + l / 2 with hc2
  have hc2pos : 0 < c2 := by rw [hc2]; nlinarith
  have hc2lt : c2 < 1 := by
    have : β ≤ 1 := by linarith
    rw [hc2]; nlinarith
  have hX : (1 - l) • z + l • mid = p + c2 • (q - p) := by
    rw [← hzαβ, hmid]
    have hα' : α = 1 - β := by linarith
    subst hα'
    ext j
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, hc2]
    ring
  refine ⟨i, (1 - l) • z + l • mid, ?_, ?_, ?_, hne, ?_, ?_⟩
  · exact (convex_segment p q) hz' hmidseg (by linarith) hlpos.le (by ring)
  · rw [hX]; intro h
    change p + c2 • (q - p) = p at h
    have : c2 • (q - p) = 0 := by
      have := congrArg (fun y => y - p) h; simpa using this
    rcases smul_eq_zero.mp this with h0 | h0
    · exact hc2pos.ne' h0
    · exact hne (sub_eq_zero.mp h0)
  · rw [hX]; intro h
    change p + c2 • (q - p) = q at h
    have : (1 - c2) • (p - q) = 0 := by
      have e : p + c2 • (q - p) - q = (1 - c2) • (p - q) := by module
      rw [← e, h, sub_self]
    rcases smul_eq_zero.mp this with h0 | h0
    · linarith
    · exact hne (sub_eq_zero.mp h0).symm
  · intro j hj hmem
    have hX' : (1 - l) • z + l • mid ∈ segment ℝ (Q.v i) (Q.v (i + 1)) :=
      (convex_segment p q) hz' hmidseg (by linarith) hlpos.le (by ring)
    have := simplePolyP_of_loop Q i j (Ne.symm hj) _ ⟨hX', hmem⟩
    rcases this.1 with h | h
    · have : (1 - l) • z + l • mid ≠ p := by
        rw [hX]; intro h'
        have h3 : c2 • (q - p) = 0 := by
          have := congrArg (fun y => y - p) h'; simpa using this
        rcases smul_eq_zero.mp h3 with h0 | h0
        · exact hc2pos.ne' h0
        · exact hne (sub_eq_zero.mp h0)
      exact this h
    · have : (1 - l) • z + l • mid ≠ q := by
        rw [hX]; intro h'
        have h3 : (1 - c2) • (p - q) = 0 := by
          have e : p + c2 • (q - p) - q = (1 - c2) • (p - q) := by module
          rw [← e, h', sub_self]
        rcases smul_eq_zero.mp h3 with h0 | h0
        · linarith
        · exact hne (sub_eq_zero.mp h0).symm
      exact this h
  · have e : (1 - l) • z + l • mid - z = l • (mid - z) := by module
    rw [dist_eq_norm, e, norm_smul, Real.norm_of_nonneg hlpos.le, ← dist_eq_norm]
    have : l * dist mid z ≤ l * M := by gcongr; rw [hM]; linarith
    have h5 : l * M ≤ δ / 2 := by
      calc l * M ≤ δ / (2 * M) * M := by gcongr
        _ = δ / 2 := by have : M ≠ 0 := by positivity
                        field_simp
    linarith

end Erdos634.Draft.LaczFormal4E
