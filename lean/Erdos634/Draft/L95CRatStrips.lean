import Erdos634.Draft.L95CStrips
import Erdos634.Draft.LaczFormalL22Base
import Erdos634.DissectionMap

/-!
# L95C RatStrips: translation invariance of `RatSimDiss` and the strip induction for an arbitrary glue predicate (Lemma 2.2 bridge, 2026-10-26)

NOTE / UNAUDITED.  Credit: Laczkovich (Discrete Math. 140 (1995) 79-94, Lemma 2.2), Beeson, Beeson-Zhang, Zhang, Roșu, Paliy, Herdt, Mihaletzky.
`TilesTrap` forgets the scale of its tile copies, so the real-angle strips lemma cannot be read as `RatSimDiss`.  The cure used here: the same induction (`trap_split`, shift, union across a horizontal line)
for the predicate `RatSimDiss R.Δ`, whose closure under translation (`RatSimDiss.translate`) and under union across a line is proved here.
-/

namespace Erdos634.L95C.Strips

open Erdos634.Geometry Erdos634.LaczL22 Erdos634.CertCoord Erdos634.L95C.L22 Erdos634.L95C.Gen Erdos634.L95C

theorem RatSimDiss.translate {Δ : Tri} {S : Set Plane} (h : RatSimDiss Δ S) (v : Plane) :
    RatSimDiss Δ ((fun z => v + z) '' S) := by
  obtain ⟨ι, fι, t, hc, hd, hr⟩ := h
  let e : Plane ≃ᵃ[ℝ] Plane := AffineEquiv.constVAdd ℝ Plane v
  have he : ∀ z, e z = v + z := fun z => by simp [e, vadd_eq_add]
  refine ⟨ι, fι, fun i => Erdos634.DissectionMap.mapTri e (t i), ?_, ?_, ?_⟩
  · simp only [Erdos634.DissectionMap.mapTri_carrier]
    rw [← Set.image_iUnion, hc]
    ext z; simp [he]
  · intro i j hij
    exact Erdos634.DissectionMap.mapTri_interiors_disjoint e (hd i j hij)
  · intro i
    obtain ⟨hrat, ρ, hρ, f0, σ, hf⟩ := hr i
    refine ⟨?_, ρ, hρ, (IsometryEquiv.addLeft v).symm.trans f0, σ, fun k => ?_⟩
    · intro j k
      obtain ⟨q, hq⟩ := hrat j k
      refine ⟨q, ?_⟩
      show dist (e ((t i).pts j)) (e ((t i).pts k)) = q
      rw [he, he, dist_add_left]; exact hq
    · show f0 ((IsometryEquiv.addLeft v).symm (e ((t i).pts k))) = _
      have : (IsometryEquiv.addLeft v).symm (e ((t i).pts k)) = (t i).pts k := by
        rw [he]; simp
      rw [this]; exact hf k

/-- Glue two sets across a horizontal line. -/
theorem RatSimDiss.union_hsep {Δ : Tri} {K1 K2 : Set Plane} (h1 : RatSimDiss Δ K1) (h2 : RatSimDiss Δ K2) (c : ℝ)
    (hK1 : ∀ x ∈ K1, x 1 ≤ c) (hK2 : ∀ x ∈ K2, c ≤ x 1) : RatSimDiss Δ (K1 ∪ K2) :=
  RatSimDiss.union h1 h2 (horiz_sep_interior c hK1 hK2)

/-- The strip induction for an arbitrary glue predicate `G` (closed under translation and union across a horizontal line). -/
theorem strips_ind_gen (G : Set Plane → Prop)
    (hshift : ∀ v K, G K → G ((fun z => pt v + z) '' K))
    (hunion : ∀ K1 K2 c, G K1 → G K2 → (∀ x ∈ K1, x 1 ≤ c) → (∀ x ∈ K2, c ≤ x 1) → G (K1 ∪ K2))
    (c1 dx h : ℝ) (hh : 0 < h) (OK : ℝ → Prop) (hbase : ∀ m, OK m → G (T c1 dx h m 1)) :
    ∀ r : ℕ, 1 ≤ r → ∀ m : ℝ, HypA c1 dx OK r m → G (T c1 dx h m (r : ℝ)) := by
  intro r hr
  induction r, hr using Nat.le_induction with
  | base =>
    intro m ⟨hm, hj, hok⟩
    have := hok 0 (by omega)
    simp only [Nat.cast_zero, zero_mul, sub_zero, Nat.cast_one] at this ⊢
    exact hbase m this
  | succ r hr ih =>
    intro m ⟨hm, hj, hok⟩
    have h1 := hj 1 (le_refl 1) (by omega)
    simp only [Nat.cast_one, one_mul] at h1
    have hm' : 0 < m - c1 - dx := by linarith
    have hQ := hj (r + 1) (by omega) le_rfl
    have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
    have hwQ : 0 < m - ((r : ℝ) + 1) * (c1 + dx) := by
      push_cast at hQ; linarith
    have hsplit := trap_split c1 dx h m r hr0 hh hm hm' hwQ
    have hcast : ((r + 1 : ℕ) : ℝ) = (r : ℝ) + 1 := by push_cast; ring
    rw [hcast, hsplit]
    have hbase1 : G (T c1 dx h m 1) := by
      have := hok 0 (by omega)
      simp only [Nat.cast_zero, zero_mul, sub_zero] at this
      exact hbase m this
    have hhyp : HypA c1 dx OK r (m - c1 - dx) := by
      refine ⟨hm', fun j hj1 hjr => ?_, fun j hjr => ?_⟩
      · have := hj (j + 1) (by omega) (by omega)
        push_cast at this
        linarith
      · have := hok (j + 1) (by omega)
        push_cast at this
        have e : m - c1 - dx - (j : ℝ) * (c1 + dx) = m - ((j : ℝ) + 1) * (c1 + dx) := by ring
        rw [e]; exact this
    have hup := hshift (dx, h) _ (ih _ hhyp)
    refine hunion _ _ h hbase1 hup ?_ ?_
    · intro x hx
      rw [mem_T] at hx
      obtain ⟨-, -, h3, -⟩ := hx
      by_contra hc
      push Not at hc
      nlinarith [mul_pos hm' (sub_pos.mpr hc)]
    · rintro x ⟨z, hz, rfl⟩
      rw [mem_T] at hz
      obtain ⟨hz1, -, -, -⟩ := hz
      have hz1' : 0 ≤ z 1 := by
        by_contra hc; push Not at hc
        nlinarith [mul_pos hm' (neg_pos.mpr hc)]
      obtain ⟨-, e1⟩ := xy_shift (dx, h) z
      simp only at e1
      rw [e1]; linarith

end Erdos634.L95C.Strips
