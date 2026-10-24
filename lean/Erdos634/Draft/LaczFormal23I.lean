import Mathlib
import Erdos634.Draft.LaczFormal23H
import Erdos634.Draft.H1hCT
import Erdos634.MarchFlank

/-!
# Laczkovich, Combinatorica 10 (1990), Theorem 23 (B5), part I: the angles of a conjugate tile (Lemma 6, applied)

NOTE, UNAUDITED.  Credit: Miklos Laczkovich (Combinatorica 10 (1990), Lemma 6, p.287, and (20) p.297), Beeson-Zhang.

Setting: a field `F` with two real embeddings `iota` (the dissection) and `psi` (the conjugate); a tile `T` with corners `iota(c)`, the
conjugate tile `T'` with corners `psi(c)`; `detc c = +-p` with `iota p > 0`.  If `e` in `F` is the cotangent (in `F`) of the angle of `T`
at corner `k` (`iota e = cot`), then the angle of `T'` at corner `k` has cotangent `eps * psi e` with `eps = psi p/|psi p| = +-1`
(`lcot_conj`), where `eps` does not depend on the corner or the tile.  `angle_eq_of_lcot_eq`: an angle in `(0,pi)` is determined by its
cotangent; `angleAt_mem`: corner angles lie in `(0, pi)`.
-/

open Erdos634.Geometry Erdos634.TilePlacement Erdos634.KMoment
open Erdos634.Laczkovich.L1990A (lcot)

namespace Erdos634.Laczkovich.L23I

open Erdos634.Laczkovich.L23H

section Coords

variable {R : Type*} [CommRing R]

/-- `dot` of the two edge vectors at corner `k`, over any commutative ring. -/
def dotc (c : Fin 3 → Fin 2 → R) (k : Fin 3) : R :=
  (c (k + 1) 0 - c k 0) * (c (k + 2) 0 - c k 0) + (c (k + 1) 1 - c k 1) * (c (k + 2) 1 - c k 1)

theorem map_dotc {S : Type*} [CommRing S] (φ : R →+* S) (c : Fin 3 → Fin 2 → R) (k : Fin 3) :
    φ (dotc c k) = dotc (fun k v => φ (c k v)) k := by
  simp [dotc, map_sub, map_mul, map_add]

end Coords

theorem lcot_angleAt_coords {F : Type*} [Field F] [CharZero F] (φ : F →+* ℝ) (T : Tri) (c : Fin 3 → Fin 2 → F)
    (h : ∀ k v, T.pts k v = φ (c k v)) (k : Fin 3) :
    lcot (angleAt T k) = φ (dotc c k) / |φ (detc c)| := by
  rw [lcot_angleAt, cross_eq_det, Erdos634.H1hCT.det_of_coords φ T c h, map_dotc]
  congr 1
  simp [dotc, h]

/-- **Lemma 6, applied.** -/
theorem lcot_conj {F : Type*} [Field F] [CharZero F] (ι ψ : F →+* ℝ) (T T' : Tri) (c : Fin 3 → Fin 2 → F)
    (hT : ∀ k v, T.pts k v = ι (c k v)) (hT' : ∀ k v, T'.pts k v = ψ (c k v))
    (p : F) (hp : 0 < ι p) (hdet : detc c = p ∨ detc c = -p)
    (k : Fin 3) (e : F) (he : ι e = lcot (angleAt T k)) :
    lcot (angleAt T' k) = ψ e * (ψ p / |ψ p|) := by
  have h1 := lcot_angleAt_coords ι T c hT k
  have h2 := lcot_angleAt_coords ψ T' c hT' k
  have habs : ∀ φ : F →+* ℝ, |φ (detc c)| = |φ p| := by
    intro φ
    rcases hdet with h | h <;> simp [h]
  rw [habs] at h1 h2
  rw [abs_of_pos hp] at h1
  have hd : ι (dotc c k) = ι e * ι p := by
    rw [he, h1]; field_simp
  have hd' : dotc c k = e * p := ι.injective (by rw [hd, map_mul])
  rw [h2, hd', map_mul]
  have hp0 : ψ p ≠ 0 := by
    intro h0
    have : p = 0 := ψ.injective (by rw [h0, map_zero])
    rw [this, map_zero] at hp; exact lt_irrefl _ hp
  have habs0 : 0 < |ψ p| := abs_pos.mpr hp0
  field_simp

theorem sign_sq (x : ℝ) (hx : x ≠ 0) : (x / |x|) = 1 ∨ (x / |x|) = -1 := by
  rcases lt_or_gt_of_ne hx with h | h
  · right; rw [abs_of_neg h]; field_simp
  · left; rw [abs_of_pos h]; field_simp

/-- Corner angles lie in `(0, pi)`. -/
theorem angleAt_mem (T : Tri) (k : Fin 3) : 0 < angleAt T k ∧ angleAt T k < Real.pi := by
  have hpos : ∀ j, 0 < angleAt T j := fun j => Erdos634.MarchFlank.cornerAngle_pos T j
  refine ⟨hpos k, ?_⟩
  have hs : ∑ j, angleAt T j = Real.pi := by
    have := Erdos634.Geometry.cornerAngle_sum T
    simp only [Fin.sum_univ_three, angleAt]
    simpa using this
  have h3 : ∀ j, j ≠ k → 0 < angleAt T j := fun j _ => hpos j
  have : angleAt T k < ∑ j, angleAt T j := by
    have hmem : k ∈ (Finset.univ : Finset (Fin 3)) := Finset.mem_univ k
    have : ∑ j ∈ Finset.univ.erase k, angleAt T j > 0 := by
      apply Finset.sum_pos
      · intro j _; exact hpos j
      · exact ⟨if k = 0 then 1 else 0, by
          rw [Finset.mem_erase]; fin_cases k <;> simp⟩
    rw [← Finset.add_sum_erase _ _ hmem]
    linarith
  linarith

/-- An angle in `(0, pi)` is determined by its cotangent. -/
theorem angle_eq_of_lcot_eq {x y : ℝ} (hx : 0 < x ∧ x < Real.pi) (hy : 0 < y ∧ y < Real.pi)
    (h : lcot x = lcot y) : x = y := by
  have sx : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2
  have sy : 0 < Real.sin y := Real.sin_pos_of_pos_of_lt_pi hy.1 hy.2
  unfold lcot at h
  rw [div_eq_div_iff sx.ne' sy.ne'] at h
  have hs : Real.sin (y - x) = 0 := by
    rw [Real.sin_sub]; linarith
  have := (Real.sin_eq_zero_iff_of_lt_of_lt (by linarith [hx.2, hy.1]) (by linarith [hx.1, hy.2])).mp hs
  linarith

end Erdos634.Laczkovich.L23I
