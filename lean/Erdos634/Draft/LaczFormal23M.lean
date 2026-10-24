import Mathlib
import Erdos634.Draft.LaczFormal23K
import Erdos634.Draft.LaczFormal23F

/-!
# Laczkovich, Combinatorica 10 (1990), Theorem 23 (B5), part M: the oriented conjugate dissection, and vertex multiplicities

NOTE, UNAUDITED.  Credit: Miklos Laczkovich (Combinatorica 10 (1990), pp.290-291, 297), Beeson-Zhang.

* `conj_signed`: given a `RegionDissection` of `Rect 1 (iota H)` with corners `iota(c)` and equal `|det|`, and a second embedding
  `psi`, there is a `RegionDissection` `R'` of the positive rectangle `Rect 1 (s psi H)` (`s = +-1`) with corners `(psi c0, s psi c1)`.
* `cnt_transport`: the number of tile corners with label `l` at corresponding vertices is the same in `R` and `R'`
  (the vertex of `R'` over `V = pts i0 k0` is `pts' i0 k0`; coincidences of corners are coincidences of coordinates).
-/

open Erdos634.Geometry Erdos634.TilePlacement Erdos634.KMoment Erdos634.RegionDissection Erdos634.MirrorGauge

namespace Erdos634.Laczkovich.L23M

open Erdos634.Laczkovich.L1990N (Rect)
open Erdos634.Laczkovich.L1990O (RectI RectI_eq_Rect)
open Erdos634.Laczkovich.L23K Erdos634.Laczkovich.L23J Erdos634.Laczkovich.L23F

variable {F : Type*} [Field F] [CharZero F]

theorem conj_signed {N : ℕ} (hN : 0 < N) (R : RegionDissection N) (ι ψ : F →+* ℝ)
    (c : Fin N → Fin 3 → Fin 2 → F) (hc : ∀ i k v, (R.tile i).pts k v = ι (c i k v))
    (H : F) (hH : 0 < ι H) (hreg : R.region = Rect 1 (ι H)) (P : ℝ) (hP : ∀ i, |(R.tile i).det| = P) :
    ∃ (s : ℝ) (R' : RegionDissection N), (s = 1 ∨ s = -1) ∧
      (∀ i k, (R'.tile i).pts k 0 = ψ (c i k 0) ∧ (R'.tile i).pts k 1 = s * ψ (c i k 1)) ∧
      R'.region = Rect 1 (s * ψ H) ∧ 0 < s * ψ H := by
  have hreg1 : R.region = Rect (ι 1) (ι H) := by simpa using hreg
  obtain ⟨R'', hpts, hR''⟩ := conj_rect_full hN R ι ψ c hc 1 H (by simp) hH hreg1 P hP
  have hH0 : H ≠ 0 := by rintro rfl; simp at hH
  have hb : ψ H ≠ 0 := fun h => hH0 (ψ.injective (by rw [h, map_zero]))
  rw [map_one] at hR''
  rcases lt_or_gt_of_ne hb with hneg | hpos
  · refine ⟨-1, mirrorR R'', Or.inr rfl, fun i k => ⟨?_, ?_⟩, ?_, by linarith⟩
    · show (mirrorPt ((R''.tile i).pts k)) 0 = _
      rw [mirrorPt_zero, hpts i k 0]
    · show (mirrorPt ((R''.tile i).pts k)) 1 = _
      rw [mirrorPt_one, hpts i k 1]; ring
    · show mirrorPt '' R''.region = _
      rw [hR'', mirror_RectI _ hneg]; congr 1; ring
  · refine ⟨1, R'', Or.inl rfl, fun i k => ⟨hpts i k 0, by rw [hpts i k 1]; ring⟩, ?_, by linarith⟩
    rw [hR'', RectI_eq_Rect _ _ one_pos hpos]; congr 1; ring

variable {N : ℕ} (R R' : RegionDissection N) (lab : Fin N → Equiv.Perm (Fin 3))

theorem cnt_transport
    (hinj : ∀ i k i' k', (R'.tile i).pts k = (R'.tile i').pts k' ↔ (R.tile i).pts k = (R.tile i').pts k')
    (i0 : Fin N) (k0 : Fin 3) (l : Fin 3) :
    cnt R' lab ((R'.tile i0).pts k0) l = cnt R lab ((R.tile i0).pts k0) l := by
  unfold cnt
  congr 1
  ext ⟨i, k⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [hinj i k i0 k0]

end Erdos634.Laczkovich.L23M
