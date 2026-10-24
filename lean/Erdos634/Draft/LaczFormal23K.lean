import Mathlib
import Erdos634.Draft.LaczFormal23I
import Erdos634.Draft.LaczFormal23J
import Erdos634.MirrorGauge

/-!
# Laczkovich, Combinatorica 10 (1990), Theorem 23 (B5), part K: the conjugate rectangle dissection with the right orientation

NOTE, UNAUDITED.  Credit: Miklos Laczkovich (Combinatorica 10 (1990), pp.290-291, 297), Beeson-Zhang.

* `mirrorR`: the mirror image `(x,y) -> (x,-y)` of a `RegionDissection` (as `Dissection.mirror`).
* `conj_signed`: from the conjugate `RegionDissection` of the signed rectangle `RectI 1 (psi H)` (part J) a dissection `R'` of the
  positive rectangle `Rect 1 (s psi H)`, `s = +-1`, whose tile corners are `(psi c0, s psi c1)`.
* `lcot_conj_s`: Lemma 6 for the sign-twisted conjugate tile: its corner angle has cotangent `eps psi(e)` (part I with the extra sign `s`).
-/

open Erdos634.Geometry Erdos634.TilePlacement Erdos634.KMoment Erdos634.RegionDissection Erdos634.MirrorGauge
open Erdos634.Laczkovich.L1990A (lcot)

namespace Erdos634.Laczkovich.L23K

open Erdos634.Laczkovich.L23H Erdos634.Laczkovich.L23I
open Erdos634.Laczkovich.L1990N (Rect)
open Erdos634.Laczkovich.L1990O (RectI)

variable {N : ℕ}

/-- The mirror image of a region dissection. -/
noncomputable def mirrorR (R : RegionDissection N) : RegionDissection N where
  region := mirrorPt '' R.region
  tile := fun i => Tri.mirror (R.tile i)
  covers := by
    have : (⋃ i, mirrorPt '' (R.tile i).carrier) = mirrorPt '' (⋃ i, (R.tile i).carrier) := by
      rw [Set.image_iUnion]
    simp only [Tri.carrier_mirror]
    rw [this, R.covers]
  interiors_disjoint := by
    intro i j hij
    have hd : Disjoint (interior (R.tile i).carrier) (interior (R.tile j).carrier) :=
      R.interiors_disjoint hij
    simp only [Tri.carrier_mirror]
    have hi : ∀ k, interior (mirrorPt '' (R.tile k).carrier)
        = mirrorPt '' interior (R.tile k).carrier := by
      intro k
      have := mirrorHomeo.image_interior (R.tile k).carrier
      simpa using this.symm
    rw [hi, hi]
    exact (Set.disjoint_image_iff mirrorPt_injective).mpr hd

theorem mirror_RectI (b : ℝ) (hb : b < 0) : mirrorPt '' RectI 1 b = Rect 1 (-b) := by
  ext z
  constructor
  · rintro ⟨w, ⟨h0, h1, h2, h3⟩, rfl⟩
    refine ⟨by simpa using h0, by simpa using h1, ?_, ?_⟩ <;> simp <;> nlinarith
  · rintro ⟨h0, h1, h2, h3⟩
    refine ⟨mirrorPt z, ⟨by simpa using h0, by simpa using h1, ?_, ?_⟩, by simp⟩ <;> simp <;> nlinarith

/-- **Lemma 6 for the sign-twisted conjugate tile.** -/
theorem lcot_conj_s {F : Type*} [Field F] [CharZero F] (ι ψ : F →+* ℝ) (T T' : Tri) (c : Fin 3 → Fin 2 → F)
    (hT : ∀ k v, T.pts k v = ι (c k v)) (s : ℝ) (hs : s = 1 ∨ s = -1)
    (hT' : ∀ k, T'.pts k 0 = ψ (c k 0) ∧ T'.pts k 1 = s * ψ (c k 1))
    (p : F) (hp : 0 < ι p) (hdet : detc c = p ∨ detc c = -p)
    (k : Fin 3) (e : F) (he : ι e = lcot (angleAt T k)) :
    lcot (angleAt T' k) = ψ e * (ψ p / |ψ p|) := by
  have h1 := lcot_angleAt_coords ι T c hT k
  have hs2 : s * s = 1 := by rcases hs with h | h <;> rw [h] <;> norm_num
  have hdet' : T'.det = s * ψ (detc c) := by
    have e0 := fun k => (hT' k).1
    have e1 := fun k => (hT' k).2
    simp only [Tri.det, PiLp.sub_apply, e0, e1, detc, map_sub, map_mul]
    ring
  have h2 : lcot (angleAt T' k) = ψ (dotc c k) / |ψ (detc c)| := by
    rw [lcot_angleAt, cross_eq_det, hdet', abs_mul, map_dotc]
    have : |s| = 1 := by rcases hs with h | h <;> rw [h] <;> norm_num
    rw [this, one_mul]
    congr 1
    simp only [PiLp.sub_apply, dotc]
    have e0 := fun k => (hT' k).1
    have e1 := fun k => (hT' k).2
    simp only [e0, e1]
    linear_combination (ψ (c (k + 1) 1) - ψ (c k 1)) * (ψ (c (k + 2) 1) - ψ (c k 1)) * hs2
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

end Erdos634.Laczkovich.L23K
