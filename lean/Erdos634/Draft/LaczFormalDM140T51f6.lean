import Mathlib
import Erdos634.Draft.LaczFormalDM140T51f5

/-!
# Laczkovich, Discrete Math. 140 (1995) Thm 5.1, C3 witness

NOTE, UNAUDITED.  Credit: Miklos Laczkovich (DM 140 (1995) Thm 5.1; Combinatorica 10 (1990)), Beeson-Zhang.

Non-vacuity of `T51f5.conj_tri_full_S`: the one-tile dissection of `T0 = (0,0),(1,0),(0,1)` over `F = Q` with `iota = psi` the cast
`Q -> R`.  Every hypothesis (coordinates, region, areas `p`, uniform sign) is discharged and the conclusion is obtained.
(This is the identity-conjugate case; the substantive instances are the non-trivial embeddings of a number field, which the theorem covers
verbatim.)
-/

open Erdos634.Geometry Erdos634.CertCoord Erdos634.RegionDissection Erdos634.RegionWitness Erdos634.KMoment Erdos634.H1hCT
  Erdos634.Draft.LaczFormal.T51f3

namespace Erdos634.Draft.LaczFormal.T51f6

noncomputable def cT0 : Fin 3 → Fin 2 → ℚ := ![![0, 0], ![1, 0], ![0, 1]]

theorem T0_coords : ∀ k v, T0.pts k v = (Rat.castHom ℝ) (cT0 k v) := by
  intro k v; fin_cases k <;> fin_cases v <;> simp [T0, mkTri_pts, mkPt, cT0]

theorem detc_cT0 : KMoment.detc cT0 = 1 := by simp [KMoment.detc, cT0]

theorem conj_tri_witness :
    ∃ R' : RegionDissection 1, (∀ i k v, (R'.tile i).pts k v = (Rat.castHom ℝ) (cT0 k v)) ∧
      R'.region = (conjTri (Rat.castHom ℝ) cT0 (by rw [detc_cT0]; exact one_ne_zero)).carrier := by
  have hd := T0_coords
  have hT : ∀ i k v, ((singleTile T0).tile i).pts k v = (Rat.castHom ℝ) ((fun _ => cT0) i k v) := fun i => hd
  have hdet : T0.det = 1 := by rw [det_of_coords (Rat.castHom ℝ) T0 cT0 hd, detc_cT0]; simp
  have := Erdos634.Draft.LaczFormal.T51f5.conj_tri_full_S (F := ℚ) (by norm_num) (singleTile T0)
    (Rat.castHom ℝ) (Rat.castHom ℝ) (fun _ => cT0) hT T0 cT0 hd rfl (fun _ => 1)
    (by intro i; show (Rat.castHom ℝ) 1 = |(T0).det|; rw [hdet]; simp)
    (Or.inl (fun _ => by simp))
  obtain ⟨R', h1, h2⟩ := this
  exact ⟨R', h1, by
    convert h2 using 2⟩

end Erdos634.Draft.LaczFormal.T51f6
