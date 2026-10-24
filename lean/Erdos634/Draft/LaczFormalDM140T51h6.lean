import Mathlib
import Erdos634.Draft.LaczFormalDM140T51h3
import Erdos634.Draft.LaczFormalDM140T51h5
import Erdos634.Draft.LaczFormal32e3

/-!
# Laczkovich, Discrete Math. 140 (1995) Thm 5.1: non-vacuity witnesses for parts h3, h5 (part h6)

NOTE, UNAUDITED.  Credit: Miklos Laczkovich (DM 140 (1995) Thm 5.1), Beeson-Zhang.

`oneTile T`: the one-tile `SimRD` of any triangle (model = the tile).  The hypotheses of `T51h3.normalize` (a `SimRD` with region = carrier of `T`)
and of `T51h5.thm23_of_right_triangle` (additionally a right angle at a corner of `T`) are therefore satisfiable: for the right triangle
`RG.tile1` (angles pi/4, pi/2, pi/4) the conclusions are instantiated below.
-/

open Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal.RG Erdos634.TilePlacement

namespace Erdos634.Draft.LaczFormal.T51h6

noncomputable abbrev T1 : Tri := Erdos634.Draft.CaseALemmaHPiFour.tile1

noncomputable def oneTile (T : Tri) : SimRD 1 where
  region := T.carrier
  tile := fun _ => T
  covers := Set.iUnion_const _
  interiors_disjoint := fun i j h => absurd (Subsingleton.elim i j) h
  model := T
  angles_match := fun _ => ⟨1, fun v => by simp⟩

theorem oneTile_region (T : Tri) : (oneTile T).region = T.carrier := rfl

theorem normalize_witness :
    ∃ (D' : SimRD 1) (T' : Tri), D'.region = T'.carrier ∧ (T'.pts 1 - T'.pts 0) 1 = 0 ∧ T'.pts 0 1 ≤ T'.pts 2 1 :=
  let ⟨D', T', h1, _, _, h4, h5, _⟩ := Erdos634.Draft.LaczFormal.T51h3.normalize (oneTile T1) T1 rfl
  ⟨D', T', h1, h4, h5⟩

theorem e1_witness :
    (∃ l, (oneTile T1).model.angleAt l = Real.pi / 2) ∨
      ∃ σ : Equiv.Perm (Fin 3), Erdos634.Laczkovich.L23V.T4pi ((oneTile T1).model.angleAt (σ 0))
        ((oneTile T1).model.angleAt (σ 1)) ((oneTile T1).model.angleAt (σ 2)) :=
  Erdos634.Draft.LaczFormal.T51h5.thm23_of_right_triangle (oneTile T1) T1 rfl 1 Erdos634.Draft.LaczFormal.RG.tile1_angleAt1

end Erdos634.Draft.LaczFormal.T51h6
