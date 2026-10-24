import Mathlib
import Erdos634.Draft.BeesonOther1206G
import Erdos634.R143TilingBridge

/-!
# Witness for Beeson TT-I (arXiv 1206.2231) Lemma 2 (`BeesonOther1206G.euler_equation`): the kernel-checked 143-tiling

NOTE, UNAUDITED.  Credit: Beeson, Laczkovich, Zhang, Herdt, Rosu, Paliy.  Formalization debt, not progress on the /goal outcomes.
The hypothesis of `euler_equation` (a `CongruentDissection`) is inhabited by the 143-tiling of the triangle (39,49,55) by (3,5,7); the
instance of Lemma 2 is `143 = 1 + Nb + Nn + 2 Ns` for that tiling.  The census (Nb, Nn, Ns) itself is not computed here.
-/

namespace Erdos634.Draft.BeesonOther1206G

open Erdos634.Geometry

theorem euler_equation_witness_143 :
    ∃ D : CongruentDissection 143, 143 - 1 = Nb D + Nn D + 2 * Ns D := by
  obtain ⟨D, -⟩ := Erdos634.R143TilingBridge.r143_dissection_shape
  exact ⟨D, euler_equation_printed D⟩

#print axioms euler_equation_witness_143

end Erdos634.Draft.BeesonOther1206G
