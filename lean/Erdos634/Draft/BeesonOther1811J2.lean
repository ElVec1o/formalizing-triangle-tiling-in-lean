import Erdos634.Draft.BeesonOther1811J1

/-!
# Beeson 1811.09723 v5, Lemma 14: kernel check of the finite box for N in [0, 24) with empty allowed list (no rational tile)

NOTE, UNAUDITED.  Credit: Michael Beeson (Lemma 14, Fig. 24), Laczkovich, Zhang, Herdt, Rosu, Paliy.  Certificate (Rust, independent): `internal working notes`.
-/

namespace Erdos634.Draft.BeesonOther1811J

theorem boxNil_J2 : ∀ N ∈ List.range' 0 24, BoxOK [] N 1 ∧ BoxOK [] N (-1) := by decide +kernel

#print axioms boxNil_J2

end Erdos634.Draft.BeesonOther1811J
