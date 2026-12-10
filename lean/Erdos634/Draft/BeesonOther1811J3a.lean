import Erdos634.Draft.BeesonOther1811J1

/-!
# Beeson 1811.09723 v5, Lemma 14: kernel check of the finite box for N in [24, 31], empty allowed list (no rational tile)

NOTE, UNAUDITED.  Credit: Michael Beeson (Lemma 14, Fig. 24), Laczkovich, Zhang, Herdt, Rosu, Paliy.  Certificate (Rust: rational roots and an independent brute force agree):
`internal working notes`.  Chunked to stay under 7 GB per `lean` process.
-/

namespace Erdos634.Draft.BeesonOther1811J

theorem boxNil_J3a : ∀ N ∈ List.range' 24 8, BoxOK [] N 1 ∧ BoxOK [] N (-1) := by decide +kernel

#print axioms boxNil_J3a

end Erdos634.Draft.BeesonOther1811J
