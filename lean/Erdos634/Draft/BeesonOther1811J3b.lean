import Erdos634.Draft.BeesonOther1811J1

/-!
# Beeson 1811.09723 v5, Lemma 14: kernel check of the finite box for N in [32, 35], empty allowed list (no rational tile)

NOTE, UNAUDITED.  Credit: Michael Beeson (Lemma 14, Fig. 24), Laczkovich, Zhang, Herdt, Rosu, Paliy.  Certificate (Rust: rational roots and an independent brute force agree):
`internal working notes`.  Chunked to stay under 7 GB per `lean` process.
-/

namespace Erdos634.Draft.BeesonOther1811J

theorem boxNil_J3b : ∀ N ∈ List.range' 32 4, BoxOK [] N 1 ∧ BoxOK [] N (-1) := by decide +kernel

#print axioms boxNil_J3b

end Erdos634.Draft.BeesonOther1811J
