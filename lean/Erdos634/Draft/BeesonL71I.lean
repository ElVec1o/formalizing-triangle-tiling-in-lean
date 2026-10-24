import Erdos634.Draft.BeesonL71B

/-!
# Beeson 1206.1974 v7, Lemma 7.1, chunk I: the parity count in fan order (first ray non-`c`, last ray `c`)

NOTE, UNAUDITED.  Credit: Michael Beeson (1206.1974 v7, Lemma 7.1), Beeson-Rosu, Zhang, Laczkovich, Paliy.
Formalization debt, not progress on the /goal outcomes.

`fan_parity` of chunk B counted from the `c` end; the real half-fan runs from the extension tile (first spoke `p`, NOT `c`) to the tile on `XY`
(last spoke `q`, `c`).  `fan_parity_fwd`: tiles `0..r`, `cp i` / `cq i`: the `p`- / `q`-spoke of tile `i` carries a `c` edge.  Conclusion: some interior
ray `j+1` (`j < r`) has a `c` on exactly one side: `cq j <> cp (j+1)`.
-/

namespace Erdos634.BeesonL71

open Finset

theorem fan_parity_fwd (r : ℕ) (nr cp cq : ℕ → Bool)
    (hnr : ∀ i, i ≤ r → nr i = true → (cq i = true ↔ cp i = false))
    (hr : ∀ i, i ≤ r → nr i = false → cp i = false ∧ cq i = false)
    (h0 : cp 0 = false) (hl : cq r = true)
    (hev : Even (∑ i ∈ range (r + 1), b2n (nr i))) :
    ∃ j, j < r ∧ cq j ≠ cp (j + 1) := by
  obtain ⟨j, hj, hne⟩ := fan_parity (r + 1) (Nat.succ_pos r) (fun i => nr (r - i)) (fun i => cq (r - i)) (fun i => cp (r - i))
    (fun i hi h => hnr (r - i) (by omega) h)
    (fun i hi h => (hr (r - i) (by omega) h).symm)
    (by simpa using hl) (by simpa using h0)
    (by
      have : ∑ i ∈ range (r + 1), b2n (nr (r - i)) = ∑ i ∈ range (r + 1), b2n (nr i) :=
        Finset.sum_range_reflect (fun i => b2n (nr i)) (r + 1)
      rw [this]; exact hev)
  refine ⟨r - (j + 1), by omega, ?_⟩
  have e2 : r - (j + 1) + 1 = r - j := by omega
  intro h
  rw [e2] at h
  exact hne h.symm

end Erdos634.BeesonL71

#print axioms Erdos634.BeesonL71.fan_parity_fwd
