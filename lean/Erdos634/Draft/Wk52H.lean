import Erdos634.Draft.Wk52G

/-!
# Wk52H: the reduced polygon is simple (DCG 19 Lemma 7, atom R5s, simplicity half of `SimpleNew`)

NOTE / UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  Credit: M. Laczkovich, DCG 19 (1998) 411-425, Lemma 7.
**`simple_newVF`**: for `H : RedOK B y t m`, `N = M + 3` and `SmallOK B m M` (the `6 l` neighbourhood of the side misses the unchanged edges), there is a `SimpleLoop (nn B m)` whose vertex function is
`newVF B m`.  Proof: `simpleLoop_of_nat` (Wk52A) with the cyclic adjacency (`adj_*`) and non-adjacency (`na_*`) lemmas of Wk52G, by cases on the families (zig-zag, `e2`, unchanged edges, `e4`) of the two indices.
-/

namespace Erdos634.Draft.Wk52

open scoped Classical RealInnerProductSpace Fin.NatCast
open Erdos634.Geometry Erdos634.Draft.LaczFormal.Thm21 Erdos634.Draft.LaczFormal4 Erdos634.Draft.LaczFormal4E Erdos634.Draft.Wk48 Erdos634.Draft.Wk48B Erdos634.Draft.Wk49 Erdos634.Draft.Wk50
open Erdos634.Draft.Wk51
open Erdos634.Draft.LaczFormal.WN (windP edgeSetP)

section
variable {γ δ : ℝ} {B : PolyA γ δ} {y : Bool} {t : List Bool} {m M : ℕ}

theorem adj_all (H : RedOK B y t m) (hN : B.N = M + 3) (hS : SmallOK B m M) {k : ℕ} (hk : k < nn B m) :
    edg B m k ∩ edg B m (nx (nn B m) k) = {newV B m (nx (nn B m) k)} := by
  have hM : 0 < M := by have := four_le B; omega
  have hn := nn_eq (m := m) hN
  have hm := H.hm
  by_cases hlast : k = nn B m - 1
  · subst hlast
    rw [nx_last' B m]
    exact adj_E4Z H hN
  · have hk1 : k + 1 < nn B m := by omega
    rw [nx_lt' hk1]
    rcases (by omega : k + 2 < 2 * m ∨ k + 2 = 2 * m ∨ k = 2 * m - 1 ∨ 2 * m ≤ k) with h | h | h | h
    · exact adj_ZZ H hN h
    · exact adj_ZE2 H hN h
    · subst h
      exact adj_E2K H hN hS hM
    · obtain ⟨x, rfl⟩ : ∃ x, k = 2 * m + x := ⟨k - 2 * m, by omega⟩
      by_cases hx : x + 1 < M
      · exact adj_KK hN hx
      · obtain ⟨M', hM'⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
        subst hM'
        have hxx : x = M' := by omega
        subst hxx
        exact adj_KE4 H hN hS

theorem na_all (H : RedOK B y t m) (hN : B.N = M + 3) (hS : SmallOK B m M) {k l : ℕ} (hkl : k < l) (hl : l < nn B m)
    (h2 : k + 2 ≤ l) (hne : ¬ (k = 0 ∧ l = nn B m - 1)) : Disjoint (edg B m k) (edg B m l) := by
  have hn := nn_eq (m := m) hN
  have hm := H.hm
  rcases (by omega : k + 1 < 2 * m ∨ k = 2 * m - 1 ∨ 2 * m ≤ k) with hk | hk | hk
  · rcases (by omega : l + 1 < 2 * m ∨ l = 2 * m - 1 ∨ (2 * m ≤ l ∧ l + 1 < nn B m) ∨ l = nn B m - 1) with h | h | h | h
    · exact na_ZZ H hN h2 h
    · subst h; exact na_ZE2 H hN (by omega)
    · obtain ⟨x', rfl⟩ : ∃ x', l = 2 * m + x' := ⟨l - 2 * m, by omega⟩
      exact na_ZK H hN hS hk (by omega)
    · subst h
      exact na_ZE4 H hN (by omega) hk
  · subst hk
    rcases (by omega : (2 * m ≤ l ∧ l + 1 < nn B m) ∨ l = nn B m - 1) with h | h
    · obtain ⟨x', rfl⟩ : ∃ x', l = 2 * m + x' := ⟨l - 2 * m, by omega⟩
      exact na_E2K H hN hS (by omega) (by omega)
    · subst h
      exact na_E2E4 H hN
  · obtain ⟨x, rfl⟩ : ∃ x, k = 2 * m + x := ⟨k - 2 * m, by omega⟩
    rcases (by omega : (2 * m ≤ l ∧ l + 1 < nn B m) ∨ l = nn B m - 1) with h | h
    · obtain ⟨x', rfl⟩ : ∃ x', l = 2 * m + x' := ⟨l - 2 * m, by omega⟩
      exact na_KK hN (by omega) (by omega)
    · subst h
      exact na_KE4 H hN hS (by omega)

theorem simple_newVF (H : RedOK B y t m) (hN : B.N = M + 3) (hS : SmallOK B m M) :
    ∃ P : SimpleLoop (nn B m), P.v = newVF B m := by
  have h3 : 3 ≤ nn B m := by have := nn_ge B m; have := H.hm; omega
  exact simpleLoop_of_nat (newV B m) h3 (fun k hk => adj_all H hN hS hk)
    (fun k l hkl hl h2 hne => na_all H hN hS hkl hl h2 hne)

end

end Erdos634.Draft.Wk52
