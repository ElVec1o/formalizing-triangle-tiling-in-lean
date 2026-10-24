import Mathlib
import Erdos634.Draft.LaczFormal4n
import Erdos634.Draft.LaczFormal4s

/-!
# Inhabitation of `MSys` (DCG 19 (1998), Lemmas 12, 13 framework): an explicit system

NOTE, UNAUDITED.  Credit: Miklos Laczkovich (DCG 19 (1998), Lemmas 11-13), Beeson, Beeson-Zhang.
Audit item A7 (2026-10-24).  `msys_witness`: for `n = 0`, `v = (1/5, 3/10, 1/2)` (positive, sum 1), the three interior rows
`(0,0,2;1), (0,5,1;2), (5,0,2;2)` form an `MSys` with `N = 5` (column sums `(5,5,5)`, property (iv) holds).  So the structure
`MSys` of `lemma12`/`lemma13` is inhabited and the side hypotheses `hv`, `hs`, `hcor` are satisfiable.

WHAT THIS DOES NOT SHOW (named residual): `lemma12` needs `N > 8n+16` (here `N = 5 <= 16`) and `S.IsMin`; `lemma13` needs `N > 120 n` and
`S.IsMin`, `n >= 1`.  A minimal system with `N > 16` exists only for coordinates with larger denominators (computed, not in Lean: among
primitive `(p,q,r)/D`, `D <= 40`, the largest minimal `N` is 12 at `(5,6,22)/33`; `(1,5,6)/12`, `(1,4,7)/12` admit NO system at all with
`|c0 - c2|, |c1 - c2| <= 400`), and proving `IsMin` needs a lower bound over all multisets of rows (a potential-function certificate).
-/

open scoped BigOperators Classical

namespace Erdos634.Draft.LaczFormal4

namespace Hyg1c

noncomputable def vW : Fin 3 → ℝ := ![1 / 5, 3 / 10, 1 / 2]

def rowsW : Multiset Row := {⟨![0, 0, 2], 1⟩, ⟨![0, 5, 1], 2⟩, ⟨![5, 0, 2], 2⟩}

noncomputable def msys_witness : MSys 0 (fun i : Fin 0 => i.elim0) vW where
  cc := fun i => i.elim0
  rows := rowsW
  hc := fun i => i.elim0
  hrows := by
    intro t ht
    simp only [rowsW, Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl <;>
      simp [Row.sum, vW, Fin.sum_univ_three] <;> norm_num
  hcol := by
    intro l
    fin_cases l <;> simp [rowsW]
  hiv := by
    intro l l' h
    right
    fin_cases l <;> fin_cases l' <;> simp_all [rowsW]

theorem msys_witness_N : msys_witness.N = 5 := by
  simp [MSys.N, msys_witness, rowsW]

theorem vW_pos : ∀ l, 0 < vW l := by
  intro l; fin_cases l <;> simp [vW]

theorem vW_sum : vW 0 + vW 1 + vW 2 = 1 := by
  simp [vW]; norm_num

end Hyg1c

end Erdos634.Draft.LaczFormal4

#print axioms Erdos634.Draft.LaczFormal4.Hyg1c.msys_witness
#print axioms Erdos634.Draft.LaczFormal4.Hyg1c.msys_witness_N
