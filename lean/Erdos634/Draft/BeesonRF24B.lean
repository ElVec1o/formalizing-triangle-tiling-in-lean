import Erdos634.Draft.BeesonRF24A

/-!
# Beeson (arXiv 1206.1974 v7), Lemma 11.11 and Theorem 11.18: the counting layer, in abstract form (internal working notes, an earlier work stream)

NOTE, UNAUDITED.  Credit: Michael Beeson (arXiv 1206.1974 v7, Lemma 11.11, Theorem 11.18), Rosu, Zhang, Laczkovich, Paliy.  Formalization debt, not progress on the /goal outcomes.

Lemma 11.11 (printed): `n` and `m` = numbers of tiles with an edge or vertex on `AB`, on `BC`; `s`, `t` = numbers of tiles supported by `AB`, with exactly one vertex on `AB`; `t >= s - 1`.
Printed count `n + m <= N - 3` is wrong by 2: a tile at the apex `B` touches both legs (vertex at `B`), and there are two tiles at `B` (angle `alpha + beta`: `RF22`/`corner_B_counts`).
Correct count: `n + m <= N - 3 + 2 = N - 1`, hence `s <= (N+1)/4` for the leg with `n <= m` (NOT the printed `(N-1)/4`, nor strict `< N/4`).

What is proved here (sets of tile indices, no geometry): from `Z` (>= 3 tiles touching neither leg: the middle tiles of the base, Lemma 11.10/11.9/11.8), `|U ∩ V| <= 2`:
* `count_nm`: `|U| + |V| + 1 <= N`;
* `leg_counts`: `4 s1 <= N+1` and `2 s1 + s2 <= N` (`s2 <= |V|`), plus the parity version `4 s1 <= N` for even `N`;
* `t1118_conditional`: with `RF24A.t1118_repaired`, the Theorem 11.18 exclusion of `N in 16..44 \ {20,28,36,44}` from these counts, `r, r' >= 1`, at most one leg with `q = 0`.
* `eq_case_arith_19`: the equality `4 s1 = N + 1` is arithmetically consistent (`N = 19`, `s1 = 5`, `t1 = 4`, `n = m = 9`), so the strict bound is not obtained by counting alone.
NOT proved (geometric, named in internal working notes): the hypotheses `hZ` (three tiles touching neither leg), `hUV` (<= 2 common tiles), `hU` (`s + t <= n`), `ht` (`t >= s - 1`) for an actual `CongruentDissection`, and `q = 0` on at most one leg.
-/

namespace Erdos634.Draft.BeesonRF24B

theorem count_nm {N : ℕ} (U V Z : Finset (Fin N)) (hUV : (U ∩ V).card ≤ 2) (hZ : 3 ≤ Z.card)
    (hZU : Disjoint Z U) (hZV : Disjoint Z V) : U.card + V.card + 1 ≤ N := by
  have h1 : (U ∪ V).card + (U ∩ V).card = U.card + V.card := Finset.card_union_add_card_inter U V
  have h2 : Disjoint Z (U ∪ V) := Finset.disjoint_union_right.mpr ⟨hZU, hZV⟩
  have h3 : (Z ∪ (U ∪ V)).card = Z.card + (U ∪ V).card := Finset.card_union_of_disjoint h2
  have h4 : (Z ∪ (U ∪ V)).card ≤ N := by
    have := Finset.card_le_univ (Z ∪ (U ∪ V)); simpa using this
  omega

theorem leg_counts {N : ℕ} (U V Z : Finset (Fin N)) (hUV : (U ∩ V).card ≤ 2) (hZ : 3 ≤ Z.card)
    (hZU : Disjoint Z U) (hZV : Disjoint Z V) (s1 t1 s2 : ℕ) (hU : s1 + t1 ≤ U.card) (ht : s1 ≤ t1 + 1)
    (hs2 : s2 ≤ V.card) (hle : U.card ≤ V.card) :
    4 * s1 ≤ N + 1 ∧ 2 * s1 + s2 ≤ N ∧ (N % 2 = 0 → 4 * s1 ≤ N) := by
  have h := count_nm U V Z hUV hZ hZU hZV
  refine ⟨by omega, by omega, fun he => by omega⟩

/-- Theorem 11.18 (range `16..44`), conditional on the counting hypotheses and on at most one leg with `q = 0`. -/
theorem t1118_conditional {N : ℕ} (U V Z : Finset (Fin N)) (hUV : (U ∩ V).card ≤ 2) (hZ : 3 ≤ Z.card)
    (hZU : Disjoint Z U) (hZV : Disjoint Z V) (t1 : ℕ) (k m p q r p' q' r' : ℕ)
    (hU : (p + q + r) + t1 ≤ U.card) (ht : p + q + r ≤ t1 + 1) (hs2 : p' + q' + r' ≤ V.card) (hle : U.card ≤ V.card)
    (hN1 : 16 ≤ N) (hN2 : N ≤ 44) (h20 : N ≠ 20) (h28 : N ≠ 28) (h36 : N ≠ 36) (h44 : N ≠ 44)
    (hk : k < m) (hm : m < 2 * k) (hg : Nat.gcd k m = 1) (hr : 1 ≤ r) (hr' : 1 ≤ r') (hq : 1 ≤ q ∨ 1 ≤ q')
    (hX : p * k ^ 2 + q * (m ^ 2 - k ^ 2) + r * (m * k) = p' * k ^ 2 + q' * (m ^ 2 - k ^ 2) + r' * (m * k))
    (hA : (p * k ^ 2 + q * (m ^ 2 - k ^ 2) + r * (m * k)) ^ 2 = N * k ^ 2 * (m ^ 2 - k ^ 2)) : False := by
  obtain ⟨h1, h2, -⟩ := leg_counts U V Z hUV hZ hZU hZV (p + q + r) t1 (p' + q' + r') hU ht hs2 hle
  exact Erdos634.Draft.BeesonRF24A.t1118_repaired N k m p q r p' q' r' hN1 hN2 h20 h28 h36 h44 hk hm hg hr hr' hq h1 h2 hX hA

/-- the equality case `4 s1 = N + 1` is arithmetically consistent with the counts (`N = 19`). -/
theorem eq_case_arith_19 : ∃ (N s1 t1 n m : ℕ), N = 19 ∧ 4 * s1 = N + 1 ∧ s1 ≤ t1 + 1 ∧ s1 + t1 = n ∧ n = m ∧ n + m + 1 = N :=
  ⟨19, 5, 4, 9, 9, rfl, rfl, by decide, rfl, rfl, rfl⟩

/-- witness for the hypotheses of `leg_counts` (`N = 20`, `s1 = 4`, `t1 = 3`, `|U| = 7`, `|V| = 8`, `s2 = 4`): sets exist in `Fin 20`. -/
theorem wit_leg_counts : ∃ (U V Z : Finset (Fin 20)), (U ∩ V).card ≤ 2 ∧ 3 ≤ Z.card ∧ Disjoint Z U ∧ Disjoint Z V ∧ U.card ≤ V.card := by
  refine ⟨Finset.univ.filter (fun i : Fin 20 => i.val < 7), Finset.univ.filter (fun i : Fin 20 => 5 ≤ i.val ∧ i.val < 13),
    Finset.univ.filter (fun i : Fin 20 => 15 ≤ i.val ∧ i.val < 18), ?_⟩
  decide +kernel

end Erdos634.Draft.BeesonRF24B

#print axioms Erdos634.Draft.BeesonRF24B.count_nm
#print axioms Erdos634.Draft.BeesonRF24B.leg_counts
#print axioms Erdos634.Draft.BeesonRF24B.t1118_conditional
#print axioms Erdos634.Draft.BeesonRF24B.eq_case_arith_19
#print axioms Erdos634.Draft.BeesonRF24B.wit_leg_counts
