import Mathlib
import Erdos634.Draft.BeesonZ22

/-!
# Beeson-Zhang (arXiv 2604.01314v1), Lemma 3.5: the graph `Gamma_a` step (degree sum and Table 4)

NOTE, UNAUDITED.  Credit: Beeson-Zhang (arXiv 2604.01314v1, proof of Lemma 3.5, Table 4), Beeson (arXiv 1206.1974 v7, links),
Beeson-Rosu, Zhang, Laczkovich, Paliy.  Formalization debt, not progress on the /goal outcomes.

Printed: "`f(Q)` = out-degree of `Q` minus in-degree ... f(P) = 0 since every link contributes indegree 1 to the vertex at the head of the
link, and outdegree 1 to the vertex at the tail" (`sum_f_zero`); Table 4 (`f` is `1` at a center, `>= -1` at a star, `>= 0` at every other
vertex type and at `A, B, C`); summing, `0 = sum f >= C - S`, against `C - S = 2 S2 + 1 > 0` of equation (1) (`Draft/BeesonZ22.balance`).
`lemma35_contra` is that last step as a statement over an arbitrary finite digraph with a vertex-type labelling.
HONEST SCOPE: the hypotheses `hb` (Table 4) and `hbal` (equation (1)) are the geometric content of the printed proof (center: three
tiles, odd count of a/b edges; star: in-degree at most 1 as two lines cannot cross at a link's end; Lemma 3.2 at simple vertices;
the "no relation" assumption).  They are NOT derived here; the conclusion `False` is the printed contradiction.  `wit_hb` shows `hb`
alone is satisfiable (so the contradiction is carried by equation (1), as printed), `sum_f_zero` is unconditional.
-/

namespace Erdos634.Draft.BeesonZ35

open Erdos634.Draft.BeesonZ22

section
variable {V L : Type*} [Fintype V] [Fintype L] [DecidableEq V]

/-- `f(Q)`: out-degree minus in-degree in a digraph with links `l : L` from `tail l` to `head l`. -/
def f (head tail : L → V) (v : V) : ℤ :=
  ((Finset.univ.filter (fun l => tail l = v)).card : ℤ) - (Finset.univ.filter (fun l => head l = v)).card

theorem sum_f_zero (head tail : L → V) : ∑ v, f head tail v = 0 := by
  unfold f
  rw [Finset.sum_sub_distrib]
  have h1 : ∑ v, ((Finset.univ.filter (fun l => tail l = v)).card : ℤ) = Fintype.card L := by
    exact_mod_cast (Finset.card_eq_sum_card_fiberwise (f := tail) (s := Finset.univ) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)).symm.trans (Finset.card_univ)
  have h2 : ∑ v, ((Finset.univ.filter (fun l => head l = v)).card : ℤ) = Fintype.card L := by
    exact_mod_cast (Finset.card_eq_sum_card_fiberwise (f := head) (s := Finset.univ) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)).symm.trans (Finset.card_univ)
  rw [h1, h2]; ring

/-- Table 4 lower bounds on `f` (`none` = a corner A, B, C). -/
def bnd : Option VT → ℤ
  | some .center => 1
  | some .star => -1
  | _ => 0

open Classical in
/-- **Lemma 3.5, the `Gamma_a` contradiction.** -/
theorem lemma35_contra (head tail : L → V) (cls : V → Option VT)
    (hb : ∀ v, bnd (cls v) ≤ f head tail v)
    (hbal : ((Finset.univ.filter (fun v => cls v = some VT.center)).card : ℤ)
        - ((Finset.univ.filter (fun v => cls v = some VT.star)).card
          + (Finset.univ.filter (fun v => cls v = some VT.gstar)).card)
      = 2 * (Finset.univ.filter (fun v => cls v = some VT.dstar)).card + 1) : False := by
  have h0 := sum_f_zero head tail
  have hs : ∑ v, bnd (cls v) ≤ ∑ v, f head tail v := Finset.sum_le_sum (fun v _ => hb v)
  have hfib : ∑ v, bnd (cls v) = ∑ o : Option VT, ((Finset.univ.filter (fun v => cls v = o)).card : ℤ) * bnd o := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := (Finset.univ : Finset (Option VT))) (g := cls)
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl (fun o _ => ?_)
    rw [Finset.sum_congr rfl (g := fun _ => bnd o) (fun v hv => by rw [(Finset.mem_filter.mp hv).2])]
    simp
  have e : (Finset.univ : Finset VT) = {.simple, .star, .center, .dstar, .gstar, .dsimple} := by
    ext t; cases t <;> simp
  rw [hfib, Fintype.sum_option, e] at hs
  simp [bnd] at hs
  have := Nat.zero_le (Finset.univ.filter (fun v => cls v = some VT.dstar)).card
  have := Nat.zero_le (Finset.univ.filter (fun v => cls v = some VT.gstar)).card
  linarith

end

/-- `hb` alone is satisfiable (center at the tail, star at the head of one link): the contradiction comes from equation (1). -/
theorem wit_hb : ∃ (head tail : Unit → Bool) (cls : Bool → Option VT),
    (∀ v, bnd (cls v) ≤ f head tail v) ∧ ∑ v, f head tail v = 0 :=
  ⟨fun _ => false, fun _ => true, fun b => if b then some VT.center else some VT.star,
    by decide, sum_f_zero _ _⟩

#print axioms sum_f_zero
#print axioms lemma35_contra
#print axioms wit_hb
end Erdos634.Draft.BeesonZ35
