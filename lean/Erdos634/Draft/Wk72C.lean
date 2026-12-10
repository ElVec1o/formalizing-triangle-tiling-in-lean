import Erdos634.Draft.Wk72B

/-!
# Wk72C: the polynomial-extension functor `polyExt : Alg → Alg` (adjoin a root `θ` of a monic relation)

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich, DCG 19 (1998) (the numbers that need the layer); generic.
Given an `Alg` `A`, a real `θ` with `θ ∈ θi` (rational enclosure) and `θ^d = Σ ev(r_i) θ^i` (`rBE = [r_{d-1}, …, r_0]`, `d = rBE.length`), `polyExt A rBE θ θi hθ hrel` is the `Alg` of
polynomials in `θ` over `A` reduced modulo the relation: all ring laws for `ev` (`= evB θ`), the exact zero test and the Horner enclosure are proved sound.
No irreducibility of the relation is assumed (the zero test is sound for any relation, complete when the relation is the minimal polynomial).
-/

namespace Erdos634.Draft.Wk72

open PE

noncomputable def polyExt (A : Alg) (rBE : List A.S) (θ : ℝ) (θi : IV) (hθ : InIV θi θ)
    (hrel : evB A θ rBE = θ ^ rBE.length) : Alg where
  S := List A.S
  add := padd A
  neg := fun p => p.map A.neg
  mul := fun p q => reduceF A rBE (pmul A p q).length (pmul A p q)
  zero := []
  one := [A.one]
  ofInt := fun k => [A.ofInt k]
  ev := evB A θ
  isZero := isZeroL A
  iv := fun p => ivH A θi (0, 0) p
  ev_add := fun a b => evB_padd θ a b
  ev_neg := fun a => evB_neg θ a
  ev_mul := fun a b => by
    rw [evB_reduceF θ rBE hrel, evB_pmul]
  ev_zero := by simp [evB]
  ev_one := by simp [evB, A.ev_one]
  ev_ofInt := fun k => by simp [evB, A.ev_ofInt]
  isZero_sound := fun a h => isZeroL_sound θ h
  iv_sound := fun p => by
    have h0 : InIV ((0 : ℚ), (0 : ℚ)) (0 : ℝ) := by unfold InIV; simp
    have := ivH_sound hθ p h0
    rwa [evH_eq, zero_mul, zero_add] at this

end Erdos634.Draft.Wk72
