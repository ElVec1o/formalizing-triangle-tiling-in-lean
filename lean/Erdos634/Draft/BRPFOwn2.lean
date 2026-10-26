import Mathlib
import Erdos634.Draft.BRPFA
import Erdos634.Draft.BRPFB
import Erdos634.Draft.BRPFC
import Erdos634.Draft.BRPFD
import Erdos634.Draft.BeesonMap31c
import Erdos634.Draft.BeesonMap31e
import Erdos634.Draft.BRPFOwn1

/-!
# BRPFOwn2: the printed results between Lemma 34 and Theorem 42 (Beeson-Rosu v3), named for the OWN ROUTE, with Lemma 38

NOTE, UNAUDITED.  Credit: Michael Beeson and Rosu (arXiv 2607.23453 v3, Lemmas 35-40, Theorems 37, 41, 42), Beeson (1206.2229), Laczkovich, Zhang, Bonfioli, Paliy, Herdt.
Formalization debt, not progress on the /goal outcomes.  This module proves only Lemma 38 and names the others; the dependency scan (`BRPFOwnDeps`, `machinery/BRPF_OWN_ROUTE_SCAN.txt`) shows that none of them reaches
`theoremP_6`, `RWStatementProof.rwStatement`, `BaseBetaFullUnc.basebeta_full_unc`.

| printed | Lean | where |
|---|---|---|
| Lemma 35 (isosceles-beta side lengths, with equation (6)) | `lemma35` = `BRPFC.lemma35_unc` | BRPFC |
| Lemma 36 (no b edges on the equal sides) | `lemma36` = `BRPFB.lemma36_v3`: a VARIANT, not on the path (extra hypothesis `K*M < K^2 - M^2`, i.e. `a < b`, general `lam`; not the printed all-`0<m<k`, `j = 1` form) | BRPFB |
| Theorem 37 (no j = 1 tiling of the isosceles-beta triangle) | `thm37_j1` = `BeesonMap31c.thm37_j1` | BeesonMap31c |
| Lemma 38 (gamma > pi/2) | `lemma38` (here) | BRPFOwn2 |
| Lemma 39 (triquadratic side lengths) | `lemma39` = `BRPFA.r_l39_v3`: a VARIANT, not on the path (real-side `(M,K, M^2+N=2K^2)` form, not the printed `j(m,k)` form with coprime integer sides) | BRPFA |
| Lemma 40 (trisector decomposition) | `lemma40` = `BRPFD.lemma40` | BRPFD |
| Theorem 41 (j > 1; N not squarefree) | `thm41` = `BeesonMap31e.r_t41_unc` (tack a quadratic tiling, Lemma 40, then Theorem 37) | BeesonMap31e |
| Theorem 42, right to left | `BRPFOwn1.prime_tilings_converse` | BRPFOwn1 |
-/

namespace Erdos634.Draft.BRPFOwn2

/-- **Lemma 38** (printed): `3 alpha + 2 beta = pi` forces `gamma > pi/2` (`pi = alpha + 2 (pi - gamma)`, so `2 gamma = pi + alpha`). -/
theorem lemma38 {α β γ : ℝ} (hα : 0 < α) (hs : α + β + γ = Real.pi) (h3 : 3 * α + 2 * β = Real.pi) :
    Real.pi / 2 < γ := by linarith

alias lemma35 := Erdos634.Draft.BRPFC.lemma35_unc
alias lemma36 := Erdos634.Draft.BRPFB.lemma36_v3
alias lemma39 := Erdos634.Draft.BRPFA.r_l39_v3
alias lemma40 := Erdos634.Draft.BRPFD.lemma40
alias thm37_j1 := Erdos634.BeesonMap31c.thm37_j1
alias thm41 := Erdos634.BeesonMap31e.r_t41_unc
alias thm42_converse := Erdos634.Draft.BRPFOwn1.prime_tilings_converse

end Erdos634.Draft.BRPFOwn2

#print axioms Erdos634.Draft.BRPFOwn2.lemma38
