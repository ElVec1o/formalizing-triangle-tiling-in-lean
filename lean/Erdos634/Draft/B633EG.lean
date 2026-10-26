import Mathlib
import Erdos634.Draft.B633EF
import Erdos634.Draft.B633NK
import Erdos634.Draft.B633NI
import Erdos634.Draft.B633NL3

/-!
# B633EG: Props 19-22 of Beeson-Laczkovich-Zhang PROVED (`B633ND.E19 .. E22`), and the hypothesis-free forms of every statement that used them

NOTE, UNAUDITED.  Credit: Beeson-Laczkovich-Zhang (Props 19-22 and everything below), work item `E19_22_PROOFS_2026-10-26` (the 2-isogeny descent proofs), Fermat, Euler, Mordell, Cassels.
`e19 .. e22` are the named hypotheses of `B633ND` (the four rank-0 elliptic-curve facts), now THEOREMS (`B633EF.E19_proved`, `B633ED.E20_proved`, `B633EE.E21_proved`, `B633EC.E22_proved`; standard axioms, no `sorry`).
The hypothesis-free forms: `thm1_iff_unc` (Erdos 633 Theorem 1, the full iff), `thm1_backward_unc`, `thm3_unc` (Theorem 3), `prop26_unc`, `prop27_unc`, `prop28_unc`, `prop30_unc`, `thm32_exist1_unc`, `thm32_exist2_unc`
(the existence halves of Theorem 32).  The older statements (with the four hypotheses) are unchanged and remain valid.
-/

namespace Erdos634.Draft.B633EG

theorem e19 : Erdos634.Draft.B633ND.E19 := Erdos634.Draft.B633EF.E19_proved
theorem e20 : Erdos634.Draft.B633ND.E20 := Erdos634.Draft.B633ED.E20_proved
theorem e21 : Erdos634.Draft.B633ND.E21 := Erdos634.Draft.B633EE.E21_proved
theorem e22 : Erdos634.Draft.B633ND.E22 := Erdos634.Draft.B633EC.E22_proved

theorem thm1_iff_unc : Erdos634.Draft.BeesonOther633G.Thm1Statement := Erdos634.Draft.B633NG.thm1_iff e19 e20 e21 e22

theorem thm1_backward_unc : type_of% (@Erdos634.Draft.B633NG.thm1_backward e19 e20 e21 e22) := @Erdos634.Draft.B633NG.thm1_backward e19 e20 e21 e22

theorem thm3_unc {N : ℕ} : type_of% (@Erdos634.Draft.B633NI.thm3 N e19 e20 e21 e22) := @Erdos634.Draft.B633NI.thm3 N e19 e20 e21 e22

theorem prop26_unc : type_of% (@Erdos634.Draft.B633NH.prop26_printed e19) := @Erdos634.Draft.B633NH.prop26_printed e19
theorem prop27_unc : type_of% (@Erdos634.Draft.B633NH.prop27_printed e20) := @Erdos634.Draft.B633NH.prop27_printed e20
theorem prop28_unc : type_of% (@Erdos634.Draft.B633NH.prop28_printed e21) := @Erdos634.Draft.B633NH.prop28_printed e21
theorem prop30_unc : type_of% (@Erdos634.Draft.B633NH.prop30_printed e22) := @Erdos634.Draft.B633NH.prop30_printed e22

theorem thm32_exist1_unc : type_of% (@Erdos634.Draft.B633NK.thm32_exist1 e19) := @Erdos634.Draft.B633NK.thm32_exist1 e19
theorem thm32_exist2_unc : type_of% (@Erdos634.Draft.B633NK.thm32_exist2 e20 e21) := @Erdos634.Draft.B633NK.thm32_exist2 e20 e21

end Erdos634.Draft.B633EG

#print axioms Erdos634.Draft.B633EG.thm1_iff_unc
#print axioms Erdos634.Draft.B633EG.thm3_unc
#print axioms Erdos634.Draft.B633EG.thm32_exist1_unc
#print axioms Erdos634.Draft.B633EG.thm32_exist2_unc
#print axioms Erdos634.Draft.B633EG.prop26_unc
#print axioms Erdos634.Draft.B633EG.prop30_unc
