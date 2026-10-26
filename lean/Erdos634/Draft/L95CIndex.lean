import Erdos634.Draft.LaczFormalL21
import Erdos634.Draft.LaczFormalL22Par
import Erdos634.Draft.LaczFormalL22Iso
import Erdos634.Draft.LaczFormalL37Plane
import Erdos634.Draft.LaczFormalTrapChart2
import Erdos634.Draft.LaczFormalTrapChart3
import Erdos634.Draft.LaczFormalTrapChart4
import Erdos634.Draft.LaczFormal9u
import Erdos634.Draft.LaczFormal9x
import Erdos634.Draft.LaczFormalL25Thm
import Erdos634.Draft.LaczFormalTransportCor
import Erdos634.Draft.LaczFormalL28All
import Erdos634.Draft.LaczFormalL28Beeson
import Erdos634.Draft.LaczFormalL34Final
import Erdos634.Draft.LaczFormalL35Print
import Erdos634.Draft.LaczFormalL36Wit
import Erdos634.Draft.LaczFormalThm33if1
import Erdos634.Draft.LaczFormalThm33if3
import Erdos634.Draft.LaczFormalThm33if5
import Erdos634.Draft.LaczFormal9a
import Erdos634.Draft.LaczFormal9c
import Erdos634.Draft.LaczFormal9d
import Erdos634.Draft.LaczFormal9f

/-!
# L95C Index: the constructions of Laczkovich, Discrete Math. 140 (1995), Sections 2 and 3, in Lean (Stage A)

NOTE / UNAUDITED.  Prefix `L95C`.  This module proves nothing new: it imports the modules that contain the construction theorems
and prints their axioms (`#print axioms`), so that the dependency on `propext`, `Classical.choice`, `Quot.sound` only is
checkable by one build.  Origin: Beeson asked (2026-10-26) for the CONSTRUCTIONS of Laczkovich 1995, Sections 2 and 3, in Lean.
Credit: M. Laczkovich (the constructions and printed statements, Discrete Math. 140 (1995) 79-94), M. Beeson (the request, the
Theorem 24 range for `N(a0) < 0`, Lemma 52), M. Beeson with Y. Zhang and M. Roșu (the surrounding formalization program), I. Paliy,
Herdt; the trapezoid observation of printed Thm 3.1 is credited by Laczkovich to Mihaletzky.  Formalization debt, not /goal progress.

## NAME table (printed item | Lean declaration | module in `Erdos634.Draft`)

| printed | Lean name | module |
|---|---|---|
| Lemma 2.1 | `Erdos634.LaczL21.lemma21` | LaczFormalL21 |
| Lemma 2.2 (i) | `Erdos634.LaczL22.lemma22_i` | LaczFormalL22Par |
| Lemma 2.2 (ii), plane form | `Erdos634.LaczL37.chart_image_trap` (witness `wit_ii_plane`) | LaczFormalL37Plane |
| Lemma 2.2 (ii), four printed angles | `Erdos634.LaczTrapChart.lemma22_ii_four` | LaczFormalTrapChart3 |
| Lemma 2.2 (iii) | `Erdos634.LaczL22.trap_iii`, `Erdos634.LaczL37.lemma22_iii_plane`, four-angle form `Erdos634.LaczTrapChart.lemma22_iii_four` | LaczFormalL22Iso, LaczFormalL37Plane, LaczFormalTrapChart4 |
| Thm 2.3 | `Erdos634.Laczkovich9u.thm23_printed` | LaczFormal9u |
| Thm 2.4 first triple | `Erdos634.LaczTransport.thm24_first_any` | LaczFormalTransportCor |
| Thm 2.4 (all five), rational tile | `Erdos634.LaczL28.thm24_all_triples` | LaczFormalL28All |
| Thm 2.4 as printed | `Erdos634.LaczL35.thm24_printed` | LaczFormalL35Print |
| Beeson Thm 24 (range N(a0) < 0) | `Erdos634.LaczL28.ratsim_iso_beeson` | LaczFormalL28Beeson |
| Thm 2.5 first/fourth triple | `Erdos634.LaczL25.thm25_first` | LaczFormalL25Thm |
| Thm 2.5 (all six), rational tile | `Erdos634.LaczL34.thm25_all_triples` | LaczFormalL34Final |
| Thm 2.5 as printed | `Erdos634.LaczL35.thm25_printed` | LaczFormalL35Print |
| Thm 2.6 (restricted to alpha < pi/12) | `Erdos634.Laczkovich9x.thm26` | LaczFormal9x |
| Thm 3.1 (angle pi/3 at vertex 1) | `Erdos634.LaczThm33If.thm33_if_rtri_pi3` | LaczFormalThm33if3 |
| Thm 3.1 (angle 2pi/3 at vertex 2) | `Erdos634.LaczThm33If.thm33_if_rtri_2pi3` | LaczFormalThm33if1 |
| Thm 3.1 (general angle form, clause iii) | `Erdos634.LaczThm33If.thm33_if` | LaczFormalThm33if5 |
| Lemma 3.2 | `Erdos634.Laczkovich9.lemma32_dm140` | LaczFormal9a |
| Thm 3.3 | `Erdos634.Laczkovich9.dm140_thm33` | LaczFormal9c |
| Thm 3.4 | `Erdos634.Laczkovich9.dm140_thm34` | LaczFormal9d |
-/

#print axioms Erdos634.LaczL21.lemma21
#print axioms Erdos634.LaczL22.lemma22_i
#print axioms Erdos634.LaczL37.chart_image_trap
#print axioms Erdos634.LaczTrapChart.lemma22_ii_four
#print axioms Erdos634.LaczL22.trap_iii
#print axioms Erdos634.LaczTrapChart.lemma22_iii_four
#print axioms Erdos634.LaczL37.lemma22_iii_plane
#print axioms Erdos634.Laczkovich9u.thm23_printed
#print axioms Erdos634.LaczTransport.thm24_first_any
#print axioms Erdos634.LaczL28.thm24_all_triples
#print axioms Erdos634.LaczL35.thm24_printed
#print axioms Erdos634.LaczL28.ratsim_iso_beeson
#print axioms Erdos634.LaczL25.thm25_first
#print axioms Erdos634.LaczL34.thm25_all_triples
#print axioms Erdos634.LaczL35.thm25_printed
#print axioms Erdos634.Laczkovich9x.thm26
#print axioms Erdos634.LaczThm33If.thm33_if_rtri_pi3
#print axioms Erdos634.LaczThm33If.thm33_if_rtri_2pi3
#print axioms Erdos634.LaczThm33If.thm33_if
#print axioms Erdos634.Laczkovich9.lemma32_dm140
#print axioms Erdos634.Laczkovich9.dm140_thm33
#print axioms Erdos634.Laczkovich9.dm140_thm34
-- existing witnesses
#print axioms Erdos634.LaczTrapChart.wit_ii_four
#print axioms Erdos634.LaczTrapChart.wit_iii_four
#print axioms Erdos634.Laczkovich9u.wit_thm23_first
#print axioms Erdos634.LaczL36.wit24_printed
#print axioms Erdos634.LaczL36.wit25_printed
#print axioms Erdos634.Laczkovich9.thm31_witness_357
#print axioms Erdos634.Laczkovich9.lemma32_dm140_witness
#print axioms Erdos634.Laczkovich9.thm33_witness_m14
#print axioms Erdos634.Laczkovich9.thm34_witness
