-- Draft/AllLaczCoverage8.lean -- aggregator for blocker B6 (Laczkovich DCG 48 (2012), Lemma 3.8 irregular right-triangle case,
--   Theorem 3.6 case (pi/6,pi/6,2pi/3), isosceles right via Combinatorica 10 (1990) Thm 2 (L1990R.H_mem)):
--   2B6A core345 (generic printed core, equations (9)-(11))       2B6B quad_core (Q(sqrt5): 4/5, 3/5)
--   2B6C lem38_case45, lem38_case35                                2B6D/E cubic_sinInd (Q(cos 2pi/7), conjugate-norm), lem38_case47 (4/7)
--   2B6F Core38 instances 3pi/8, 3pi/10, 2pi/5, 2pi/7              2B6G assemble, assemble_pi3
--   2B6H sides_comb, area_rect, lem38_rect (Rect W H)              2B6I no_rect_pi6_pi6_2pi3 (Rect W H)
--   2B6J isosceles_rect                                            2B6K sim_pgram_h, normalize_h, lem38_pgram (pgramSet O u w)
--   2B6L lem38_isosceles_pgram, no_rect_pi6_pi6_2pi3_pgram         2B6M rectC (witness dissections)   2B6N witnesses
--   2B7A helpers (LegRat, fractions)  2B7B rect data + vertex eq m*alpha=s*pi/2   2B7C irregular case  2B7D regular case (Thm 2.1)
--   2B7E lem38_poly (isosceles / regular / irregular)   2B7F lemma38 (pgramSet, any orientation)   2B7G witnesses
-- NOT in All (memory).  NOTE, UNAUDITED.  Credit: Laczkovich (DCG 48 (2012); Combinatorica 10 (1990)), Beeson-Zhang.
import Erdos634.Draft.LaczFormal2B6A
import Erdos634.Draft.LaczFormal2B6B
import Erdos634.Draft.LaczFormal2B6C
import Erdos634.Draft.LaczFormal2B6D
import Erdos634.Draft.LaczFormal2B6E
import Erdos634.Draft.LaczFormal2B6F
import Erdos634.Draft.LaczFormal2B6G
import Erdos634.Draft.LaczFormal2B6H
import Erdos634.Draft.LaczFormal2B6I
import Erdos634.Draft.LaczFormal2B6J
import Erdos634.Draft.LaczFormal2B6K
import Erdos634.Draft.LaczFormal2B6L
import Erdos634.Draft.LaczFormal2B6M
import Erdos634.Draft.LaczFormal2B6N
import Erdos634.Draft.LaczFormal2B7A
import Erdos634.Draft.LaczFormal2B7B
import Erdos634.Draft.LaczFormal2B7C
import Erdos634.Draft.LaczFormal2B7D
import Erdos634.Draft.LaczFormal2B7E
import Erdos634.Draft.LaczFormal2B7F
import Erdos634.Draft.LaczFormal2B7G
