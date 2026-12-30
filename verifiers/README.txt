Ancillary Verification Suite for:
"Three-Site Equality Rigidity and Mixed-Odd-Length Phase Transitions for
Ptolemaic Fractional Cycle Packings"
Author: Justin Bronder (Corabo Inc., San Jose, CA; bronder@corabo.com)
Repository: https://github.com/Aargau/ptolemaic-cycle-packings
License: Apache License 2.0 (see LICENSE-Apache-2.0.txt and NOTICE.txt)

Attribution Notice
------------------
Portions of `verify_ptolemaic_cycle_packings.py` (interval checkers adapted from
`049-wiele-siedem/sprawdz.py`, `016-dziewiec/sprawdz.py`, and
`047-wiele-nieparzyste/sprawdz.py`) and `verify_pentagon_13538_leaves.py` +
`pentagon_13538_certs_1.json`..`pentagon_13538_certs_7.json` (certificate trees and checkers adapted
from `027`, `031`, `034`, `036`, `043`, `060`, `064`, `077`, `079`) are adapted
under the Apache License, Version 2.0 from Przemysław Lepiarz's companion
archive `https://github.com/przemeqq/quantum-network` (release `v4.0`, Dec 2026).
See `NOTICE.txt` for full attribution and modification details.

Requirements
------------
- Python >= 3.10 (standard library only; zero third-party packages, zero floats).
- Zero-import Lean 4 formalization (`leanprover/lean4:v4.37.1`, 23 theorems over
  Init, 0 sorry, 0 native_decide) is archived in `lean/` at
  https://github.com/Aargau/ptolemaic-cycle-packings.

Files in anc/ (verifiers/)
--------------------------
- verify_ptolemaic_cycle_packings.py   : Main zero-floating-point Python verifier
  (`fractions.Fraction`, AST-enforced zero float literals / float calls across all
  modules) certifying:
    1. 8-class non-isomorphic edge-disjoint incompatible (C_5, C_7) enumeration
       and exact rational Farkas dual certificates (max kappa_P = 361/36);
    2. All 1,005 rational subintervals on L in [5, 15.05] plus L >= 15 (s <= 1/7)
       for mixed odd cycle lengths n_C >= 7, including `check_two_mid_interval`;
    3. Mixed-pentagon phase-transition witnesses: 4-site B_2 table exceedance
       Y(B_2) = 8*D + 4/676 at s = 1/26, two-regime exact value on B_2 + C_N
       (729/52 < 169/12 at N = 7), exhaustive 3-site defect >= 2 across all
       incompatible (C_5, C_5) pairs, and G_4 bounds 1225/68 = L_5(G_4) <=
       kappa_P(G_4) <= 649/36 < 289/16;
    4. Question 1 three-site equality rigidity across n >= 9 (301 intervals, min
       margin 27833650667/379631904900 > 0), n = 7 (600 outward-expanded intervals),
       and all 13,538 pentagon rigidity leaves across T >= 3*nu > 0;
    5. 9/9 planted mathematical falsehood mutation self-tests under `--selftest`.
- verify_pentagon_13538_leaves.py      : Pure-stdlib zero-float verifier executing
  all 13,538 pentagon certificate leaves (`027`: 108; `079`: 1,568 + `077`: 4,128
  polynomial checks; `031` t=9: 150; `043` t=9: 9,614; `060`: 608; `064`: 1,490).
- pentagon_13538_certs_1..7.json       : Seven JSON certificate shards (<3 MiB each) containing
  all 13,538 leaf trees plus precomputed exact rational active-basis Farkas dual
  equality-rigidity certificates for `060` and `064`.
- NOTICE.txt                           : Apache-2.0 attribution & modification notice.
- LICENSE-Apache-2.0.txt               : Full text of the Apache License, Version 2.0.

Reproduction Command (from parent of anc/ or verifiers/)
--------------------------------------------------------
python -I -B -S anc/verify_ptolemaic_cycle_packings.py --selftest
