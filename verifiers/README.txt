Ancillary Verification Suite for:
"Three-Site Equality Rigidity and Mixed-Odd-Length Phase Transitions for
Ptolemaic Fractional Cycle Packings"
Author: Justin Bronder (Corabo Inc., San Jose, CA; bronder@corabo.com)
Repository: https://github.com/Aargau/ptolemaic-cycle-packings

Requirements
------------
- Python >= 3.10 (standard library only; zero third-party packages, zero floats).
- Zero-import Lean 4 formalization (`leanprover/lean4:v4.37.1`, 19 theorems over
  Init, 0 sorry, 0 native_decide) is archived in `lean/` at
  https://github.com/Aargau/ptolemaic-cycle-packings.

Files in anc/
-------------
- verify_ptolemaic_cycle_packings.py : Standalone zero-floating-point Python
  verifier (`fractions.Fraction`, AST-enforced zero float literals / float calls)
  certifying:
    1. 8-class non-isomorphic edge-disjoint incompatible (C_5, C_7) enumeration
       and exact rational Farkas dual certificates (max kappa_P = 361/36);
    2. All 1,005 rational subintervals on L in [5, 15.05] plus L >= 15 (s <= 1/7)
       for mixed odd cycle lengths n_C >= 7, including the two-interior-Q local
       configuration (`check_two_mid_interval`);
    3. Mixed-pentagon phase-transition witnesses B_2 + C_7 (729/52 < 169/12) and
       B_2 + (C_5 u C_7) (1225/68 < 289/16), plus the admissible 4-site extension
       {A, B, S, X};
    4. Question 1 three-site equality rigidity across n >= 9 (301 intervals, min
       margin 27833650667/379631904900 > 0), n = 7 (600 outward-expanded intervals),
       and n = 5 across T >= 3*nu (108 + 1,568 + 11,862 = 13,538 exact rational
       leaf checks / active-basis Farkas dual certificates);
    5. 8/8 planted mathematical falsehood mutation self-tests under `--selftest`.

Reproduction Command (from parent of anc/ or verifiers/)
--------------------------------------------------------
python -I -B -S anc/verify_ptolemaic_cycle_packings.py --selftest
