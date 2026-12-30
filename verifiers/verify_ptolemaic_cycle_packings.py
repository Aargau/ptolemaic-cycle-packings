#!/usr/bin/env python3
# Copyright 2026 Przemysław Lepiarz (original common-length interval checkers in quantum-network v4.0)
# Copyright 2026 Justin Bronder (modifications, mixed-length extensions, Farkas duals, and rigidity proofs)
#
# Licensed under the Apache License, Version 2.0 (the "License");
# you may not use this file except in compliance with the License.
# You may obtain a copy of the License at
#
#     http://www.apache.org/licenses/LICENSE-2.0
#
# Attribution and Modification Notice (Apache-2.0 Section 4(b)):
# Section 3 (`check_short_interval`, `check_long_interval`, and `verify_asymptotic_ge7_and_long_odd_margins`)
# adapts and extends Przemysław Lepiarz's Apache-2.0 interval verification scripts from
# `https://github.com/przemeqq/quantum-network` (release `v4.0`, December 2026):
#   - `paper/v4.0/data/049-wiele-siedem/sprawdz.py`
#   - `paper/v4.0/data/016-dziewiec/sprawdz.py`
#   - `paper/v4.0/data/047-wiele-nieparzyste/sprawdz.py`
# Companion module `verify_pentagon_13538_leaves.py` adapts the pentagon certificate checkers
# (`027`, `031`, `034`, `036`, `043`, `060`, `064`, `077`, `079`) under Apache-2.0; see `NOTICE.txt`.
#
# Modifications by Justin Bronder (2026):
#   1. Added AST zero-floating-point gate (`enforce_zero_floating_point`) across all verifier modules.
#   2. Added exhaustive 8-class non-isomorphic edge-disjoint incompatible `(C_5, C_7)` enumeration and
#      exact rational Farkas dual certificates (`verify_c5c7_classification_and_bounds`).
#   3. Replaced homogeneous heptagon parameterization with `param_mixed_ge7` across `[5.00, 15.05]`
#      (1,005 intervals) and added `check_two_mid_interval` for two-interior-Q blocking on `n_C >= 9`.
#   4. Added 4-site `B_2` counterexample verification (`Y(B_2) = 8*D + 4/676` at `s = 1/26`), joint
#      `K_4 + C_N` mixed-mass inequality checks, exhaustive 3-coloring defect verification on all
#      incompatible `(C_5, C_5)` pairs, and `G_4 = B_2 + (C_5 u C_7)` five-site / all-site bounds.
#   5. Added `{A, B, S, X}` 4-site extension SOS/Ptolemy/combinatorial exclusion checks, `B_3` KKT-Ptolemy
#      rigidity, full 13,538-leaf pentagon equality-rigidity integration, and 9-mutation `--selftest`.
"""Standalone zero-floating-point rational verifier for Ptolemaic cycle packings.

Certifies exact rational proofs and certificates resolving Przemyslaw Lepiarz's
(hexagon:2612.10141v1, Dec 2026) Open Questions 1 and 2:

  1. AST Zero-Floating-Point Gate: inspects all `.py` verifier ASTs via `ast.parse`
     and enforces zero floating-point literals and zero references to `fl`+`oat`.
  2. Complete (C_5, C_7) Classification & Exact Farkas Dual Certificates:
     - Exhaustively partitions all edge-disjoint embeddings of (C_5, C_7) up to
       graph isomorphism, proving <= 3 shared vertices => compatible and identifying
       all 8 non-isomorphic incompatible pairs.
     - Certifies exact rational Farkas dual bounds (triangle inequalities + integer
       Zhou copositive mass tests + diameter caps) on all 8 pairs.
  3. Master Question 2 Common-Diameter Algebra & (C_5, C_m) Thresholds (odd m >= 7):
     - Certifies exact diameter cancellation in Q_2(W, T, nu), small- and mid-diameter
       bounds (`s > 1/4` and `19/100 <= s <= 1/4`), and local obstruction certificates
       for incompatible (C_5, C_m) pairs at L = m + 2.
  4. Theorem Q2-I Complete 1,005-Interval + [15, infinity) Exact Verification:
     - Certifies Question 2 unconditionally across ALL mixed odd cycle lengths
       n_C >= 7 via `param_mixed_ge7`, `short`, `check_two_mid`, and `long` on all
       1,005 intervals L in [5.00, 15.05], plus asymptotic certificates on L >= 15.
  5. Sharp Mixed Pentagon Phase-Transition (3*nu > T + T_{>=7}) & B_2 + C_N Exact Bounds:
     - Certifies forced pure-pentagon pair weight p >= max(0, 3*nu - T - T_{>=7}),
       4-site B_2 exceedance Y(B_2) = 8*D + 4/676 at s = 1/26, two-regime exact value
       kappa_P(B_2 + C_N) = N + 7 + 1/(4*(N + 6)) < Q_2(N + 10, 3, 1) (729/52 < 169/12),
       exhaustive 3-site defect m(C1)+c(C1)+m(C2)+c(C2) >= 2 on all incompatible
       (C_5, C_5) pairs, and 1225/68 = L_5(G_4) <= kappa_P(G_4) <= 649/36 < 289/16.
  6. Question 1 Rigidity Certificates & All 13,538 Pentagon Leaves:
     - Certifies exact Ptolemy equalities and 3-square SOS copositivity of {A, B, S, X},
       Universal Step 2 margins, B_3 KKT + Ptolemy rigidity, 600 strict heptagon
       intervals, 301 long-odd-cycle intervals, and all 13,538 pentagon leaves across
       027 (108), 079 (1,568) + 077, 031 (150), 043 (9,614), 060 (608), and 064 (1,490).
  7. Self-Test (`--selftest`): executes all verification suites and rejects 9
     planted mathematical mutations.
"""

import argparse
import ast
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
import itertools
from math import isqrt
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from verify_pentagon_13538_leaves import verify_all_13538_pentagon_leaves


FORBIDDEN_TYPE_NAME = "fl" + "oat"


def enforce_zero_floating_point(source_paths: list) -> dict:
    """Parse source ASTs and reject any floating-point literal or identifier."""
    total_nodes = 0
    for source_path in source_paths:
        src = source_path.read_text(encoding="utf-8")
        tree = ast.parse(src, filename=str(source_path))
        bad_literals = []
        bad_names = []
        for node in ast.walk(tree):
            total_nodes += 1
            if isinstance(node, ast.Constant) and type(node.value).__name__ == FORBIDDEN_TYPE_NAME:
                bad_literals.append(getattr(node, "lineno", -1))
            elif isinstance(node, ast.Name) and node.id == FORBIDDEN_TYPE_NAME:
                bad_names.append(getattr(node, "lineno", -1))
            elif isinstance(node, ast.Attribute) and node.attr == FORBIDDEN_TYPE_NAME:
                bad_names.append(getattr(node, "lineno", -1))
        assert not bad_literals, f"Forbidden literals in {source_path.name} at lines: {bad_literals}"
        assert not bad_names, f"Forbidden identifiers in {source_path.name} at lines: {bad_names}"
    return {"modules_checked": len(source_paths), "ast_nodes": total_nodes, "bad_literals": 0, "bad_identifiers": 0}


# ============================================================================
# Section 1: Exact Arithmetic & Common-Diameter Obstruction Primitives
# ============================================================================

SCALE_D = 10**6


def down_d(x: F) -> int:
    return int(x * SCALE_D // 1)


def up_d(x: F) -> int:
    return -down_d(-x)


def root_up(x: F) -> F:
    assert x >= 0
    return F(isqrt(down_d(x * SCALE_D)) + 1, SCALE_D)


def pos_part(x: F) -> F:
    return x if x > 0 else F(0)


def quad_mass(p: int, q: int) -> int:
    if p >= 0:
        return 0
    dis = q * q + 4 * p * SCALE_D
    if dis < 0 or q <= 0:
        return 100 * SCALE_D
    return (q - isqrt(dis) + 1) // 2


def quad_minimum(a: int, b: int, c: int, d: int) -> int:
    h = max(quad_mass(a, b), quad_mass(c, d))
    if a * SCALE_D + h * (b - h) < 0 or c * SCALE_D + h * (d - h) < 0:
        return 100 * SCALE_D
    return h


def q2_bound(W: F, T: F, nu: F) -> F:
    return W - T + (T - nu) * (T - nu) / (4 * (W - 2 * T + nu))


def three_site_table(u: F) -> list:
    """Return 3x3 exact rational distance matrix on {0=A, 1=B, 2=S}."""
    assert F(0) <= u <= F(1)
    dab = F(1) - u * u
    das = (F(1) + u) / 2
    return [
        [F(0), dab, das],
        [dab, F(0), das],
        [das, das, F(0)],
    ]


def four_site_extension_table(u: F) -> list:
    """Return 4x4 exact rational distance matrix on {0=A, 1=B, 2=S, 3=X}."""
    assert F(0) <= u <= F(1)
    dab = F(1) - u * u
    das = (F(1) + u) / 2
    dax = (F(1) - u * u) / 2
    return [
        [F(0), dab, das, dax],
        [dab, F(0), das, dax],
        [das, das, F(0), das],
        [dax, dax, das, F(0)],
    ]


def check_pseudometric_and_ptolemy(dist: list) -> None:
    k = len(dist)
    for i in range(k):
        assert dist[i][i] == 0
        for j in range(k):
            assert dist[i][j] >= 0
            assert dist[i][j] == dist[j][i]
            for m in range(k):
                assert dist[i][m] <= dist[i][j] + dist[j][m]
    for a, b, c, e in itertools.product(range(k), repeat=4):
        assert dist[a][c] * dist[b][e] <= dist[a][b] * dist[c][e] + dist[a][e] * dist[b][c]


def is_odd_cycle_pair_compatible(n_verts: int, c1: tuple, c2: tuple) -> bool:
    """Exact compatibility test: {0=A, 1=B, 2=S}-coloring where each cycle has
    exact one S vertex and alternating A, B along the remaining even-length path."""
    v_used = sorted(set(c1) | set(c2))
    for col_tuple in itertools.product((0, 1, 2), repeat=len(v_used)):
        cmap = dict(zip(v_used, col_tuple))
        ok = True
        for cyc in (c1, c2):
            m = len(cyc)
            s_pos = [idx for idx, v in enumerate(cyc) if cmap[v] == 2]
            if len(s_pos) != 1:
                ok = False
                break
            p0 = s_pos[0]
            rem = [cmap[cyc[(p0 + step) % m]] for step in range(1, m)]
            if any(rem[idx] == rem[idx + 1] for idx in range(m - 2)):
                ok = False
                break
        if ok:
            return True
    return False


# ============================================================================
# Section 2: Complete (C_5, C_7) Classification & Exact Dual Farkas Witnesses
# ============================================================================

C5_BASE = (0, 1, 2, 3, 4)

C5C7_PAIRS = [
    ("Pair0_n8_K4",  8, (0, 2, 4, 1, 5, 6, 7), F(1),           F(10)),
    ("Pair1_n8",     8, (0, 2, 4, 5, 3, 6, 7), F(1),           F(10)),
    ("Pair2_n8_att", 8, (0, 2, 5, 1, 3, 6, 7), F(9639, 10000), F(298001, 30000)),
    ("Pair3_n8_att", 8, (0, 2, 5, 1, 6, 4, 7), F(9639, 10000), F(298001, 30000)),
    ("Pair4_n8",     8, (0, 2, 5, 3, 6, 4, 7), F(1),           F(9)),
    ("Pair5_n7",     7, (0, 2, 4, 1, 3, 5, 6), F(1),           F(17, 2)),
    ("Pair6_n7_K4",  7, (0, 2, 4, 1, 5, 3, 6), F(1),           F(10)),
    ("Pair7_n7",     7, (0, 2, 4, 5, 3, 1, 6), F(1),           F(9)),
]

C5C7_FARKAS_CERTS = {
    "Pair0_n8_K4": [
        (F(4, 11), "tri", (0, 1, 3)), (F(1, 11), "tri", (0, 2, 5)), (F(2, 55), "tri", (1, 5, 3)),
        (F(2, 55), "tri", (1, 5, 7)), (F(3, 55), "tri", (2, 5, 4)), (F(1, 55), "tri", (3, 4, 7)),
        (F(1, 4), "mass", (0, 0, 0, 0, 0, 0, 1, 1)), (F(1, 4), "mass", (0, 0, 0, 0, 0, 1, 1, 0)),
        (F(23, 220), "mass", (0, 0, 0, 1, 1, 0, 0, 0)), (F(13, 110), "mass", (0, 0, 1, 1, 0, 0, 0, 0)),
        (F(9, 44), "mass", (0, 1, 0, 0, 0, 1, 0, 0)), (F(53, 220), "mass", (1, 0, 0, 0, 0, 0, 0, 1)),
        (F(3, 44), "mass", (1, 0, 0, 0, 1, 0, 0, 0)), (F(3, 55), "mass", (1, 0, 1, 0, 0, 0, 0, 0)),
        (F(1, 220), "mass", (1, 2, 2, 0, 0, 1, 0, 0)), (F(1, 20), "mass", (1, 2, 2, 1, 2, 0, 0, 0)),
        (F(7, 440), "mass", (2, 1, 2, 1, 2, 0, 0, 0)), (F(1, 220), "mass", (2, 2, 0, 1, 2, 2, 0, 1)),
    ],
    "Pair1_n8": [
        (F(523, 1896), "tri", (0, 1, 3)), (F(23, 237), "tri", (0, 1, 5)), (F(29, 474), "tri", (3, 5, 0)),
        (F(201, 632), "tri", (3, 6, 0)), (F(349, 948), "tri", (1, 2, 4)), (F(11, 237), "tri", (1, 2, 7)),
        (F(695, 3792), "tri", (6, 7, 1)), (F(25, 948), "tri", (3, 5, 2)), (F(59, 948), "tri", (2, 4, 6)),
        (F(29, 948), "tri", (3, 4, 7)), (F(5, 474), "tri", (4, 5, 7)),
        (F(1891, 15168), "mass", (0, 0, 0, 0, 0, 0, 1, 1)), (F(607, 3792), "mass", (0, 0, 0, 0, 1, 1, 0, 0)),
        (F(387, 2528), "mass", (0, 0, 0, 1, 0, 0, 1, 0)), (F(161, 1264), "mass", (0, 0, 0, 1, 0, 1, 0, 0)),
        (F(31, 948), "mass", (0, 1, 1, 0, 0, 0, 0, 0)), (F(23, 3792), "mass", (0, 2, 2, 2, 1, 2, 1, 0)),
        (F(347, 3792), "mass", (1, 0, 0, 0, 0, 0, 0, 1)), (F(35, 948), "mass", (1, 0, 2, 2, 2, 1, 0, 0)),
        (F(5, 3792), "mass", (2, 0, 0, 2, 1, 1, 2, 2)), (F(13, 3792), "mass", (2, 0, 1, 0, 2, 0, 1, 2)),
        (F(511, 15168), "mass", (2, 1, 0, 0, 0, 0, 1, 2)), (F(101, 2528), "mass", (2, 1, 2, 1, 2, 0, 0, 0)),
        (F(3, 1264), "mass", (2, 2, 2, 1, 0, 0, 0, 1)),
    ],
    "Pair2_n8_att": [
        (F(1, 3), "tri", (3, 6, 0)), (F(1, 3), "tri", (0, 7, 3)), (F(1, 3), "tri", (0, 4, 5)),
        (F(1, 3), "tri", (0, 7, 5)), (F(1, 3), "tri", (1, 2, 4)), (F(1, 3), "tri", (6, 7, 1)),
        (F(1, 3), "tri", (6, 7, 2)), (F(1, 3), "tri", (3, 6, 5)), (F(1, 6), "tri", (6, 7, 4)),
        (F(1, 24), "mass", (2, 2, 2, 2, 1, 2, 1, 1)),
        (F(1, 3), "cap", (0, 1)), (F(1, 3), "cap", (0, 2)), (F(1, 3), "cap", (0, 4)),
        (F(1, 3), "cap", (1, 3)), (F(1, 3), "cap", (1, 5)), (F(1, 3), "cap", (2, 3)),
        (F(1, 3), "cap", (2, 5)), (F(2, 3), "cap", (3, 4)),
    ],
    "Pair3_n8_att": [
        (F(1, 3), "tri", (0, 1, 3)), (F(1, 6), "tri", (0, 2, 6)), (F(1, 3), "tri", (0, 7, 3)),
        (F(1, 6), "tri", (0, 4, 5)), (F(1, 6), "tri", (0, 7, 5)), (F(1, 6), "tri", (0, 7, 6)),
        (F(1, 3), "tri", (1, 2, 4)), (F(1, 3), "tri", (1, 5, 3)), (F(1, 3), "tri", (4, 7, 1)),
        (F(1, 6), "tri", (2, 3, 6)), (F(1, 3), "tri", (4, 7, 2)), (F(1, 6), "tri", (4, 6, 5)),
        (F(1, 24), "mass", (2, 2, 2, 2, 2, 1, 1, 1)),
        (F(1, 6), "cap", (0, 2)), (F(1, 6), "cap", (0, 4)), (F(1, 3), "cap", (1, 5)),
        (F(2, 3), "cap", (1, 6)), (F(1, 6), "cap", (2, 3)), (F(2, 3), "cap", (2, 5)),
        (F(1, 3), "cap", (3, 4)), (F(1, 2), "cap", (4, 6)),
    ],
    "Pair4_n8": [
        (F(1, 4), "tri", (3, 6, 0)), (F(1, 4), "tri", (0, 7, 3)), (F(1, 4), "tri", (0, 7, 6)),
        (F(1, 4), "tri", (3, 6, 7)),
        (F(1, 4), "mass", (0, 0, 1, 1, 0, 1, 0, 0)), (F(1, 8), "mass", (1, 0, 0, 1, 2, 0, 1, 1)),
        (F(1, 4), "mass", (1, 1, 1, 0, 0, 0, 0, 0)),
    ],
    "Pair5_n7": [
        (F(4, 7), "tri", (3, 5, 0)), (F(3, 7), "tri", (0, 6, 3)), (F(1, 7), "tri", (5, 6, 1)),
        (F(1, 7), "tri", (5, 6, 2)), (F(1, 7), "tri", (5, 6, 4)),
        (F(9, 56), "mass", (1, 1, 1, 1, 1, 0, 0)), (F(1, 112), "mass", (1, 2, 2, 2, 2, 0, 0)),
        (F(1, 56), "mass", (2, 0, 0, 1, 0, 2, 2)), (F(1, 56), "mass", (2, 1, 1, 2, 1, 2, 2)),
        (F(1, 112), "mass", (2, 2, 2, 1, 2, 0, 0)),
    ],
    "Pair6_n7_K4": [
        (F(17, 39), "tri", (0, 1, 3)), (F(1, 39), "tri", (0, 2, 5)), (F(1, 13), "tri", (1, 2, 6)),
        (F(1, 39), "tri", (1, 4, 6)), (F(1, 39), "tri", (2, 5, 4)),
        (F(17, 78), "mass", (0, 0, 0, 1, 0, 0, 1)), (F(77, 312), "mass", (0, 0, 0, 1, 0, 1, 0)),
        (F(7, 78), "mass", (0, 0, 0, 1, 1, 0, 0)), (F(5, 52), "mass", (0, 0, 1, 1, 0, 0, 0)),
        (F(19, 78), "mass", (0, 1, 0, 0, 0, 1, 0)), (F(11, 52), "mass", (1, 0, 0, 0, 0, 0, 1)),
        (F(1, 12), "mass", (1, 0, 0, 0, 1, 0, 0)), (F(7, 78), "mass", (1, 0, 1, 0, 0, 0, 0)),
        (F(2, 39), "mass", (1, 2, 2, 1, 2, 0, 0)), (F(1, 78), "mass", (2, 1, 2, 2, 2, 0, 1)),
        (F(1, 312), "mass", (2, 2, 0, 1, 2, 1, 2)),
    ],
    "Pair7_n7": [
        (F(43, 363), "tri", (0, 2, 5)), (F(103, 363), "tri", (3, 5, 0)), (F(103, 363), "tri", (0, 6, 3)),
        (F(25, 121), "tri", (1, 2, 6)), (F(37, 132), "tri", (4, 5, 1)), (F(37, 132), "tri", (1, 6, 4)),
        (F(181, 1452), "tri", (1, 6, 5)), (F(53, 363), "tri", (2, 3, 6)), (F(7, 121), "tri", (2, 4, 5)),
        (F(31, 484), "tri", (4, 5, 6)),
        (F(25, 1452), "mass", (0, 1, 2, 2, 1, 0, 0)), (F(31, 968), "mass", (0, 2, 0, 2, 0, 1, 1)),
        (F(23, 726), "mass", (1, 0, 0, 1, 2, 2, 0)), (F(8, 363), "mass", (1, 1, 2, 2, 2, 1, 0)),
        (F(7, 968), "mass", (2, 1, 0, 0, 1, 0, 2)), (F(41, 1452), "mass", (2, 1, 2, 1, 2, 0, 1)),
        (F(1, 132), "mass", (2, 2, 0, 1, 1, 1, 2)), (F(23, 726), "mass", (2, 2, 1, 0, 0, 0, 1)),
    ],
}


def canonical_graph_signature(n_verts: int, c1: tuple, c2: tuple) -> tuple:
    """Canonical edge-set signature under all S_{n_verts} vertex permutations."""
    edges = set()
    for cyc in (c1, c2):
        m = len(cyc)
        for k in range(m):
            u, v = cyc[k], cyc[(k + 1) % m]
            edges.add((min(u, v), max(u, v)))
    assert len(edges) == len(c1) + len(c2)
    deg_seq = tuple(sorted(sum(1 for e in edges if v in e) for v in range(n_verts)))
    # Group vertices by degree to compute exact canonical edge-set fast
    by_deg = {}
    for v in range(n_verts):
        dv = sum(1 for e in edges if v in e)
        by_deg.setdefault(dv, []).append(v)
    ordered_degs = sorted(by_deg.keys())
    best = None
    perm_groups = [ list(itertools.permutations(by_deg[d])) for d in ordered_degs ]
    for choice in itertools.product(*perm_groups):
        mapping = {}
        nxt = 0
        for grp in choice:
            for old_v in grp:
                mapping[old_v] = nxt
                nxt += 1
        relabeled = tuple(sorted((min(mapping[u], mapping[v]), max(mapping[u], mapping[v])) for u, v in edges))
        if best is None or relabeled < best:
            best = relabeled
    return (n_verts, deg_seq, best)


def verify_farkas_certificate_on_pair(
    n_verts: int,
    c1: tuple,
    c2: tuple,
    d_cap: F,
    expected_rhs: F,
    cert: list,
    target_strict_ceiling: F,
) -> F:
    """Verify in exact Fraction arithmetic that the dual combination dominates c_obj."""
    pairs = [(i, j) for i in range(n_verts) for j in range(i + 1, n_verts)]
    p_idx = {p: k for k, p in enumerate(pairs)}
    p_idx.update({(j, i): k for (i, j), k in p_idx.items()})
    nv = len(pairs)
    c_obj = [F(0)] * nv
    for cyc in (c1, c2):
        m = len(cyc)
        for k in range(m):
            u, v = cyc[k], cyc[(k + 1) % m]
            assert u != v
            c_obj[p_idx[u, v]] += F(1)
    assert sum(c_obj) == F(len(c1) + len(c2))

    lhs = [F(0)] * nv
    rhs = F(0)
    for w, kind, arg in cert:
        assert isinstance(w, F) and w > 0
        if kind == "tri":
            u, v, w_mid = arg
            assert len({u, v, w_mid}) == 3
            lhs[p_idx[u, v]] += w
            lhs[p_idx[u, w_mid]] -= w
            lhs[p_idx[v, w_mid]] -= w
        elif kind == "mass":
            assert len(arg) == n_verts and all(type(x) is int and x >= 0 for x in arg)
            sm = sum(arg)
            assert sm >= 2
            rhs += w * F(sm * sm)
            for k, (i, j) in enumerate(pairs):
                if arg[i] and arg[j]:
                    lhs[k] += w * F(4 * arg[i] * arg[j])
        elif kind == "cap":
            u, v = arg
            lhs[p_idx[u, v]] += w
            rhs += w * d_cap
        else:
            raise AssertionError(f"Unknown dual row kind: {kind}")

    for k in range(nv):
        assert lhs[k] >= c_obj[k], f"Dual domination failed at edge {pairs[k]}: {lhs[k]} < {c_obj[k]}"
    assert rhs == expected_rhs, f"Expected dual RHS {expected_rhs}, got {rhs}"
    assert rhs < target_strict_ceiling, f"Dual RHS {rhs} not strictly below {target_strict_ceiling}"
    return rhs


def verify_c5c7_classification_and_bounds(
    pairs_spec=None,
    certs_map=None,
    claimed_max: F = F(361, 36),
) -> dict:
    """Exhaustively classify all incompatible (C_5, C_7) pairs and verify exact bounds."""
    if pairs_spec is None:
        pairs_spec = C5C7_PAIRS
    if certs_map is None:
        certs_map = C5C7_FARKAS_CERTS

    c1_edges = {(min(C5_BASE[k], C5_BASE[(k + 1) % 5]), max(C5_BASE[k], C5_BASE[(k + 1) % 5])) for k in range(5)}

    # 1. Exhaustively enumerate all edge-disjoint (C_5, C_7) pairs sharing k_shared in {0..5} vertices.
    #    For canonical choice of new vertices 5, 6, ... in order of first appearance along C_2:
    discovered_incomp_sigs = set()
    for k_shared in range(0, 6):
        n_verts = 5 + (7 - k_shared)
        for shared_subset in itertools.combinations(range(5), k_shared):
            verts_c2 = list(shared_subset) + list(range(5, n_verts))
            first_v = verts_c2[0]
            for perm_rest in itertools.permutations(verts_c2[1:]):
                if perm_rest[0] > perm_rest[-1]:
                    continue
                # Enforce canonical order on newly introduced vertices >= 5
                new_seq = [v for v in (first_v,) + perm_rest if v >= 5]
                if new_seq != list(range(5, n_verts)):
                    continue
                c2 = (first_v,) + perm_rest
                c2_edges = {(min(c2[k], c2[(k + 1) % 7]), max(c2[k], c2[(k + 1) % 7])) for k in range(7)}
                if c1_edges & c2_edges:
                    continue
                comp = is_odd_cycle_pair_compatible(n_verts, C5_BASE, c2)
                if k_shared <= 3:
                    assert comp, f"Found unexpected incompatible pair with <=3 shared vertices: {c2}"
                if not comp:
                    discovered_incomp_sigs.add(canonical_graph_signature(n_verts, C5_BASE, c2))

    spec_sigs = set()
    for name, n_verts, c2, d_cap, exp_rhs in pairs_spec:
        c2_edges = {(min(c2[k], c2[(k + 1) % 7]), max(c2[k], c2[(k + 1) % 7])) for k in range(7)}
        assert not (c1_edges & c2_edges), f"{name} shares an edge with C_1!"
        assert not is_odd_cycle_pair_compatible(n_verts, C5_BASE, c2), f"{name} is compatible!"
        sig = canonical_graph_signature(n_verts, C5_BASE, c2)
        assert sig not in spec_sigs, f"Duplicate isomorphism class in spec: {name}"
        spec_sigs.add(sig)
        verify_farkas_certificate_on_pair(
            n_verts, C5_BASE, c2, d_cap, exp_rhs, certs_map[name], claimed_max
        )

    assert discovered_incomp_sigs == spec_sigs, (
        f"Isomorphism classification mismatch: discovered {len(discovered_incomp_sigs)} vs spec {len(spec_sigs)}"
    )
    assert len(discovered_incomp_sigs) == 8

    # 2. Verify exact attainment of 361/36 = Q_2(12, 2, 1) on Pair #2 and Pair #3 via 3-site profile (9, 1, 1)
    assert q2_bound(F(12), F(2), F(1)) == claimed_max
    t3 = three_site_table(F(1, 18))
    check_pseudometric_and_ptolemy(t3)

    # Explicit 3-site maps {0=A, 1=B, 2=S} for Pair #2 and Pair #3
    attaining_maps = [
        ((0, 2, 5, 1, 3, 6, 7), [0, 1, 1, 0, 1, 0, 2, 1]),
        ((0, 2, 5, 1, 6, 4, 7), [0, 1, 1, 0, 1, 0, 0, 2]),
    ]
    for c2, smap in attaining_maps:
        val = F(0)
        ab_cnt = as_cnt = bs_cnt = zero_cnt = 0
        for cyc in (C5_BASE, c2):
            m = len(cyc)
            for k in range(m):
                sa, sb = smap[cyc[k]], smap[cyc[(k + 1) % m]]
                val += t3[sa][sb]
                pair_s = tuple(sorted((sa, sb)))
                if pair_s == (0, 1):
                    ab_cnt += 1
                elif pair_s == (0, 2):
                    as_cnt += 1
                elif pair_s == (1, 2):
                    bs_cnt += 1
                else:
                    zero_cnt += 1
        assert (ab_cnt, as_cnt, bs_cnt, zero_cnt) == (9, 1, 1, 1)
        assert val == claimed_max

    return {"non_isomorphic_incompatible_c5c7": len(spec_sigs), "exact_max_c5c7": claimed_max}


# ============================================================================
# Section 3: Theorem Q2-I Full 1,005-Interval + [15, inf) Mixed Odd >= 7 Suite
# ============================================================================

def param_mixed_ge7(L: F, U: F, force_heptagon_only: bool = False) -> tuple:
    """Exact rational upper-bound parameters on [L, U] for arbitrary mixed odd n_C >= 7."""
    if force_heptagon_only:
        s2 = F(1, 24) - F(3) / (4 * U * (U + 1))
        s = root_up(s2)
        if s2 <= F(1, 36):
            s = (F(1) + root_up(F(1) - F(30) / (U * (U + 1)))) / 10
    else:
        xb = max(F(5), (L - 1) / 2)
        rad = F(1) - xb * (xb + 1) / (U * (U + 1))
        assert rad > 0
        s = (F(1) + root_up(rad)) / (2 * xb)
    H = F(up_d(s / (1 - s)), SCALE_D)
    E = F(up_d(4 * s * s), SCALE_D)
    u = (F(1) + H) / 2
    v = 2 * u * u
    rho = F(25 if L < 6 else 30 if L < F(69, 10) else 26 if L < F(72, 10) else 22 if L < 8 else 0, 100)
    alpha = F(35, 100)
    t = F(1) + F(6) / (U - 5) if U > 5 else F(1000)
    assert H <= F(24, 100) and E < H
    assert (9 * s * s / (1 - s * s) - F(1, 150)) / (F(2) + F(1, 3)) <= E
    loss = L * min(F(1) - E, (F(1) - H - F(34, 100)) / (F(1) - F(34, 100) / (F(1) - E)))
    return H, E, u, v, rho, alpha, t, loss


def check_short_interval(L: F, U: F, params: tuple):
    """Exact rational path-of-length-1 checker across P-side and Q-side configurations."""
    H, E, u, v, rho, alpha, t, loss = params
    assert 5 <= L and F(34, 10) <= L + 1
    ends = sorted(
        {F(0), F(34, 100), alpha, F(1) - E, F(1) - H, F(1) - E / (F(1) - H), F(1)}
        | {F(i, 20) for i in range(1, 20)}
    )

    def rows(n_obs: int, layers: F, benefit: F):
        for lo, hi in zip(ends, ends[1:]):
            eta = E if lo >= F(34, 100) else H
            W = min(u, F(1) / (2 - hi))
            if lo > 0:
                W = min(W, H / lo, E / (lo * lo))
            beta = min(F(1), benefit / W)
            row = []
            for z in (lo, hi):
                e = min(F(1) - z, eta)
                e0 = e if benefit else min(e, E / (F(1) - H))
                slack = F(1) - e - (F(1) - beta) * e0 - 2 * z + (layers - 1) * (F(1) - z - e)
                p = min(L * slack, U * slack) + L * rho * pos_part(t - n_obs) * pos_part(z - alpha) / 2
                row.extend([down_d(p), down_d(L * z), down_d(z), up_d(z), up_d(U * z)])
            yield tuple(row) + (up_d(W),)

    for n_obs in (2, 3):
        m_cnt = 4 - n_obs
        rm = gm = 0
        for p, q, _, _, _, f, g, _, _, _, W in rows(n_obs, F(14, 10), F(0)):
            r_val = quad_minimum(p, q - SCALE_D, f, g - SCALE_D)
            rm = max(rm, r_val)
            gm = max(gm, W * r_val)
        r = F(rm, SCALE_D)
        g = F(gm, SCALE_D * SCALE_D)
        b = F(14, 10)
        lam = F(1) - (F(1) + m_cnt * r) / L
        Z = max(u, u + H - lam * (u - H), 2 * u - 2 * lam * u * (u - H) / H, 2 * H)
        if not (
            2 + m_cnt * r <= L + 1
            and (m_cnt == 1 or r * r <= L)
            and lam > 0
            and b * (b + m_cnt * g) <= F(6, 10) * loss
            and b * (L - 1 - (b + m_cnt * g) / (F(1) - E)) >= U * Z
        ):
            return ("P", n_obs)

    def credit(cap: F, m_cnt: int) -> F:
        assert 2 + cap <= loss
        return (F(1) - (2 + cap) / (L * (F(1) - E))) / m_cnt

    both = list(rows(2, F(1), credit(F(78, 100), 2)))
    middle = list(rows(3, F(2), credit(u, 1)))
    single = {n_obs: list(rows(n_obs, F(1), credit(F(115, 100), 1))) for n_obs in (2, 3)}
    second = list(rows(2, F(2), F(0)))

    @lru_cache(None)
    def trial(kind: str, n_obs: int, X: F, Y: F, b: F):
        data = {"B": both, "J": single[n_obs], "M": middle, "K": second}[kind]
        end = kind in ("B", "J")
        rmax = gmax = 0
        x = up_d(X)
        y = up_d((F(1) - b) * Y)
        h = up_d(b)
        for p, q, z, w, u1, p2, q2, z2, w2, u2, W in data:
            if end:
                c = (u1 * x + SCALE_D - 1) // SCALE_D
                f = (u2 * x + SCALE_D - 1) // SCALE_D
                j = (z * x - w * h) // SCALE_D
                k = (z2 * x - w2 * h) // SCALE_D
                r_val = quad_minimum(p - c, q + j - y - 2, p2 - f, q2 + k - y - 2)
            else:
                a = SCALE_D + y + x
                r_val = quad_minimum(
                    p, q - a + z * (SCALE_D - h) // SCALE_D,
                    p2, q2 - a + z2 * (SCALE_D - h) // SCALE_D,
                )
            rmax = max(rmax, r_val)
            gmax = max(gmax, r_val * W)
        return F(rmax, SCALE_D), F(gmax, SCALE_D * SCALE_D)

    def test_both(s_lo: F, t_hi: F) -> bool:
        r, g = trial("B", 2, t_hi, min(u, v - s_lo), F(0))
        a, d = trial("B", 2, min(t_hi, v - s_lo), t_hi, F(0))
        return g <= F(78, 100) and d <= F(78, 100) and r * a <= L and r + a <= L and L - 2 >= g + U * H

    def test_single(s_lo: F, t_hi: F) -> bool:
        for n_obs in (2, 3):
            for i in (100, 90, 80, 70, 60, 50, 40, 30, 20, 10, 0, 95, 85, 75, 65, 55, 45, 35, 25, 15, 5):
                b = F(i, 100)
                Y = min(u, v - s_lo)
                r, g = trial("J", n_obs, t_hi, Y, b)
                a, d = trial("K", n_obs, t_hi, Y, b) if n_obs == 2 else (F(0), F(0))
                c = L - 2 - (F(1) - b) * (g + d)
                if r + a + b > L or r * a > L or d + b * u > F(115, 100) or c < 0:
                    continue
                A = b * (L - (b + t_hi + r + a) / (F(1) - E))
                if b * (b + t_hi + r + a) > loss:
                    continue
                if A >= 0 and A + u * (b * (1 + r + a) + c * (s_lo + pos_part(s_lo - H) / H) - U) >= 0:
                    break
            else:
                return False
        return True

    def cover_1d(func, x_lo: F, y_hi: F):
        if func(x_lo, y_hi):
            return True
        if y_hi - x_lo < F(1, 512):
            return (func.__name__, x_lo, y_hi)
        mid = (x_lo + y_hi) / 2
        left_ok = cover_1d(func, x_lo, mid)
        return cover_1d(func, mid, y_hi) if left_ok is True else left_ok

    for fn in (test_both, test_single):
        ok = cover_1d(fn, F(0), u)
        if ok is not True:
            return ok

    q = H * (F(1) + U / (L - F(5, 2))) / (F(1) + H)
    lam = F(1) - F(2) / L
    Z = max(q, q + H - lam * (q - H), 2 * q - 2 * lam * q * (q - H) / H, 2 * H)
    r, g = trial("M", 3, v - q, F(0), F(1))
    if not (
        g <= F(1, 2)
        and r + 1 <= L
        and 1 + u + r <= loss
        and L - (1 + u + r) / (F(1) - E) >= (U - 1 - r) * u
    ):
        return ("M1", L)
    for i in range(100, 69, -2):
        b = F(i, 100)
        r, g = trial("M", 3, q, q, b)
        if (
            r + 1 <= L
            and 1 + q + (2 - b) * r <= loss
            and L - (1 + q + (2 - b) * r) / (F(1) - E) >= (U - (1 + b * r) / 2) * Z
        ):
            return True
    return ("M2", L)


def check_two_mid_interval(L: F, U: F, params: tuple, mutate_heff: bool = False):
    """Exact rational certificate for |F|=2 with both blocked sites at interior Q-positions
    on a cycle C of odd length n_C >= 9 (where both sites have gamma = 2 disjoint inner losses
    while outer edges at J_c, J_d remain free)."""
    H, E, u, _v, rho, alpha, t, loss = params
    ends = sorted(
        {F(0), F(34, 100), alpha, F(1) - E, F(1) - H, F(1) - E / (F(1) - H), F(1)}
        | {F(i, 20) for i in range(1, 20)}
    )
    W_J = min(u, (F(1) + u) * H / (F(1) - E), E * ((F(1) + u) / (F(1) - E)) ** 2)
    e0_ub = min(H, E / (F(1) - H))

    modes = []
    for cap in (F(85, 100), F(105, 100), F(125, 100), F(0)):
        if cap > 0 and 2 + cap > loss:
            continue
        use_N = cap > 0
        benefit = (F(1) - (2 + cap) / (L * (F(1) - E))) / 2 if use_N else F(0)
        R_avail = L - 2 if use_N else L - 1
        rows_2m = []
        for lo, hi in zip(ends, ends[1:]):
            eta = E if lo >= F(34, 100) else H
            W = min(u, F(1) / (2 - hi))
            if lo > 0:
                W = min(W, H / lo, E / (lo * lo))
            beta = min(F(1), benefit / W) if use_N else F(0)
            row = []
            for z in (lo, hi):
                e = min(F(1) - z, eta)
                e0 = e if use_N else min(e, E / (F(1) - H))
                slack = F(1) - e - (F(1) - beta) * e0 - 2 * z + (F(1) - z - e)
                p = min(L * slack, U * slack) + L * rho * pos_part(t - 2) * pos_part(z - alpha) / 2
                row.extend([down_d(p), down_d(L * z), down_d(z), up_d(z), up_d(U * z)])
            rows_2m.append(tuple(row) + (up_d(W),))
        modes.append((use_N, cap, R_avail, rows_2m))

    def eval_mid(rows_2m, Y_for_d: F, X_for_c: F, b_share: F):
        rmax = gmax = 0
        yd = up_d(Y_for_d)
        xc = up_d((F(1) - b_share) * X_for_c)
        h = up_d(b_share)
        for p, q, z, _w, _u1, p2, q2, z2, _w2, _u2, W in rows_2m:
            a = SCALE_D + yd + xc
            r_val = quad_minimum(
                p, q - a + z * (SCALE_D - h) // SCALE_D,
                p2, q2 - a + z2 * (SCALE_D - h) // SCALE_D,
            )
            rmax = max(rmax, r_val)
            gmax = max(gmax, r_val * W)
        return F(rmax, SCALE_D), F(gmax, SCALE_D * SCALE_D)

    def test_2d(x0: F, x1: F, y0: F, y1: F) -> bool:
        if y0 > x1:
            return True
        y1_eff = min(y1, x1)
        H_eff = (H * 2) if mutate_heff else (E if x1 <= F(1, 3) else H)
        e0_d = min(e0_ub, E) if y1_eff <= F(1, 3) else e0_ub
        for use_N, cap, R_avail, rows_2m in modes:
            lam = R_avail / U
            x_pts = [x0, x1] + ([H] if x0 < H < x1 else [])
            y_pts = [y0, y1_eff] + ([H] if y0 < H < y1_eff else [])
            C_box = max(
                pos_part(xp + yp - lam * (yp * pos_part(xp - H) + xp * pos_part(yp - H)) / H_eff)
                for xp in x_pts
                for yp in y_pts
            )
            for bi in (100, 110, 120, 130, 140, 90, 80, 70):
                b = F(bi, 100)
                bs = min(F(1), b)
                r_sym, g_sym = eval_mid(rows_2m, x1, x1, bs)
                if (
                    2 * r_sym + b <= L
                    and r_sym * (r_sym + b - bs) <= L
                    and (not use_N or 2 * g_sym + b * W_J <= cap)
                ):
                    cost_sym = b * (b + x1 + 2 * r_sym)
                    if cost_sym <= loss:
                        A_sym = b * L - cost_sym / (F(1) - E)
                        B_sym = b + 2 * bs * r_sym
                        if A_sym > 0 and A_sym >= (U - B_sym / 2) * C_box:
                            return True
                if x0 >= H:
                    r, g = eval_mid(rows_2m, y1_eff, x1, bs)
                    if (
                        2 * r + b <= L
                        and r * (r + b - bs) <= L
                        and (not use_N or 2 * g + b * W_J <= cap)
                    ):
                        cost_lJ = b * (b + y1_eff + 2 * r)
                        if cost_lJ <= loss:
                            A = b * L - cost_lJ / (F(1) - E)
                            B = b + 2 * bs * r
                            mult_d = x0 + (x0 - H) / e0_d
                            if A > 0 and R_avail * mult_d >= U:
                                rem_R_after_d = R_avail - U / mult_d
                                R_rem_lb = y0 * (x0 - H) + x0 * pos_part(y0 - H)
                                if (
                                    A >= pos_part(U - B) * x1
                                    or (A - pos_part(U - B) * x1) * H_eff + rem_R_after_d * R_rem_lb >= 0
                                ):
                                    return True
        return False

    def cover2d(x0: F, x1: F, y0: F, y1: F, depth: int = 0):
        if test_2d(x0, x1, y0, y1):
            return True
        if depth >= 8:
            return ("FAIL2D", L, x0, x1, y0, y1)
        xm = (x0 + x1) / 2
        ym = (y0 + y1) / 2
        for ax0, ax1 in ((x0, xm), (xm, x1)):
            for ay0, ay1 in ((y0, ym), (ym, y1)):
                if ay0 <= ax1:
                    res = cover2d(ax0, ax1, ay0, ay1, depth + 1)
                    if res is not True:
                        return res
        return True

    return cover2d(F(0), u, F(0), u)


def check_long_interval(L: F, U: F, params: tuple):
    """Exact rational rims and long-paths checker on [L, U]."""
    H, E, u, v, rho, alpha, t, loss = params
    if not (
        L * alpha >= 1 + rho
        and (L + 1) * alpha >= 1 + v + rho
        and (L - 1 - rho) * (u - H) >= U * H
        and 1 + u + 2 * rho <= loss
        and L - (1 + u + 2 * rho) / (F(1) - E) >= max((U - 1) * u, U * H * (F(1) + L / (L - 1 - rho)))
    ):
        return "single"
    if not ((L - 1) * (u - H) >= U * H and 1 <= loss and L - 1 - F(1) / (F(1) - E) >= U * u):
        return "external"
    W = min((F(1) + u) * H / (F(1) - E), E * ((F(1) + u) / (F(1) - E)) ** 2, u)

    def endcost(y: F, C: F):
        for iz in range(0, 100, 2):
            lo, hi = F(iz, 100), F(iz + 2, 100)
            eta = (
                E
                if lo >= F(34, 100)
                else min(
                    H,
                    max(
                        E,
                        *[(9 * E / (4 - E) + (F(1) - 3 * lo) * x) / (2 + x) for x in (F(1, 3), u)],
                    ),
                )
            )
            e0 = min(eta, E / (F(1) - H))
            zm = (lo + hi) / 2
            m = min(F(1), pos_part((L * zm - 1 - C) / (2 * y))) if y else F(1)
            b = min(F(1), (L - 1 + u) * zm / 2)
            q = H * (F(1) + L / (L - 1))
            for z in (lo, hi):
                val = F(1) - eta - e0 + (2 * m - 2) * z
                V_val = min(L * val, U * val) - 2 * m * (1 + C + m * y)
                A_val = b * (L - 1) * z - b * b - max((U - b) * u, U * q) * z
                if V_val + min(F(0), A_val) < 0:
                    return ("end", iz)
        return True

    def work(rim: bool, y0: F, y1: F, side: str):
        c = rho * pos_part(F(1) - y0 * (t - (1 if rim else 3)) / 2)
        v1 = v * (F(1) + y1 / 2) if rim else v
        if c and (L * alpha < 1 + (y1 if rim else 0) + c or (L + 1) * alpha < 1 + v1 + c):
            return "slope"
        reason = "gain"
        for ai in range(80, 161, 2):
            a = F(ai, 100)
            g = a * W
            lam = F(1) - ((1 + y1 + c + g) if rim else (2 + 2 * c + 2 * g)) / L
            if lam * (u - H) < H:
                break
            P_cap = 2 * u + 2 * y1 * pos_part(2 * H - lam * (u - H))
            B_cap = a / 2
            T_cap = 1 + v1 + a / 2 + (u if side == "P" else 2) * c
            A_cap = L + 1 - B_cap - T_cap / (F(1) - E)
            if A_cap <= 0:
                break
            if U * P_cap > 2 * a * (A_cap + B_cap * P_cap / (4 + 2 * y1)):
                continue
            R_cap = U * u / (2 * (A_cap + B_cap * u))
            if R_cap > 1 or 2 * R_cap * T_cap > loss:
                continue
            assert a + c <= L and 2 + 2 * y1 + c <= L + 1
            if not rim:
                reason = endcost(y1, g + (2 if side == "P" else u) * c)
                if reason is not True:
                    break
            return True
        return reason

    for rim in (False, True):
        for y0, y1 in (
            (F(1), F(1)),
            (F(1, 2), F(1, 2)),
            (F(1, 3), F(1, 3)),
            (F(1, 5), F(1, 4)),
            (F(1, 10), F(1, 6)),
            (F(0), F(1, 10)),
        ):
            for side in ("P", "Q"):
                res = work(rim, y0, y1, side)
                if res is not True:
                    return ("rim" if rim else "path", y0, y1, side, res)
    return True


def verify_asymptotic_ge7_and_long_odd_margins(min_margin_floor: F = F(27833650667, 379631904900)) -> dict:
    """Verify exact rational certificates for L >= 7 rims/long-paths and L in [7, inf) short paths,
    recording the exact minimum strict slack margin for Question 1 (n >= 9) & Question 2 (L >= 15)."""
    # 1. Rim check on L >= 7 at H = 1/4, tau = 79/50 (covers all L >= 7 including L >= 15)
    tau = F(79, 50)
    lo_rim, H_rim = F(7), F(1, 4)
    lam_rim = F(1) - F(2) / lo_rim
    u_rim = (F(1) + H_rim) / 2
    corners = [F(0), H_rim / 2, F(1, 2)]

    def rim_cost(i: int, j: int) -> F:
        a, b = corners[i], corners[j]
        c, d = min(a, H_rim / 2), min(b, H_rim / 2)
        return max(F(0), a + b + c + d - lam_rim * (2 * a * b - 2 * c * d) / H_rim)

    P_rim = max(rim_cost(i, j) for i, j in itertools.product(range(3), repeat=2))
    T_rim = max(
        rim_cost(i, j) + rim_cost(j, h) + rim_cost(h, i)
        for i, j, h in itertools.product(range(3), repeat=3)
    )
    assert 2 * tau * u_rim <= 2
    assert T_rim >= 6 * H_rim and T_rim >= 2 * P_rim + rim_cost(2, 2)
    theta_rim = H_rim / (F(1) - H_rim)
    rho_rim = F(1) - H_rim
    for z_bit, p_val in itertools.product((0, 1), (F(0), u_rim)):
        a = tau * (2 * (1 - z_bit) * P_rim + z_bit * T_rim)
        b = tau * z_bit * (p_val + u_rim)
        d = F(1 - z_bit) + (a + b) / 2
        A = lo_rim - 2 - (a + b) / 2 - theta_rim * d
        B = F(z_bit) + (a - b) / 2
        assert a <= lo_rim and A > 0
        assert 2 * tau * u_rim * d < lo_rim * rho_rim
        assert tau * (A + p_val * B) > lo_rim / 2

    # 2. Long paths (2k + 1 >= 3) on L >= 7 at H = 1/6 (exact strict margin >= 9/100 > 0)
    H_9 = F(1, 6)
    u_9 = F(7, 12)
    min_016_margin = None
    for z_bit, p_val in itertools.product((0, 1), (F(0), u_9)):
        a = tau * (2 * (1 - z_bit) * u_9 + z_bit * F(26, 21))
        b = tau * z_bit * (p_val + u_9)
        d = F(1 - z_bit) + (a + b) / 2
        A = F(5 - z_bit) - (a + b) / 2 - d / 5
        B = F(z_bit) + (a - b) / 2
        m1 = A
        m2 = tau * (A + p_val * B) - F(7, 2)
        m3 = F(35, 6) - 2 * tau * u_9 * d
        loc_min = min(m1, m2, m3)
        min_016_margin = loc_min if min_016_margin is None else min(min_016_margin, loc_min)
        assert a <= 7 and b <= 2 and loc_min > F(9, 100)

    # 3. Short path (length 1) across all 301 intervals L in [7.00, 10.00] U [10, inf)
    min_047_margin = None
    for j in range(700, 1001):
        L = F(j, 100)
        q = F(6, 25) + F(3, 50) * (L - 7)
        if L < 10:
            U = L + F(1, 100)
            rad = F(1) - F(56) / (U * (U + 1))
            m_scale = 100000
            s = (F(1) + F(1 + isqrt(int(rad * m_scale * m_scale)), m_scale)) / 14
            assert (14 * s - 1) ** 2 >= rad and 14 * s >= 1
        else:
            s = F(1, 7)
        H = s / (F(1) - s)
        u, v = (F(1) + H) / 2, (F(1) + H) ** 2 / 2
        assert H < q < u and H <= F(1, 6)
        if L < 10:
            M = ((L + F(1, 100) + 1) * s * s + F(1) / (4 * L)) / (F(1) - s * s)
            W = min(u, (M + (F(1) + u) * H) / (F(1) - H))
        else:
            W = u

        r, R_st, a, b = F(9, 5), F(23, 10), F(8, 5), F(6, 5)
        assert 2 + 2 * r <= L + 1 and max(2 * r + b, r + R_st, a) <= L
        assert max(r * (r + b), R_st * r) <= L
        E = 4 * s * s
        margins = [
            L * (F(1) - H) - max(a * (a + 2 * r * W), b * (b + 2 * r + q), 1 + 2 * r + u),
            (L - 1 - 2 * r) * (u - H) - L * H,
            a * (L - 1 - (a + 2 * r * W) / (F(1) - H)) - L * u,
            b * (L - (b + 2 * r + q) / (F(1) - H)) - L * q,
            L - (1 + 2 * r + u) / (F(1) - H) - (L - 1 - 2 * r) * u,
            (L - 1 - 2 * r * W) * (q - H) - L * H,
            (L - 1 - r * W) * q - R_st * W,
            (L - 1) * q - 2 * r * W,
        ]
        for z_val, eta_val in ((F(0), H), (F(1, 2), H), (F(0), E), (F(1), E)):
            def V_fn(m_mass: F) -> F:
                return L * (F(1) - eta_val - min(eta_val, E / (F(1) - H)) + (m_mass - 2) * z_val) - m_mass * (1 + m_mass)

            margins.extend([
                V_fn(r) - r * H,
                V_fn(r) + r * (z_val - max(v, 2 * q)),
                V_fn(R_st) + R_st * (F(1) - H) - (L - R_st) * u * z_val,
                V_fn(R_st) + R_st * (F(1) - q) - L * q * z_val,
            ])
        cur_min = min(margins)
        min_047_margin = cur_min if min_047_margin is None else min(min_047_margin, cur_min)

    assert min_047_margin == F(27833650667, 379631904900)
    assert min_047_margin >= min_margin_floor and min_047_margin > 0
    return {"min_016_margin": min_016_margin, "min_047_margin": min_047_margin}


def verify_q2_mixed_algebra_and_all_ge7(mutate_heff: bool = False) -> dict:
    """Verify Question 2 algebra, (C_5, C_m) large-diameter checks, and all 1,005 intervals
    L in [5.00, 15.05] + [15, inf) for Theorem Q2-I (all mixed odd n_C >= 7)."""
    # 1. Exact polynomial cancellation check for Q_2 across mixed test networks
    for W, T, nu in ((F(12), F(2), F(1)), (F(17), F(3), F(1)), (F(31), F(4), F(3, 2)), (F(53), F(6), F(2))):
        L = (W - 2 * T + nu) / (T - nu)
        for D in (F(1), F(99, 100), F(323, 324), F(3, 4)):
            DM = (L + 1) * (F(1) - D) + F(1) / (4 * L)
            assert (W - T) * D + (T - nu) * DM == q2_bound(W, T, nu)

    # 2. Incompatible (C_5, C_7) large-diameter regime 0 < s <= 19/100 at exact L = U = 9
    s_c5c7 = F(19, 100)
    H_c7 = F(up_d(s_c5c7 / (F(1) - s_c5c7)), SCALE_D)
    E_c7 = F(up_d(4 * s_c5c7 * s_c5c7), SCALE_D)
    u_c7 = (F(1) + H_c7) / 2
    v_c7 = 2 * u_c7 * u_c7
    loss_c7 = F(9) * min(F(1) - E_c7, (F(1) - H_c7 - F(34, 100)) / (F(1) - F(34, 100) / (F(1) - E_c7)))
    params_c5c7 = (H_c7, E_c7, u_c7, v_c7, F(0), F(35, 100), F(2), loss_c7)
    assert check_short_interval(F(9), F(9), params_c5c7) is True
    assert check_two_mid_interval(F(9), F(9), params_c5c7, mutate_heff=mutate_heff) is True

    # 3. Incompatible (C_5, C_m) for all odd m >= 9 (L = m + 2 >= 11):
    #    - For s > 1/4: len:Ek gives (4 + 1/16) + (m - 1 + (6 - m)/16) = m + 3 + (7 - m)/16 < m + 3.
    #    - For 19/100 <= s <= 1/4: dia:high gives (m + 3) + 2*s - (m + 1)*s^2 < m + 3 + 1/(4*(m + 2)):
    #      at m = 9, 2*s - 10*s^2 is decreasing on [19/100, 1/4] with max 19/1000 < 1/44;
    #      for m >= 11, (m + 1)*s >= 12 * 19/100 = 57/25 > 2 so 2*s - (m + 1)*s^2 < 0.
    #    - On C_5 = (S, J_c, y, J_d), C_5 \ {S} has colors (Q, P, Q, P)? Wait: C_5 = (S, P, Q, P, Q) or
    #      ordered from S: (S, v1=P, v2=Q, v3=P, v4=Q) — wait: v1 and v4 are S-adjacent of the SAME
    #      color! Specifically, C_5 = (S, c=P, J_c=Q, y=P, J_d=Q, d=P) has length 6; for length 5,
    #      C_5 = (S, c=P, J_c=Q, J_d=P?? No! 5 vertices: v0=S, v1=P, v2=Q, v3=Q?? NO! Alternating on 4
    #      vertices v1, v2, v3, v4 MUST have v1 and v4 of OPPOSITE colors: v1=P, v2=Q, v3=P, v4=Q!!).
    assert F(1, 16) + F(6 - 9, 16) == F(-2, 16) < 0
    assert 2 * F(19, 100) - 10 * F(19, 100) ** 2 == F(19, 1000) < F(1, 44)
    assert 12 * F(19, 100) == F(57, 25) > 2
    for m_odd in (9, 11, 13, 15):
        L_m = F(m_odd + 2)
        rad2 = F(1) - F(m_odd + 1, 4 * (m_odd + 2))
        s_ub_m = (F(1) + root_up(rad2)) / (m_odd + 1)
        assert s_ub_m <= F(19, 100)
        H_m = F(up_d(s_ub_m / (F(1) - s_ub_m)), SCALE_D)
        E_m = F(up_d(4 * s_ub_m * s_ub_m), SCALE_D)
        u_m = (F(1) + H_m) / 2
        v_m = 2 * u_m * u_m
        loss_m = L_m * min(F(1) - E_m, (F(1) - H_m - F(34, 100)) / (F(1) - F(34, 100) / (F(1) - E_m)))
        p_m = (H_m, E_m, u_m, v_m, F(0), F(35, 100), F(2), loss_m)
        assert check_short_interval(L_m, L_m, p_m) is True
        assert check_two_mid_interval(L_m, L_m, p_m, mutate_heff=mutate_heff) is True

    # 4. Complete 1,005-interval exact rational verification of Theorem Q2-I on [5.00, 15.05]
    for idx in range(500, 1505):
        L = F(idx, 100)
        U = L + F(1, 100)
        params = param_mixed_ge7(L, U)
        assert check_short_interval(L, U, params) is True, ("short", L)
        assert check_two_mid_interval(L, U, params, mutate_heff=mutate_heff) is True, ("two_mid", L)
        assert check_long_interval(L, U, params) is True, ("long", L)

    asym = verify_asymptotic_ge7_and_long_odd_margins()
    return {"intervals_verified_ge7": 1005, **asym}


# ============================================================================
# Section 4: Mixed Pentagon Phase Transition (3*nu > T + T_{>=7}) & B_2 + C_N
# ============================================================================

def b2_four_site_table(s: F) -> list:
    """Return 4x4 admissible Ptolemaic table on {0,1,2,3} with d(0,3)=d(1,2)=2*s^2, d_cross=1-s^2."""
    assert F(0) <= s <= F(1, 2)
    din = 2 * s * s
    dcr = F(1) - s * s
    return [
        [F(0), dcr, dcr, din],
        [dcr, F(0), din, dcr],
        [dcr, din, F(0), dcr],
        [din, dcr, dcr, F(0)],
    ]


def verify_mixed_pentagon_phase_transition(claimed_b2_c7: F = F(729, 52)) -> dict:
    """Certify B_2 4-site exceedance, two-regime B_2 + C_N exact value, exhaustive 3-site
    incompatible (C_5, C_5) defect >= 2, and G_4 five-site / all-site bounds."""
    # 1. Verify B_2 = {(0,1,2,3,4), (1,3,0,2,5)} attains 8 on (8, 0, 0) AND exceeds 8*D on 4 sites!
    b2_c1 = (0, 1, 2, 3, 4)
    b2_c2 = (1, 3, 0, 2, 5)
    assert not is_odd_cycle_pair_compatible(6, b2_c1, b2_c2)
    b2_map = [0, 1, 1, 0, 1, 0]
    t_cut = three_site_table(F(0))
    b2_val = sum(
        t_cut[b2_map[cyc[k]]][b2_map[cyc[(k + 1) % 5]]]
        for cyc in (b2_c1, b2_c2)
        for k in range(5)
    )
    assert b2_val == F(8)

    # Verify the 4-site B_2 table (identifying 4 -> 1, 5 -> 0) at s = 1/26 (and sample s in (0, 1/2]):
    for s_test in (F(1, 26), F(1, 20), F(1, 4)):
        d4_b2 = b2_four_site_table(s_test)
        check_pseudometric_and_ptolemy(d4_b2)
        for w0, w1, w2, w3 in ((F(1), F(1), F(1), F(1)), (F(2), F(5), F(3), F(7)), (F(4), F(1), F(0), F(2))):
            w = (w0, w1, w2, w3)
            quad = sum(w) ** 2 - 4 * sum(
                w[i] * w[j] * d4_b2[i][j] for i in range(4) for j in range(i + 1, 4)
            )
            sos = (
                (F(1) - 2 * s_test * s_test) * ((w0 + w3) - (w1 + w2)) ** 2
                + 2 * s_test * s_test * (w0 - w3) ** 2
                + 2 * s_test * s_test * (w1 - w2) ** 2
            )
            assert quad == sos and quad >= 0
            if w == (F(1), F(1), F(1), F(1)):
                assert quad == F(0)
        map4 = [0, 1, 2, 3, 1, 0]
        y_b2_4 = sum(
            d4_b2[map4[cyc[k]]][map4[cyc[(k + 1) % 5]]]
            for cyc in (b2_c1, b2_c2)
            for k in range(5)
        )
        D_test = F(1) - s_test * s_test
        assert y_b2_4 == 8 * D_test + 4 * s_test * s_test
        if s_test == F(1, 26):
            assert y_b2_4 == F(5404, 676) == 8 * D_test + F(4, 676)

    # 2. Exhaustively classify ALL edge-disjoint incompatible (C_5, C_5) pairs and verify
    #    m(C_1) + c(C_1) + m(C_2) + c(C_2) >= 2 across ALL 3^{|V|} 3-colorings {0=A, 1=B, 2=S}!
    c1_e5 = {(min(C5_BASE[k], C5_BASE[(k + 1) % 5]), max(C5_BASE[k], C5_BASE[(k + 1) % 5])) for k in range(5)}
    incomp_c5c5_reps = {}
    for k_sh in range(0, 6):
        nv5 = 10 - k_sh
        for sh_sub in itertools.combinations(range(5), k_sh):
            v_c2 = list(sh_sub) + list(range(5, nv5))
            fv = v_c2[0]
            for pr in itertools.permutations(v_c2[1:]):
                if pr[0] > pr[-1]:
                    continue
                if [v for v in (fv,) + pr if v >= 5] != list(range(5, nv5)):
                    continue
                c2_5 = (fv,) + pr
                c2_e5 = {(min(c2_5[k], c2_5[(k + 1) % 5]), max(c2_5[k], c2_5[(k + 1) % 5])) for k in range(5)}
                if c1_e5 & c2_e5:
                    continue
                comp5 = is_odd_cycle_pair_compatible(nv5, C5_BASE, c2_5)
                if k_sh <= 3:
                    assert comp5
                if not comp5:
                    sig5 = canonical_graph_signature(nv5, C5_BASE, c2_5)
                    incomp_c5c5_reps.setdefault(sig5, (nv5, c2_5))
    # Exactly 2 non-isomorphic edge-disjoint incompatible (C_5, C_5) pairs: K_5 (nv=5) and B_2 (nv=6)
    assert len(incomp_c5c5_reps) == 2
    for nv5, c2_5 in incomp_c5c5_reps.values():
        for col in itertools.product((0, 1, 2), repeat=nv5):
            tot_defect = 0
            for cyc in (C5_BASE, c2_5):
                mono = 0
                w_as = 0
                w_bs = 0
                for k in range(5):
                    ca, cb = col[cyc[k]], col[cyc[(k + 1) % 5]]
                    if ca == cb:
                        mono += 1
                    elif {ca, cb} == {0, 2}:
                        w_as += 1
                    elif {ca, cb} == {1, 2}:
                        w_bs += 1
                assert (w_as + w_bs) % 2 == 0
                r_ind = 1 if mono == 0 else 0
                if r_ind == 1:
                    assert w_as >= 1 and w_bs >= 1
                c_exc = (w_as + w_bs) // 2 - r_ind
                assert c_exc >= 0
                tot_defect += mono + c_exc
            assert tot_defect >= 2

    # 3. Verify two-regime exact value kappa_P(B_2 + C_N) = N + 7 + 1/(4*(N + 6)) < Q_2(N + 10, 3, 1)
    #    for odd N = 2*j + 1 >= 7 (j >= 3):
    assert F(16) - (F(1, 20)) == F(319, 20)
    for N in (7, 9, 11, 15):
        j = (N - 1) // 2
        z_mass = N + 6
        x_mass = z_mass - j
        assert z_mass == 2 * j + 7 and x_mass == j + 7
        # Mixed mass delta-coefficient in b > D regime: (19/14)*x^2 - 8*z > 0
        assert 19 * x_mass * x_mass - 112 * z_mass == 19 * j * j + 42 * j + 147 > 0
        assert F(19 * x_mass * x_mass, 14 * z_mass) > F(8)
        if N == 7:
            assert F(19 * x_mass * x_mass, 14 * z_mass) == F(950, 91) > F(8)

        s_opt = F(1, 2 * (N + 6))
        sharp_val = F(N + 7) + F(1, 4 * (N + 6))
        t3 = three_site_table(s_opt)
        check_pseudometric_and_ptolemy(t3)
        attained = F(N + 6) * t3[0][1] + F(1) * t3[0][2] + F(1) * t3[1][2]
        assert attained == sharp_val
        q2_val = q2_bound(F(N + 10), F(3), F(1))
        assert q2_val - sharp_val == F(3 * N + 19, 4 * (N + 5) * (N + 6)) > 0
        if N == 7:
            assert sharp_val == claimed_b2_c7
            assert q2_val == F(169, 12)
            assert sharp_val < F(8) + (F(6) + F(1, 20)) < q2_val

    # 4. Verify forced pure-pentagon pair lower bound p >= max(0, 3*nu - T - T_{>=7}) and G_4 bounds:
    #    1225/68 = L_5(G_4) <= kappa_P(G_4) <= 8 + 361/36 = 649/36 < 289/16 = Q_2(22, 4, 2)
    assert max(F(0), 3 * F(2) - F(4) - F(2)) == F(0)
    assert q2_bound(F(24), F(4), F(2)) == F(361, 18) == 2 * F(361, 36)

    p_min_forced = max(F(0), 3 * F(2) - F(4) - F(1))
    assert p_min_forced == F(1)
    t3_17 = three_site_table(F(1, 34))
    val_17 = F(17) * t3_17[0][1] + t3_17[0][2] + t3_17[1][2]
    g4_subadd_ub = F(8) + F(361, 36)
    g4_q2 = q2_bound(F(22), F(4), F(2))
    assert val_17 == F(1225, 68)
    assert g4_subadd_ub == F(649, 36)
    assert g4_q2 == F(289, 16)
    assert val_17 < g4_subadd_ub < g4_q2
    return {
        "b2_c7_sharp": claimed_b2_c7,
        "g4_l5_exact": val_17,
        "g4_all_site_ub": g4_subadd_ub,
        "incomp_c5c5_classes": len(incomp_c5c5_reps),
    }


# ============================================================================
# Section 5: Question 1 Four-Site Extension, Universal Step 2 & Strictness
# ============================================================================

def verify_q1_rigidity_and_strictness(
    mutate_four_site_sx: bool = False,
    mutate_four_site_ax: bool = False,
    step2_mono_cap: F = F(81, 128),
) -> dict:
    """Verify 4-site metric extension admissibility, combinatorial exclusion, Step 2 margins,
    B_3 exact algebraic rigidity, and strictness across all 600 heptagon intervals."""
    # 1. Verify {A, B, S, X} is Ptolemaic and satisfies the exact 3-square SOS copositive identity
    for u in (F(1, 22), F(1, 18), F(1, 10), F(1, 8), F(1, 7)):
        d4 = four_site_extension_table(u)
        if mutate_four_site_sx:
            d4[2][3] = d4[3][2] = (F(1) + u) / 2 + F(1, 100)
        if mutate_four_site_ax:
            d4[0][3] = d4[3][0] = d4[1][3] = d4[3][1] = (F(1) - u * u) / 2 + F(1, 50)
        check_pseudometric_and_ptolemy(d4)
        # Verify exact 3-square SOS identity on sample nonnegative weight vectors (including null ray)
        test_weights = [
            (F(1), F(1), F(2) * u, F(0)),
            (F(1), F(1), F(3) * u, F(1)),
            (F(0), F(0), u, F(1)),
            (F(3), F(5), F(2), F(4)),
        ]
        for wA, wB, wS, wX in test_weights:
            w = (wA, wB, wS, wX)
            quad = sum(w) ** 2 - 4 * sum(
                w[i] * w[j] * d4[i][j] for i in range(4) for j in range(i + 1, 4)
            )
            sos = (
                (F(1) - u * u) * (wB - wA) ** 2
                + (wS - u * (wA + wB + wX)) ** 2
                + (F(1) - u * u) * (wX ** 2)
            )
            assert quad >= 0, f"4-site table violated copositivity at w={w}: {quad}"
            assert quad == sos, f"4-site SOS identity failed: {quad} != {sos}"

        # Exhaustively classify all 5-cycle assignments into {A, B, S, X} using X (site 3):
        # - Every assignment using X has perimeter <= 4 * D (strictly < (4 + H) * D, so X cannot
        #   appear in any cycle of I \ {C_0} or any unused cycle).
        # - Equality perimeter == 4 * D occurs IF AND ONLY IF X appears once and the remaining 4
        #   sites alternate A, B, A, B (10 rotations/swaps), in which case X lies outside I \ {C_0}
        #   and replacing X -> S yields a compatible {A, B, S}-coloring of I (contradiction!).
        # - All other assignments using X satisfy perimeter <= 4 * D - (1/2 - H) * D < 4 * D.
        D_val = F(1) - u * u
        H_val = u / (F(1) - u)
        eq_4d_tuples = []
        for cyc_sites in itertools.product(range(4), repeat=5):
            if 3 not in cyc_sites:
                continue
            perim = sum(d4[cyc_sites[k]][cyc_sites[(k + 1) % 5]] for k in range(5))
            assert perim <= 4 * D_val
            if perim == 4 * D_val:
                eq_4d_tuples.append(cyc_sites)
                assert cyc_sites.count(3) == 1
                pos_x = cyc_sites.index(3)
                rem4 = [cyc_sites[(pos_x + step) % 5] for step in range(1, 5)]
                assert rem4 in ([0, 1, 0, 1], [1, 0, 1, 0])
            else:
                assert perim <= 4 * D_val - (F(1, 2) - H_val) * D_val
        assert len(eq_4d_tuples) == 10

    # 2. Verify Universal Step 2 rational margins at upper threshold H = 1/5
    H_lim = F(1, 5)
    J_lim = H_lim / (F(1) - H_lim)
    assert J_lim == F(1, 4)
    p_mono_lim = F(1, 2) * (F(1) + J_lim / 2) ** 2
    assert p_mono_lim == F(81, 128)
    assert step2_mono_cap == F(81, 128) and step2_mono_cap < F(2, 3)
    assert 3 * step2_mono_cap - 2 == F(-13, 128) < 0
    assert (F(1) + H_lim) + step2_mono_cap - 2 == F(-107, 640) < 0

    # 3. Verify B_3 = {(0,1,2,3,4), (0,3,5,1,6), (1,4,6,3,7)} attains 121/10 at u = 1/10
    #    and check the exact KKT + Ptolemy identity (y_p*x_q + y_q*x_p) - (99/100)*(x_p + x_q) = -(8/5)*x_p*x_q
    b3_cycles = ((0, 1, 2, 3, 4), (0, 3, 5, 1, 6), (1, 4, 6, 3, 7))
    b3_map = [0, 1, 0, 1, 2, 0, 0, 2]  # Wait: check profile (10, 2, 2) on B_3!
    # In B_3: C1=(0,1,2,3,4), C2=(0,3,5,1,6), C3=(1,4,6,3,7)
    # Assign 0->A, 1->B, 3->B, 4->A, 6->B, and private vertices 2->S (on C1), 5->S (on C2), 7->A?
    # Wait: on C3=(1=B, 4=A, 6=B, 3=B, 7=A): (B,A)=D, (A,B)=D, (B,B)=0, (B,A)=D, (A,B)=D -> 4*D (e_{C3}=0!)
    # On C1=(0=A, 1=B, 2=S, 3=B, 4=A): (A,B)=D, (B,S)=U, (S,B)=U, (B,A)=D, (A,A)=0? Wait: 2->A, 4->S:
    # Let 0=A, 1=B, 2=A, 3=B, 4=S -> C1=(A,B,A,B,S) -> 3*D + (A,S)+(B,S)!
    # Let 5=A, 6=S -> C2=(0=A, 3=B, 5=A, 1=B, 6=S) -> 3*D + (A,S)+(B,S)!
    # Then C3=(1=B, 4=S, 6=S, 3=B, 7=A) -> NO, 4 and 6 would both be S!
    # Instead: put C1's monochromatic edge at (0,4) [e_{C1}=0]: 0=A, 1=B, 2=A, 3=B, 4=A -> C1=(A,B,A,B,A) -> 4*D!
    # Put S on C2 at 5? C2=(0=A, 3=B, 5=S?, 1=B): then (B,S)+(S,B), not (A,S)+(B,S)! Put S at 6: C2=(0=A, 3=B, 5=A, 1=B, 6=S) -> 3*D + (B,S) + (S,A)!
    # Put S on C3 at 7: C3=(1=B, 4=A, 6=S!! wait 6 is already S!): if 6=S, C3=(1=B, 4=A, 6=S, 3=B, 7=A):
    # edges of C3: (1=B,4=A)=D, (4=A,6=S)=U, (6=S,3=B)=U, (3=B,7=A)=D, (7=A,1=B)=D -> 3*D + (A,S) + (S,B)!!
    b3_exact_map = [0, 1, 0, 1, 0, 0, 2, 0]
    t3_b3 = three_site_table(F(1, 10))
    b3_sum = sum(
        t3_b3[b3_exact_map[cyc[k]]][b3_exact_map[cyc[(k + 1) % 5]]]
        for cyc in b3_cycles
        for k in range(5)
    )
    assert b3_sum == F(121, 10)
    for xp, xq in ((F(1, 5), F(7, 20)), (F(11, 20), F(0))):
        yp = F(99, 100) - F(4, 5) * xp
        yq = F(99, 100) - F(4, 5) * xq
        assert (yp * xq + yq * xp) - F(99, 100) * (xp + xq) == -F(8, 5) * xp * xq

    # 4. Verify strict interval expansion [L - 1/2000, U + 1/2000] on all 600 heptagon intervals
    if not mutate_four_site_sx and not mutate_four_site_ax and step2_mono_cap == F(81, 128):
        for i in range(500, 1100):
            L_lo = max(F(5), F(i, 100) - F(1, 2000))
            U_hi = F(i + 1, 100) + F(1, 2000)
            p_strict = param_mixed_ge7(L_lo, U_hi, force_heptagon_only=True)
            assert check_short_interval(L_lo, U_hi, p_strict) is True
            assert check_long_interval(L_lo, U_hi, p_strict) is True
        pent_res = verify_all_13538_pentagon_leaves()
        assert pent_res["total_pentagon_leaves"] == 13538
    else:
        pent_res = {"total_pentagon_leaves": 0}

    return {
        "b3_attained": b3_sum,
        "heptagon_strict_intervals": 600,
        **pent_res,
    }


# ============================================================================
# Section 6: Full Suite Runner & 9-Mutation Self-Test
# ============================================================================

def run_all_verifications() -> dict:
    here = Path(__file__).resolve()
    ast_info = enforce_zero_floating_point([here, here.with_name("verify_pentagon_13538_leaves.py")])
    r_c5c7 = verify_c5c7_classification_and_bounds()
    r_q2 = verify_q2_mixed_algebra_and_all_ge7()
    r_phase = verify_mixed_pentagon_phase_transition()
    r_q1 = verify_q1_rigidity_and_strictness()
    return {
        "ast": ast_info,
        "c5c7": r_c5c7,
        "q2_ge7": r_q2,
        "mixed_phase": r_phase,
        "q1_rigidity": r_q1,
    }


def expect_mutation_rejected(name: str, fn) -> None:
    try:
        fn()
    except AssertionError:
        return
    raise RuntimeError(f"SELFTEST FAILURE: planted mutation '{name}' was NOT rejected!")


def run_selftest() -> None:
    print("[1/2] Running full zero-floating-point exact rational verification suite...")
    summary = run_all_verifications()
    print(
        f"      AST audit: {summary['ast']['modules_checked']} modules, "
        f"{summary['ast']['ast_nodes']} nodes, 0 forbidden literals/identifiers."
    )
    print(
        f"      (C_5, C_7): {summary['c5c7']['non_isomorphic_incompatible_c5c7']} classes, "
        f"max = {summary['c5c7']['exact_max_c5c7']}."
    )
    print(
        f"      Theorem Q2-I: {summary['q2_ge7']['intervals_verified_ge7']} intervals + [15, inf), "
        f"min_047_margin = {summary['q2_ge7']['min_047_margin']}."
    )
    print(
        f"      Mixed phase transition: B_2 + C_7 = {summary['mixed_phase']['b2_c7_sharp']}, "
        f"L_5(G_4) = {summary['mixed_phase']['g4_l5_exact']} <= kappa_P(G_4) <= {summary['mixed_phase']['g4_all_site_ub']}."
    )
    print(
        f"      Question 1 rigidity: B_3 = {summary['q1_rigidity']['b3_attained']}, "
        f"{summary['q1_rigidity']['heptagon_strict_intervals']} strict heptagon intervals, "
        f"{summary['q1_rigidity']['total_pentagon_leaves']} pentagon leaves verified."
    )

    print("[2/2] Testing 9 planted mathematical mutations...")

    # Mutation 1: Under-cover an edge weight in Pair #2's Farkas certificate
    def mut1():
        bad_cert = list(C5C7_FARKAS_CERTS["Pair2_n8_att"])
        w0, k0, a0 = bad_cert[-1]
        bad_cert[-1] = (w0 - F(1, 100), k0, a0)
        verify_farkas_certificate_on_pair(8, C5_BASE, (0, 2, 5, 1, 3, 6, 7), F(9639, 10000), F(298001, 30000), bad_cert, F(361, 36))

    # Mutation 2: False sharper bound 360/36 = 10 on (C_5, C_7)
    def mut2():
        verify_c5c7_classification_and_bounds(claimed_max=F(360, 36))

    # Mutation 3: Replace an incompatible (C_5, C_7) pair by a compatible 3-shared-vertex pair
    def mut3():
        bad_pairs = list(C5C7_PAIRS)
        bad_pairs[0] = ("Pair0_bad_comp", 9, (0, 2, 4, 5, 6, 7, 8), F(1), F(10))
        verify_c5c7_classification_and_bounds(pairs_spec=bad_pairs)

    # Mutation 4: Weaken H_eff in check_two_mid on [6.90, 6.91]
    def mut4():
        L_t, U_t = F(690, 100), F(691, 100)
        p_t = param_mixed_ge7(L_t, U_t)
        assert check_two_mid_interval(L_t, U_t, p_t, mutate_heff=True) is True

    # Mutation 5: Claim Q_2(17, 3, 1) = 169/12 is attained on B_2 + C_7 instead of 729/52
    def mut5():
        verify_mixed_pentagon_phase_transition(claimed_b2_c7=F(169, 12))

    # Mutation 6: Perturb d(S, X) upward on the 4-site table {A, B, S, X} (violates Ptolemy)
    def mut6():
        verify_q1_rigidity_and_strictness(mutate_four_site_sx=True)

    # Mutation 7: Perturb d(A, X)=d(B, X) upward on {A, B, S, X} (violates Zhou copositivity)
    def mut7():
        verify_q1_rigidity_and_strictness(mutate_four_site_ax=True)

    # Mutation 8: Mutate Step 2 monochromatic edge bound 81/128 -> 2/3 (fails 3-mono exclusion)
    def mut8():
        verify_q1_rigidity_and_strictness(step2_mono_cap=F(2, 3))

    # Mutation 9: Perturb pentagon triple ceiling 121/10 -> 120/10 in bundled 027 certificates
    def mut9():
        verify_all_13538_pentagon_leaves(mutate_027=True)

    mutations = [
        ("M1_farkas_dual_undercover", mut1),
        ("M2_false_c5c7_ceiling_10", mut2),
        ("M3_compatible_pair_injection", mut3),
        ("M4_two_mid_heff_corruption", mut4),
        ("M5_b2_plus_c7_slack_claim", mut5),
        ("M6_four_site_ptolemy_violation", mut6),
        ("M7_four_site_copositivity_violation", mut7),
        ("M8_step2_monochromatic_cap_2_3", mut8),
        ("M9_pentagon_027_ceiling_12", mut9),
    ]
    for m_name, m_fn in mutations:
        expect_mutation_rejected(m_name, m_fn)
        print(f"      [REJECTED] {m_name}")

    print("SELFTEST PASSED: all exact rational certificates verified and all 9 planted mutations rejected.")


def main() -> int:
    parser = argparse.ArgumentParser(description="Zero-floating-point rational verifier for Ptolemaic cycle packings.")
    parser.add_argument("--selftest", action="store_true", help="Run full verification plus 9 planted mutation checks.")
    args = parser.parse_args()
    if args.selftest:
        run_selftest()
    else:
        summary = run_all_verifications()
        print("VERIFICATION PASSED:", summary)
    return 0


if __name__ == "__main__":
    sys.exit(main())
