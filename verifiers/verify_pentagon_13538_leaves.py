#!/usr/bin/env python3
# Copyright 2026 Przemysław Lepiarz (original certificate checkers in quantum-network v4.0)
# Copyright 2026 Justin Bronder (modifications, consolidation, and equality-rigidity duals)
#
# Licensed under the Apache License, Version 2.0 (the "License");
# you may not use this file except in compliance with the License.
# You may obtain a copy of the License at
#
#     http://www.apache.org/licenses/LICENSE-2.0
#
# Attribution and Modification Notice (Apache-2.0 Section 4(b)):
# This module is adapted from Przemysław Lepiarz's Apache-2.0 verification scripts in
# `https://github.com/przemeqq/quantum-network` (release `v4.0`, December 2026):
#   - `paper/v4.0/data/027-trzy-pieciokaty/sprawdz.py` (108 leaves, T = 3*nu)
#   - `paper/v4.0/data/031-blokady/sprawdz.py` & `034-sciezka-trzy/sprawdz.py` (150 leaves at t = 9)
#   - `paper/v4.0/data/036-dlugie-greedy/sprawdz.py` & `043-wybor/sprawdz_dziewiec.py` (9,614 leaves)
#   - `paper/v4.0/data/060-piec-ciagle/sprawdz.py` (608 leaves, tau >= 9)
#   - `paper/v4.0/data/064-piec-styczna/sprawdz.py` (1,490 leaves, 6 <= tau < 9)
#   - `paper/v4.0/data/077-piec-srednica/{obrecze,blokady_j,rozszerzenie,wewnetrzne}.py`
#   - `paper/v4.0/data/079-piec-krotkie/sprawdz.py` (1,568 leaves, 3*nu < T < 9*nu)
#
# Modifications by Justin Bronder (2026):
#   1. Consolidated all six tree verifiers (108 + 1,568 + 150 + 9,614 + 608 + 1,490 = 13,538 leaves)
#      plus the `077` polynomial/box checks into a single pure-stdlib zero-floating-point module
#      reading `pentagon_13538_certs_1.json`..`pentagon_13538_certs_7.json`.
#   2. Replaced all decimal string literals by exact integer-pair `Fraction(p, q)` constructors.
#   3. Added strict equality-rigidity checks for Lemma 5.3 (Question 1, n = 5, T >= 3*nu > 0):
#      - `027`: strict negativity on all 96 diameter leaves and strict negative vertex-projection
#        coefficients outside `S` (`alpha > 0`) on all 12 projection leaves;
#      - `079`: strict negativity on all 1,375 box leaves and `R + 10**10 * E <= 0` on all 193
#        projection leaves;
#      - `031` (t = 9) & `043` (t = 9): strict negativity across all 150 + 9,614 leaves whenever
#        `delta >= 141 / 70756` (ruling out `u < 115 / 1444` at `tau = 9`);
#      - `060` & `064`: exact rational active-basis Farkas dual verification on every leaf proving
#        either strict objective negativity (`< 0`) or (`delta <= 0` and `min_{C in B} e_C <= 0`).
"""Standalone zero-floating-point verifier for all 13,538 pentagon rigidity certificate leaves."""

from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, product
import json
from math import lcm
from pathlib import Path


CERT_SHARD_NAMES = tuple(f"pentagon_13538_certs_{i}.json" for i in range(1, 8))


def decode_opcode_tree(node, opcodes: list):
    """Restore string opcodes in compactly encoded 027/031/079 certificate trees."""
    if isinstance(node[0], list):
        rows = []
        for entry in node:
            wt, op_id, *rest = entry
            code = opcodes[op_id]
            if code in ("min", "max"):
                rows.append([wt, code, opcodes[rest[0]]] + rest[1:])
            else:
                rows.append([wt, code] + rest)
        return rows
    return [node[0], node[1], decode_opcode_tree(node[2], opcodes), decode_opcode_tree(node[3], opcodes)]


# ============================================================================
# Part 1: Suite 077 Exact Rational Polynomial & Tree Checks (3*nu < T < 9*nu)
# ============================================================================

CODES_077_BLOKADY_J = """
50:0:23488
x x 60:0:28701 y 70:0:28537 x 60:0:34816 70:0:33294 x y 80:0:31604 x y 70:2267:36867 70:4306:39262 y 80:624:34452 84:244:34050 y x y 90:0:25093 80:3579:37324 y 90:0:30574 90:1107:33958 x y 90:0:31689 x 90:0:32076 92:4:33263 y x 90:1311:34483 95:183:33272 x y 90:2700:36106 90:4074:37714 y 90:5351:38916 100:0:33793
x y x y x y 50:0:31675 * y 50:1830:37983 50:3454:39902 * y x y 60:1624:37231 x 50:6423:43082 50:9399:46267 y x 60:4511:40317 y 70:0:34741 50:13681:50662 x 50:12382:49456 70:3531:38972 x y x 50:8019:44966 50:11011:48168 * y x 50:14009:51375 50:17014:54587 x 50:15592:53239 50:18612:56468 * y x y x y x y 70:2745:37736 50:16660:53844 y 70:5559:40735 70:6797:42190 x 70:6374:42005 80:3189:38067 y y x 80:1727:36045 90:0:31200 80:5916:40658 94:133:34024 x y 90:233:34703 70:13879:50512 y 80:11509:47219 50:30759:69432 y x y y x 90:427:34031 95:0:32902 90:4760:38811 x 90:5302:39744 90:8019:42627 y x y 100:0:32900 90:7450:41664 y 100:1440:36318 90:10145:45111 x 90:10739:45900 100:7026:43610 x y 80:17142:53205 50:36869:75941 y 80:22794:59230 50:43002:82467 x y x y 50:26256:64801 * y 50:32372:71325 50:33938:73162 * y x 50:40110:79737 50:46305:86330 50:49412:89962
"""


def _newton_coeffs(values: list) -> list:
    n = len(values) - 1
    v = values[:]
    out = []
    for j in range(n + 1):
        out.append(v[0])
        v = [(v[i + 1] - v[i]) / F(j + 1) for i in range(len(v) - 1)]
    a = [out[n]]
    for j in reversed(range(n)):
        a = [b - j * c for b, c in zip([out[j]] + a, a + [F(0)])]
    return a


def _certify_poly(fn, a: F, b: F, n: int = 3) -> F:
    return min(_newton_coeffs([fn((a + b * i) / (1 + i)) * (1 + i) ** n for i in range(n + 1)]))


def verify_077_rims_and_long_paths() -> dict:
    """Verify all exact rational polynomial and subdivision checks of 077-piec-srednica."""
    L0 = F(7, 2)
    E0 = F(1, 9)

    # 1. obrecze.py (odd rims)
    rim_polys = 0
    for k, vs, ss in [(1, F(2, 5), F(131, 100)), (2, F(3, 10), F(19, 20)), (3, F(1, 4), F(5, 6)), (0, F(1, 4), F(3, 5))]:
        r = F(1, k) if k else F(0)
        mu = F(3, 4) if k in (3, 0) else F(0)
        for v, s in product([F(0), vs], [F(0), ss]):
            for a, b, lo in [(F(0), F(1, 4), True), (F(1, 4), F(1, 2), True), (F(1, 2), F(3, 5), False)]:
                def data_rim(x):
                    w = 1 - x if lo else x
                    t = L0 - s + (x if k == 1 else F(0))
                    c = L0 - s - t + 2 * x * r * (1 - mu * w) + mu * ((2 - s + v) * x - s * (1 - w))
                    d = L0 - s + 1 + v
                    return (2 * x * (c - d * E0) + t * w * E0, (1 + w) * (c + t / 2) - d * (x + E0))
                for j in range(2):
                    assert _certify_poly(lambda x, jj=j: data_rim(x)[jj], a, b) >= 0
                    rim_polys += 1
    for l_val in (F(7, 2), F(5)):
        assert l_val * l_val + l_val + 9 <= F(35, 2) * (l_val - 2)
        assert 4 * l_val * F(3, 5) * F(3, 4) * F(9, 25) <= (l_val + L0) / 2 - F(5, 6)
    for s_val in (F(3, 5), F(131, 100)):
        assert (s_val - F(31, 10) ** 2 / 14 - F(3, 5) * F(31, 105) + s_val * F(31, 105)) * F(1, 8) <= F(3, 14) * F(12, 17) * (s_val - F(3, 5))
    assert (1 + F(29, 70)) * F(1, 8) * F(11, 8) < F(2, 7)

    # 2. blokady_j.py (75 rectangles for external side blocking)
    H1, E1, U1, q1 = F(1, 6), F(4, 49), F(7, 12), F(6, 5)
    types_77 = ((2, F(5, 4), F(1, 20)), (3, F(3, 2), F(21, 200)))

    def mass_77(z, k, m, o):
        return min(m, max(F(0), F(k, 2) * (L0 * (z - o / 2) - 1)))

    def test_quad_77(fn, l_pt: F, r_pt: F):
        a0 = fn(l_pt)
        a2 = fn(r_pt)
        a1 = 2 * fn((l_pt + r_pt) / 2) - (a0 + a2) / 2
        assert a0 >= 0 and a2 >= 0 and (a1 >= 0 or a1 * a1 <= a0 * a2)

    def knots_77(k, m, o):
        return {F(0), F(1), F(17, 50), 1 - E1, 1 - H1, 1 / L0 + o / 2, (1 + 2 * m / k) / L0 + o / 2}

    def test_side_77(x, y, p, h, d):
        assert d >= 0
        for k, m, o in types_77:
            pts = sorted(knots_77(k, m, o) | {y / (L0 + x)})
            for l_pt, r_pt in zip(pts, pts[1:]):
                eta = H1 if r_pt <= F(17, 50) else E1
                def score(z):
                    b_m = mass_77(z, k, m, o)
                    t_m = max(F(0), ((L0 + x) * z - y) / 2)
                    val = 1 - (1 + x) * z - h + p * t_m * (t_m + q1 * h) / L0 + d * (z * z / E1 + 1 - z)
                    loss = min(F(1), z + eta) - 2 * b_m * (z - (1 + b_m / k) / L0) + o * b_m
                    return val, val - loss
                test_quad_77(lambda z: score(z)[0], l_pt, r_pt)
                test_quad_77(lambda z: score(z)[1], l_pt, r_pt)

    def walk_77(it_tree, a, b, c, d) -> int:
        lbl = next(it_tree)
        if lbl == "*":
            assert b <= c
            return 0
        if lbl == "x":
            mid = (a + b) / 2
            return walk_77(it_tree, a, mid, c, d) + walk_77(it_tree, mid, b, c, d)
        if lbl == "y":
            mid = (c + d) / 2
            return walk_77(it_tree, a, b, c, mid) + walk_77(it_tree, a, b, mid, d)
        p_int, d0_int, d1_int = map(int, lbl.split(":"))
        p_fr = F(p_int, 100)
        assert 0 <= p_fr <= 1
        R_box = a * max(F(0), c - H1) + c * max(F(0), a - H1)
        for h_v, v_int in [(F(0), d0_int), (H1, d1_int)]:
            top = (L0 - 1 - q1) / L0 * (R_box + q1 * h_v)
            e_fr = F(v_int, 10**6)
            test_side_77(b, d, p_fr, h_v, e_fr)
            test_side_77(d, b, 1 - p_fr, h_v, top - e_fr)
        return 1

    for k, m, o in types_77:
        nds = sorted(knots_77(k, m, o))
        for l_pt, r_pt in zip(nds, nds[1:]):
            eta = H1 if r_pt <= F(17, 50) else E1
            def g_fn(z):
                return (1 - U1) * z + max(F(0), 1 - z - eta)
            test_quad_77(lambda z: 3 * g_fn(z) - (2 - z), l_pt, r_pt)
            test_quad_77(lambda z: F(9, 100) * (z * z / E1 + 1 - z) - mass_77(z, k, m, o) / m + g_fn(z), l_pt, r_pt)

    it77 = iter(CODES_077_BLOKADY_J.split())
    rects_77 = sum(walk_77(it77, *bx) for bx in [(F(0), H1, F(0), H1), (H1, U1, F(0), H1), (H1, U1, H1, U1)])
    assert next(it77, None) is None and rects_77 == 75

    # 3. rozszerzenie.py & wewnetrzne.py (2 * 2,016 = 4,032 path polynomial checks)
    path_polys = 0
    for cap_short, cap_long in ((F(57, 200), F(19, 100)), (F(1, 4), F(1, 6))):
        for short_flag in (True, False):
            if short_flag:
                mu, a_m, t0 = F(13, 20), F(5, 4), F(5, 8)
                cases_p = ((F(1, 2), F(0), F(0)), (F(1, 2), cap_short, F(0)), (F(1, 2), F(0), cap_short))
            else:
                mu, a_m, t0 = F(17, 20), F(3, 2), F(1, 2)
                cases_p = ((F(0), F(0), F(0)), (F(1, 3), F(0), F(0)), (F(1, 3), cap_long, F(0)), (F(1, 3), F(0), cap_long))
            for L_p, (K, O, r) in product((F(7, 2), F(5)), cases_p):
                for v in (F(0), F(1, 5) + O / 3):
                    for u in (F(0), F(1, 2) + v / 2 + 5 * O / 4):
                        def T_fn(x):
                            if short_flag:
                                return (L_p + F(7, 2)) / 2 - u - a_m * r + mu * x
                            return (L_p + F(7, 2)) / 2 - F(3, 5) - F(57, 100) * O - a_m * r
                        D_p = L_p - u + 1 + v
                        assert T_fn(F(0)) > 0 and T_fn(F(3, 5)) < 2 * L_p
                        assert 2 * F(3, 5) * (K + mu * (2 - u + v - K / 2)) <= T_fn(F(0))
                        assert 4 * L_p * F(3, 5) * mu * F(9, 49) <= T_fn(F(0))
                        assert 4 * L_p * F(3, 5) * t0 * mu * F(11, 25) <= T_fn(F(0))
                        nodes_p = [F(0), F(1, 5), F(7, 20), F(1, 2), F(3, 5)]
                        for low, high in zip(nodes_p, nodes_p[1:]):
                            ws = [
                                (lambda x: 1 - x) if high <= F(1, 2) else (lambda x: x),
                                (lambda x: F(1)) if high <= F(1, 5) else (lambda x: F(6, 5) - x),
                            ]
                            for w_fn in ws:
                                def c_fn(x):
                                    return L_p - u - a_m * r + 2 * x * K + mu * ((2 - u + v) * x - (1 - w_fn(x)) * u - 2 * w_fn(x) * x * K + O) - T_fn(x)
                                for z, b_v, t_v in ((F(0), F(0), F(1)), (E0, F(0), F(1)), (2 * E0, E0, F(1)), (2 * E0, E0, t0)):
                                    assert _certify_poly(lambda x: 2 * t_v * x * (c_fn(x) - D_p * z) + T_fn(x) * (w_fn(x) * z + b_v - (1 - t_v) ** 2 * x), low, high) >= 0
                                    path_polys += 1
                            w0 = ws[0]
                            def c0_fn(x):
                                return L_p - u - a_m * r + 2 * x * K + mu * ((2 - u + v) * x - (1 - w0(x)) * u - 2 * w0(x) * x * K + O) - T_fn(x)
                            assert _certify_poly(lambda x: (c0_fn(x) + (1 - t0 / 2) * T_fn(x)) * (w0(x) + F(1, 2)) - D_p * x, low, high) >= 0
                            path_polys += 1
        for O, r in [(F(0), F(0)), (cap_short, F(0)), (F(0), cap_short)]:
            u = F(3, 5) + F(17, 12) * O
            t = F(7, 2) - F(27, 40) * u - F(5, 4) * r
            p = F(14, 5)
            assert (u - (2 * t * p - p * p) / 14) / 8 <= F(3, 14) * O + F(3, 100) * r

    assert F(8, 5) - E0 - F(9, 7) >= F(1, 5)
    assert (F(17, 12) + F(29, 70) * F(57, 100)) / 8 <= F(3, 14)
    assert F(29, 70) * F(3, 2) / 8 <= F(63, 800)
    for z in [F(0), F(53, 100), F(73, 100), F(8, 9), F(1)]:
        theta = min(F(1), max(F(0), 5 * (z - F(53, 100))))
        H_z = F(1, 5) - F(4, 45) * theta
        b_z = 2 * F(5, 4) * (z - (1 + F(5, 8)) * F(2, 7)) - min(F(1), z + F(1, 9)) + 2 * (1 - H_z - z)
        assert b_z >= F(3, 50)
    for x, y in product((F(0), F(1, 5), F(3, 5)), repeat=2):
        R_xy = x * max(F(0), y - F(1, 5)) + y * max(F(0), x - F(1, 5))
        assert (x + y - 2 * (L0 - F(1, 4)) ** 2 / (9 * L0)) / 8 <= (1 - 1 / L0) * R_xy
    assert path_polys == 4032
    return {"rim_polys": rim_polys, "side_rects": rects_77, "path_polys": path_polys}


# ============================================================================
# Part 2: Suites 027 (108 leaves), 031_t9 (150 leaves), and 079 (1,568 leaves)
# ============================================================================

CASES_027 = (
    "triangle", "three", "threea", "threeb", "jj1_00", "jj2_00", "jj0_00",
    "jj0_01", "jj0_11", "jy0_00", "jy0_10", "yy0_00",
)
CASES_031 = (
    "jj0_00", "jj0_01", "jj0_11", "jy0_00", "jy0_10", "yy0_00",
    "jj1_00", "jj2_00",
)


def pattern_027(key: str):
    if key == "triangle":
        cycles = [(0, 3, 4, 5, 1), (1, 6, 7, 8, 2), (2, 9, 10, 11, 0)]
        order = [(0, 1), (1, 2)]
        special = [0]
    elif key.startswith("three"):
        cycles = [(0, 4, 3, 5, 1), (1, 6, 9, 7, 2), (2, 8, 0, 10, 3)]
        if key != "three":
            cycles[1:] = [(1, 6, 0, 7, 2), (2, 8, 9, 10, 3)]
        first = 2 if key == "threeb" else 1
        order = [(first, 3 - first)]
        special = [first]
    else:
        cycles = [(0, 2, 3, 4, 1)]
        case, flips = key.split("_")
        if case in ("jj1", "jj2"):
            cycles.extend([(5, 0, 6, 1, 7), (8, 9, 10, 11, 12)])
        else:
            cycles.append((5, 0, 6, 7, 8) if case[0] == "j" else (5, 6, 0, 7, 8))
            cycles.append((9, 1, 10, 11, 12) if case[1] == "j" else (9, 10, 1, 11, 12))
        order = [(c[4], c[0]) if s == "1" else (c[0], c[4]) for c, s in zip(cycles[1:], flips)]
        special = [i for i, _ in order]
    colors = {}
    first_colors = [0, int(key.startswith("j")), int(key.startswith(("jj0", "jj1")))]
    for cycle, bit in zip(cycles, first_colors):
        for j, i in enumerate(cycle):
            color = bit ^ (j % 2)
            assert colors.setdefault(i, color) == color
    assert set(colors) == set(range(len(colors)))
    return cycles, colors, order, special


def cases_034(count: int):
    yield "inner0"
    yield from ("head0", "head1", "joint0", "joint1")
    for pos, side in product(("middle", "far"), ("0", "1")):
        for mode in (("j0", "j1", "y0") if count <= 5 else ("",)):
            yield pos + side + mode
    if count == 5:
        for first, last in product(("j0", "j1", "y0"), repeat=2):
            if first[0] <= last[0]:
                yield "outer0" + first + last
                if first[0] < last[0]:
                    yield "outer1" + first + last
    elif count >= 6:
        yield "dual0"


def pattern_034(key: str):
    name = key.rstrip("01jy")
    args = key[len(name):]
    side = "0" if name == "joint" else args[0]
    first = 1 if side == "0" else 2
    order = [(first, 3 - first)]
    colors = {i: 0 for i in range(4)}
    cycles = []

    def new(bit: int) -> int:
        i = len(colors)
        colors[i] = bit
        return i

    y = [None] * 3
    if name in ("inner", "head"):
        y[0] = 3
    if name in ("inner", "far"):
        y[2] = 0
    if name in ("head", "middle"):
        y[1] = 0
    for i, mid in enumerate(y):
        cycles.append((i, new(1), new(0) if mid is None else mid, new(1), i + 1))

    def blocked(v: int, mode: str):
        if mode[0] == "j":
            return new(1), v, new(1), new(0), new(1)
        return new(0), new(1), v, new(1), new(0)

    if name == "joint":
        cycles.append((new(1), 0, new(1), 3, new(1)))
        flips = args
    elif name in ("middle", "far"):
        cycles.append(blocked(3, args[1:]))
        flips = args[2:]
    elif name == "outer":
        cycles.extend((blocked(0, args[1:3]), blocked(3, args[3:5])))
        flips = args[2] + args[4]
    else:
        assert name in ("inner", "head")
        flips = ""
    for c, bit in zip(cycles[3:], flips, strict=True):
        order.append((c[4], c[0]) if bit == "1" else (c[0], c[4]))
    return cycles, colors, order, [a for a, _ in order]


def verify_027_trees(trees_027: dict, mutate_027: bool = False) -> Counter:
    """Verify all 108 leaves of 027-trzy-pieciokaty with strict equality-rigidity checks."""
    SCALE = 10**14
    GRID = 10_000
    ROW = 2 * GRID
    assert set(trees_027) == set(CASES_027)
    totals = Counter()

    for key in CASES_027:
        cycles, colors, order, special = pattern_027(key)
        p = len(colors)
        q_idx, n = p + 1, p + 2
        colors[p], colors[q_idx] = 0, 1

        def check_leaf(rows, bounds):
            coeff = Counter()

            def d(i, j, v):
                assert 0 <= i < n and 0 <= j < n
                if i != j:
                    coeff[min(i, j), max(i, j)] += v

            def t(i, v):
                d(p, q_idx, v)
                d(i, q_idx - colors[i], -v)

            def ell(i, v):
                d(i, p + colors[i], v)

            def h(i, v):
                ell(i, v)
                t(i, -v)

            def x(i, v):
                ell(i, v)
                t(i, v)

            def perim(c, v):
                for i, j in zip(c, c[1:] + c[:1]):
                    d(i, j, v)

            target_num = 120 if mutate_027 else 121
            for cyc in cycles:
                perim(cyc, SCALE)
            d(p, q_idx, -target_num * SCALE // 10)
            coeff[-1, -1] -= target_num * SCALE // 10

            for weight, code, *args in rows:
                assert type(weight) is int and weight >= 0
                assert all(type(a) is int for a in args)
                v = -weight
                w = v * ROW
                if code == "m":
                    assert len(args) == n and min(args) >= 0
                    for i, j in combinations(range(n), 2):
                        d(i, j, 4 * v * args[i] * args[j])
                    d(p, q_idx, -v * sum(args) ** 2)
                    coeff[-1, -1] -= v * sum(args) ** 2
                elif code == "t":
                    i, j, r = args
                    d(i, j, w); d(i, r, -w); d(j, r, -w)
                elif code == "d":
                    i, j = args
                    d(i, j, w); d(p, q_idx, -w)
                elif code == "n":
                    i, j = args
                    d(i, j, -w)
                elif code == "c":
                    i, = args
                    x(i, w); d(p, q_idx, -w)
                elif code == "s":
                    assert key in ("jj0_00", "jj0_11", "yy0_00")
                    x(1, w); x(0, -w)
                elif code == "r":
                    i, j = args
                    assert (i, j) in order
                    x(j, w); x(i, -w)
                elif code == "w":
                    r, = args
                    c = cycles[r]
                    perim(c, 2 * w); d(p, q_idx, -2 * w)
                    for i, j in combinations(c, 2):
                        d(i, j, -w)
                elif code in ("o", "p", "a"):
                    i, j, *rest = args
                    assert colors[i] != colors[j]
                    d(i, j, w); d(p, q_idx, -w); t(i, w)
                    if code == "o":
                        h(j, -14_360 * v)
                    elif code == "p":
                        ell(i, -8_720 * v)
                    else:
                        z, = rest
                        assert (i, z, 1) in bounds
                        t(j, (ROW - 2 * z) * v)
                        h(j, -min(2 * z, z + 4360) * v)
                elif code == "l":
                    i, j, z = args
                    assert colors[i] == colors[j] and (i, z, 0) in bounds
                    d(i, j, w); ell(i, -w); ell(j, -w)
                    t(j, 2 * z * v); h(j, max(0, z - 4360) * v)
                elif code == "b":
                    i, z, upper_b = args
                    assert (i, z, upper_b) in bounds
                    sgn = 1 if upper_b else -1
                    x(i, sgn * w); d(p, q_idx, -sgn * 2 * z * v)
                else:
                    raise AssertionError(f"Unknown 027 row: {code}")

            k_val = coeff.pop((-1, -1))
            constant = coeff.pop((p, q_idx))
            upper = constant + sum(max(0, v) for v in coeff.values())
            if 1000 * upper + 101 * max(0, k_val) <= 0:
                assert 1000 * upper + 101 * max(0, k_val) < 0
                return "diam_strict"
            s = special[0]
            proj = {i: s if i in special else p + colors[i] for i in colors}
            error, reduced = Counter(), Counter()
            for (i, j), v in coeff.items():
                a, b = proj[i], proj[j]
                if a == j:
                    error[i] += v
                elif b == i:
                    error[j] += v
                else:
                    if i != a:
                        error[i] += abs(v)
                    if j != b:
                        error[j] += abs(v)
                    if a != b:
                        reduced[min(a, b), max(a, b)] += v
            assert all(v <= 0 for v in error.values())
            # Every cycle vertex i in 0..p-1 outside s has strictly negative error[i] < 0!
            assert all(error[i] < 0 for i in range(p) if i != s)
            alpha = reduced[s, p]
            assert alpha == reduced[s, q_idx] and alpha > 0
            assert 20 * (constant + reduced[p, q_idx]) + 21 * alpha == 0
            assert 20 * k_val + 121 * alpha == 0
            return "proj_strict"

        def walk(node, bounds):
            if isinstance(node[0], list):
                return Counter([check_leaf(node, bounds)])
            i, z, left, right = node
            assert type(i) is int and type(z) is int and 0 <= i < p and 0 <= z <= GRID
            return walk(left, bounds + [(i, z, 1)]) + walk(right, bounds + [(i, z, 0)])

        totals += walk(trees_027[key], [])

    assert totals["diam_strict"] == 96 and totals["proj_strict"] == 12
    assert totals.total() == 108
    return totals


def verify_031_t9_trees(trees_031: dict, d_min: F = F(141, 70756)) -> Counter:
    """Verify all 150 leaves of 031-blokady at t = 9 and strictness under delta >= 141/70756."""
    SCALE = 10**17
    GRID = 10_000
    ROW = 2 * GRID
    K = (-1, -1)
    DELTA = (-2, -2)
    count = 9
    L = F(3 * count + 1, count - 1)
    factor = F(2, 5)
    h_limit = 401
    h3 = 3380
    assert set(trees_031) == set(CASES_031)
    totals = Counter()

    def by_diameter_strict(coeff, p, q_idx) -> bool:
        std_up = (
            101 * max(0, coeff[K])
            + 2000 * max(0, coeff[DELTA])
            + 1000 * coeff[p, q_idx]
            + 1000 * sum(max(0, v) for ij, v in coeff.items() if ij not in (K, DELTA, (p, q_idx)))
        )
        if std_up > 0:
            return False
        strict_up = (
            101 * max(0, coeff[K])
            + (F(2000) * coeff[DELTA] if coeff[DELTA] > 0 else F(1000) * d_min * coeff[DELTA])
            + 1000 * coeff[p, q_idx]
            + 1000 * sum(max(0, v) for ij, v in coeff.items() if ij not in (K, DELTA, (p, q_idx)))
        )
        assert strict_up < 0
        return True

    def by_projection_strict(coeff, p, q_idx, colors, special) -> bool:
        s = special[0]
        proj = {i: s if i in special else p + colors[i] for i in colors}
        error, reduced = Counter(), Counter()
        for (i, j), v in coeff.items():
            if (i, j) in (K, DELTA):
                continue
            a, b = proj[i], proj[j]
            if a == j:
                error[i] += v
            elif b == i:
                error[j] += v
            else:
                if i != a:
                    error[i] += abs(v)
                if j != b:
                    error[j] += abs(v)
                if a != b:
                    reduced[min(a, b), max(a, b)] += v
        alpha, beta = reduced[s, p], reduced[s, q_idx]
        for other in special[1:]:
            if colors[s] != colors[other]:
                error[other] += abs(alpha - beta)
                alpha = beta = F(alpha + beta, 2)
                break
        ok = (
            coeff[DELTA] <= 0
            and all(v <= 0 for v in error.values())
            and alpha == beta and alpha >= 0
            and reduced[p, q_idx] + (1 + 1 / (4 * L)) * alpha == 0
            and coeff[K] + (L + 1 + 1 / (4 * L)) * alpha == 0
        )
        if ok:
            assert coeff[DELTA] < 0
        return ok

    for key in CASES_031:
        cycles, colors, order, special = pattern_027(key)
        p = len(colors)
        q_idx, n = p + 1, p + 2
        colors[p], colors[q_idx] = 0, 1

        def check_leaf(rows, bounds):
            coeff = Counter()

            def d(i, j, v):
                assert 0 <= i < n and 0 <= j < n
                if i != j:
                    coeff[min(i, j), max(i, j)] += v

            def t(i, v):
                d(p, q_idx, v); d(i, q_idx - colors[i], -v)

            def ell(i, v):
                d(i, p + colors[i], v)

            def h(i, v):
                ell(i, v); t(i, -v)

            def x(i, v):
                ell(i, v); t(i, v)

            def premium(z_val: F, v):
                assert z_val >= 2
                d(p, q_idx, v / (4 * z_val))
                coeff[K] += v * (z_val + 1 + 1 / (4 * z_val))

            def excess(c, v):
                for i, j in zip(c, c[1:] + c[:1]):
                    d(i, j, v)
                d(p, q_idx, -4 * v)

            for cyc in cycles:
                excess(cyc, SCALE * ROW)
            premium(L, -(len(cycles) - 1) * SCALE * ROW)
            coeff[DELTA] -= (count - len(cycles)) * SCALE * ROW

            for weight, code, *args in rows:
                assert type(weight) is int and weight >= 0
                assert all(type(a) is int for a in args)
                v = -weight
                w = v * ROW
                if code == "m":
                    assert len(args) == n and min(args) >= 0
                    for i, j in combinations(range(n), 2):
                        d(i, j, 4 * w * args[i] * args[j])
                    d(p, q_idx, -w * sum(args) ** 2)
                    coeff[K] -= w * sum(args) ** 2
                elif code == "t":
                    i, j, r = args
                    d(i, j, w); d(i, r, -w); d(j, r, -w)
                elif code == "d":
                    i, j = args
                    d(i, j, w); d(p, q_idx, -w)
                elif code == "n":
                    i, j = args
                    d(i, j, -w)
                elif code == "c":
                    i, = args
                    x(i, w); d(p, q_idx, -w)
                elif code == "H":
                    i, = args
                    h(i, w); d(p, q_idx, -20 * h_limit * v)
                elif code == "q":
                    coeff[K] -= w
                elif code == "k":
                    coeff[K] += w; d(p, q_idx, -2020 * v)
                elif code == "dn":
                    coeff[DELTA] -= w
                elif code == "du":
                    coeff[DELTA] += w; d(p, q_idx, -2 * w)
                elif code == "tm":
                    coeff[DELTA] += count * w; premium(L, -w)
                elif code == "cmin":
                    r, = args
                    coeff[DELTA] += (count - 1) * w; excess(cycles[r], -w)
                elif code == "s":
                    assert key in ("jj0_00", "jj0_11", "yy0_00")
                    x(1, w); x(0, -w)
                elif code == "r":
                    i, j = args
                    assert (i, j) in order
                    x(j, w); x(i, -w)
                elif code in ("e", "w", "dd"):
                    r, = args
                    c = cycles[r]
                    if code == "e":
                        excess(c, w)
                        for i in c:
                            h(i, -w)
                    elif code == "w":
                        excess(c, 2 * w); d(p, q_idx, 6 * w)
                        for i, j in combinations(c, 2):
                            d(i, j, -w)
                    else:
                        excess(c, w); coeff[DELTA] += w; premium(L, -w)
                elif code == "g":
                    r, y = args
                    assert y >= 4
                    c = cycles[r]
                    excess(c, 2 * w)
                    for i in c:
                        h(i, (y - 4) * w // 2)
                    coeff[K] -= (y + 1) ** 2 * w // 4
                    d(p, q_idx, -w // 4)
                elif code in ("delta", "sup", "gamma"):
                    if code == "gamma":
                        y, = args
                        z_v = F(y, 20)
                    else:
                        i, y = args
                        z_v = L if code == "delta" else F(y, 20)
                        r_v = F(y, 20) if code == "delta" and y else factor * (z_v - 2)
                        assert 0 < r_v <= factor * (z_v - 2)
                        h(i, r_v * w); ell(i, -r_v * (1 + r_v) * w / z_v)
                    premium(L, w); premium(z_v, -w); coeff[DELTA] -= w
                elif code in ("o", "p", "a"):
                    i, j, *rest = args
                    assert colors[i] != colors[j]
                    d(i, j, w); d(p, q_idx, -w); t(i, w)
                    if code == "o":
                        h(j, -10 * (1000 + h_limit) * v)
                    elif code == "p":
                        ell(i, -20 * h_limit * v)
                    else:
                        z_b, = rest
                        assert (i, z_b, 1) in bounds
                        t(j, (ROW - 2 * z_b) * v); h(j, -min(2 * z_b, z_b + 4360) * v)
                elif code == "l":
                    i, j, z_b = args
                    assert colors[i] == colors[j] and (i, z_b, 0) in bounds
                    d(i, j, w); ell(i, -w); ell(j, -w)
                    t(j, 2 * z_b * v); h(j, max(0, z_b - 4360) * v)
                elif code == "rev":
                    i, j, z_b = args
                    assert (i, z_b, 0) in bounds
                    near, far = 14_020, min(ROW, ROW + 4010 - z_b)
                    if colors[i] != colors[j]:
                        near, far = far, near
                    d(i, p + colors[j], w); d(i, j, -w)
                    t(j, -near * v); ell(j, -far * v)
                elif code in ("H3", "o3", "p3", "a3", "l3", "rv1", "rv2"):
                    if code == "H3":
                        i, = args
                        h(i, w); d(p, q_idx, -2 * h3 * v)
                        continue
                    i, j, *rest = args
                    if code == "l3":
                        z_b, = rest
                        assert colors[i] == colors[j] and (i, z_b, 0) in bounds
                        d(i, j, w); ell(i, -w); ell(j, -w)
                        t(j, 2 * z_b * v); h(j, max(0, z_b - h3) * v)
                    elif code in ("rv1", "rv2"):
                        low, high = rest
                        assert low == 0 or (i, low, 0) in bounds
                        assert high == GRID or (i, high, 1) in bounds
                        near = min(2 * high, high + h3)
                        far = min(ROW, ROW + h3 - low)
                        d(i, p + colors[j], w); d(i, j, -w)
                        if code == "rv1":
                            if colors[i] != colors[j]:
                                near, far = far, near
                            t(j, -near * v); ell(j, -far * v)
                        else:
                            assert colors[i] != colors[j]
                            t(j, -(ROW + 2 * min(high, h3)) * v); h(j, -near * v)
                    else:
                        assert colors[i] != colors[j]
                        d(i, j, w); d(p, q_idx, -w); t(i, w)
                        if code == "o3":
                            h(j, -(GRID + h3) * v)
                        elif code == "p3":
                            ell(i, -2 * h3 * v)
                        else:
                            z_b, = rest
                            assert (i, z_b, 1) in bounds
                            t(j, (ROW - 2 * z_b) * v); h(j, -min(2 * z_b, z_b + h3) * v)
                elif code == "b":
                    i, z_b, upper_b = args
                    assert (i, z_b, upper_b) in bounds
                    sgn = 1 if upper_b else -1
                    x(i, sgn * w); d(p, q_idx, -sgn * 2 * z_b * v)
                else:
                    raise AssertionError(f"Unknown 031 row: {code}")

            if by_diameter_strict(coeff, p, q_idx):
                return "diam_strict"
            if by_projection_strict(coeff, p, q_idx, colors, special):
                return "proj_strict"
            w_f = SCALE * ROW // 5000
            for i in range(p):
                if i not in special:
                    ell(i, w_f)
            premium(L, w_f)
            h(special[0], -w_f)
            for other in special[1:]:
                d(special[0], other, w_f)
            coeff[DELTA] += w_f
            assert by_diameter_strict(coeff, p, q_idx)
            return "diam_F_strict"

        def walk(node, bounds):
            if isinstance(node[0], list):
                return Counter([check_leaf(node, bounds)])
            i, z_b, left, right = node
            assert type(i) is int and type(z_b) is int and 0 <= i < p and 0 <= z_b <= GRID
            upper_b = [(i, z_b, 1)] + [(b_v, z_b, 1) for a_v, b_v in order if i == a_v]
            lower_b = [(i, z_b, 0)] + [(a_v, z_b, 0) for a_v, b_v in order if i == b_v]
            return walk(left, bounds + upper_b) + walk(right, bounds + lower_b)

        totals += walk(trees_031[key], [])

    assert totals.total() == 150
    return totals


def verify_079_trees(trees_079: dict) -> Counter:
    """Verify all 1,568 leaves of 079-piec-krotkie with strict box and R + 10**10 * E <= 0 checks."""
    cases_79 = list(CASES_027[1:]) + list(cases_034(5))[3:]
    assert len(cases_79) == 34 and set(trees_079) == set(cases_79)
    SCALE = 10**14
    GRID = 10_000
    intervals = [(0, 20), (20, 45), (45, 80), (80, 150)]
    totals = Counter()

    for key in cases_79:
        assert len(trees_079[key]) == 4
        for (lo, hi), tree in zip(intervals, trees_079[key], strict=True):
            cycles, colors, order, special = (
                pattern_027(key) if key in CASES_027 else pattern_034(key)
            )
            p = len(colors)
            q_idx, n = p + 1, p + 2
            colors[p], colors[q_idx] = 0, 1
            low, high = F(lo, 100), F(hi, 100)
            A, B = low + F(7, 2), high + F(7, 2)
            H = 1 / (2 * A - 1)
            U = (1 + H) / 2
            if hi == 150:
                slope = (2 * A + 1) * (1 - (2 * A - 1) / 20)
                const = F(1, 20)
            else:
                slope = 1 + (4 * A * B + 1) / (2 * (A + B))
                const = 1 / (2 * (A + B))

            def check_leaf(rows, bounds):
                C = Counter()

                def u(w): C["u"] += w
                def M(w): C["M"] += w
                def V_c(w): C["v"] += w
                def z(i, w):
                    assert 0 <= i < n
                    if i < p:
                        C[i] += w

                def d(i, j, w):
                    assert 0 <= i < n and 0 <= j < n
                    if i != j:
                        if min(i, j) == p:
                            u(w)
                        else:
                            C[min(i, j), max(i, j)] += w

                def ell(i, w): d(i, p + colors[i], w)
                def t(i, w): u(w); d(i, q_idx - colors[i], -w)
                def h(i, w): ell(i, w); t(i, -w)
                def x(i, w): ell(i, w); t(i, w)
                def excess(c, w):
                    for i, j in zip(c, c[1:] + c[:1]):
                        d(i, j, w)
                    u(-4 * w)

                def interval(i, a_b, b_b):
                    assert 0 <= i < p
                    assert a_b == 0 or (i, a_b, 0) in bounds
                    assert b_b == GRID or (i, b_b, 1) in bounds
                    return F(a_b, GRID), F(b_b, GRID)

                def ell_max(b_v): return min(b_v, (b_v + H) / 2)
                def dist_bounds(i, bit, a_v, b_v):
                    if bit == colors[i]:
                        return a_v / 2, ell_max(b_v)
                    return 1 - b_v / 2, min(F(1), 1 - (a_v - H) / 2)

                for cyc in cycles:
                    excess(cyc, SCALE)
                M(-(len(cycles) - 1) * SCALE)

                for wt, code, *args in rows:
                    assert type(wt) is int and wt > 0
                    w = -wt
                    if code in ("min", "max"):
                        name, *idx = args
                        assert all(type(i) is int for i in idx)
                        sgn = w if code == "max" else -w
                        if name == "d": d(*idx, sgn)
                        elif name == "z": z(*idx, sgn)
                        elif name == "M": M(sgn)
                        elif name == "v": V_c(sgn)
                        else: raise AssertionError(name)
                        if code == "max":
                            u(-w * H if name == "M" else -w)
                    elif code == "t":
                        i, j, r = args
                        d(i, j, w); d(i, r, -w); d(j, r, -w)
                    elif code == "c":
                        i, = args; x(i, w); u(-w)
                    elif code == "h":
                        i, = args; h(i, w); M(-w)
                    elif code == "r":
                        i, j = args; assert (i, j) in order; x(j, w); x(i, -w)
                    elif code == "s":
                        assert key in ("jj0_00", "jj0_11", "yy0_00"); x(1, w); x(0, -w)
                    elif code in ("b1", "b2", "b3", "zh", "zl", "vh", "vl"):
                        i, = args
                        if code in ("b1", "zh", "zl"):
                            a_v = F(3, 2) if code == "b1" else high if code == "zh" else low
                            sgn = -w if code == "zl" else w
                            z(i, sgn); h(i, -a_v * sgn)
                        elif code == "b2":
                            z(i, w); V_c(-w)
                        else:
                            a_v = F(3, 2) if code == "b3" else high if code == "vh" else low
                            sgn = -w if code == "vl" else w
                            V_c(sgn); z(i, -sgn); M(-a_v * sgn); h(i, a_v * sgn)
                    elif code in ("b4", "Vh", "Vl"):
                        a_v = F(3, 2) if code == "b4" else high if code == "Vh" else low
                        sgn = -w if code == "Vl" else w
                        V_c(sgn); M(-a_v * sgn)
                    elif code in ("b5", "b6"):
                        assert code == "b5" or hi < 150
                        sgn = w if code == "b5" else -w
                        V_c(sgn); M(3 * sgn); u(-F(sgn, 2))
                    elif code == "ll":
                        i, j = args; z(i, w); z(j, -w); d(i, j, -2 * high * w)
                    elif code in ("o3", "p3", "px", "px1"):
                        i, j, *rest = args
                        assert colors[i] != colors[j]
                        d(i, j, w); u(-w); t(i, w)
                        if code == "o3": h(j, -w * U)
                        elif code == "p3": ell(i, -w * H)
                        else:
                            if code == "px":
                                assert any(i == c[2] for c in cycles)
                            else:
                                r_b, = rest
                                assert (i, r_b, 1) in bounds and 2 * r_b <= GRID
                            ell(i, -F(4 * w, 49))
                    elif code in ("e", "w", "j", "a", "nE"):
                        i, = args
                        c = cycles[i]
                        if code == "e":
                            excess(c, w)
                            for a_v in c: h(a_v, -w)
                        elif code == "w":
                            excess(c, 2 * w); u(6 * w)
                            for a_v, b_v in combinations(c, 2): d(a_v, b_v, -w)
                        elif code == "nE":
                            excess(c, -w)
                        else:
                            excess(c, 2 * w)
                            for a_v in c:
                                h(a_v, F(3 * w, 2))
                                if code == "j": z(a_v, w)
                            M(-F(7 * w, 2))
                            if code == "j": V_c(-w)
                    elif code == "G":
                        for c in cycles:
                            excess(c, -w)
                            for a_v in c: h(a_v, w)
                        M(-F(7 * w, 3))
                    elif code == "y":
                        i, = args; assert any(c[2] == i for c in cycles)
                        x(i, w); M(-F(7 * w, 3))
                    elif code == "C":
                        i, j = args; r_v = F(j, 14); assert r_v > 0
                        h(i, 7 * w); u(-r_v * w); t(i, r_v * w); ell(i, -w / r_v)
                    elif code in ("m", "aM"):
                        assert len(args) == n and min(args) >= 0
                        mass = [(i, F(a_v, sum(args))) for i, a_v in enumerate(args) if a_v]
                        assert mass
                        fac = 64 if code == "m" else 4
                        for (i, a_v), (j, b_v) in combinations(mass, 2):
                            d(i, j, fac * w * a_v * b_v)
                        if code == "m":
                            for i, a_v in mass: z(i, 8 * w * a_v)
                            u(-F(63 * w, 4)); M(-F(7 * w, 2)); V_c(-w)
                        else:
                            u(-w + w * const / slope); M(-w / slope)
                    elif code == "b":
                        i, r_b, upper_b = args
                        assert (i, r_b, upper_b) in bounds
                        sgn = w if upper_b else -w
                        x(i, sgn); u(-F(r_b * sgn, GRID))
                    elif code == "l3":
                        i, j, r_b = args
                        assert colors[i] == colors[j]
                        a_v, _ = interval(i, r_b, GRID)
                        d(i, j, w); ell(i, -w); ell(j, -w)
                        t(j, a_v * w); h(j, max(F(0), (a_v - H) / 2) * w)
                    elif code == "a3":
                        i, j, r_b = args
                        assert colors[i] != colors[j]
                        _, b_v = interval(i, 0, r_b)
                        d(i, j, w); u(-w); t(i, w); t(j, (1 - b_v) * w); h(j, -ell_max(b_v) * w)
                    elif code in ("rv1", "rv2"):
                        i, j, r_b, s_b = args
                        a_v, b_v = interval(i, r_b, s_b)
                        near, far = ell_max(b_v), min(F(1), 1 - (a_v - H) / 2)
                        d(i, p + colors[j], w); d(i, j, -w)
                        if code == "rv2":
                            assert colors[i] != colors[j]
                            h(j, -near * w); t(j, -(1 + min(b_v, H)) * w)
                        else:
                            if colors[i] != colors[j]:
                                near, far = far, near
                            t(j, -near * w); ell(j, -far * w)
                    elif code == "pp":
                        s_i, c_i, j, sgn, r1, r2, r3, r4, r5 = args
                        assert sgn in (-1, 1)
                        bit = colors[j]
                        a_v = dist_bounds(s_i, bit, *interval(s_i, r1, r2))[0]
                        b_v = dist_bounds(c_i, bit, *interval(c_i, r3, r4))[0]
                        near = ell_max(interval(j, 0, r5)[1])
                        assert max(a_v, b_v) > 0
                        d(j, s_i, w * sgn); d(p + bit, s_i, -w * sgn)
                        d(j, c_i, -w * sgn); d(p + bit, c_i, w * sgn)
                        d(s_i, c_i, -2 * near * w / max(a_v, b_v))
                    elif code == "pp2":
                        s_i, a_i, b_i, r1, r2, r3, r4 = args
                        bit = colors[a_i]
                        assert colors[b_i] == bit
                        dom = interval(s_i, r1, r2)
                        far = dist_bounds(s_i, 1 - bit, *dom)[1]
                        l_v, r_v = dist_bounds(s_i, bit, *dom)
                        top = min(F(1), r_v + ell_max(interval(a_i, 0, r3)[1]))
                        bot = max(F(0), l_v - ell_max(interval(b_i, 0, r4)[1]))
                        d(s_i, a_i, w); d(s_i, b_i, -w); d(a_i, b_i, -far * w)
                        t(b_i, -top * w); t(a_i, bot * w)
                    else:
                        raise AssertionError(f"Unknown 079 row: {code}")

                upper = C["u"] + sum(max(F(0), v) * (H if j == "M" else F(1)) for j, v in C.items() if j != "u")
                if upper <= 0:
                    assert upper < 0
                    return "box_strict"
                eps = SCALE // 10_000
                for i in range(p):
                    if i in special:
                        M(eps); h(i, -eps); d(i, special[0], eps)
                    else:
                        ell(i, eps)
                norm = sum(abs(v) for j, v in C.items() if not isinstance(j, str))
                assert 5 * norm <= eps
                verts = [(1 / (6 + 2 * b_v), b_v / (6 + 2 * b_v)) for b_v in [low, high]]
                if high == F(3, 2):
                    verts.append((F(1, 20), F(3, 40)))
                bits = {colors[i] for i in special}
                ends = [0] if len(bits) == 2 else [0, 2 * bits.pop() - 1]
                for m_v, v_v in verts:
                    for sgn in ends:
                        diff = sgn * (1 - m_v)
                        ds = ((1 + m_v + diff) / 2, (1 + m_v - diff) / 2)
                        res = C["u"] + m_v * C["M"] + v_v * C["v"] + v_v * sum(C[i] for i in special)
                        for pair_k, coeff_v in C.items():
                            if not isinstance(pair_k, tuple):
                                continue
                            i, j = pair_k
                            if i in special and j in special:
                                continue
                            if i in special:
                                res += coeff_v * ds[colors[j]]
                            elif j in special:
                                res += coeff_v * ds[colors[i]]
                            elif colors[i] != colors[j]:
                                res += coeff_v
                        assert res <= 0
                return "proj_E_strict"

            def walk(node, bounds):
                if isinstance(node[0], list):
                    return Counter([check_leaf(node, bounds)])
                i, r_b, left, right = node
                assert type(i) is int and type(r_b) is int and 0 <= i < p and 0 <= r_b <= GRID
                return walk(left, bounds + [(i, r_b, 1)]) + walk(right, bounds + [(i, r_b, 0)])

            totals += walk(tree, [])

    assert totals["box_strict"] == 1375 and totals["proj_E_strict"] == 193
    assert totals.total() == 1568
    return totals


# ============================================================================
# Part 3: Linear-Form Suites 043_t9 (9,614), 060 (608), and 064 (1,490)
# ============================================================================

class VForm(dict):
    """Exact rational sparse linear form over coordinates 0..35."""

    def __neg__(self):
        return VForm(((i, -x) for i, x in self.items()))

    def __add__(self, b):
        if b == 0:
            return self
        y = VForm(self)
        for i, t in b.items():
            nv = y.get(i, F(0)) + t
            if nv != 0:
                y[i] = nv
            elif i in y:
                del y[i]
        return y

    __radd__ = __add__

    def __sub__(self, b):
        return self + (-b)

    def __mul__(self, r):
        if r == 0:
            return VForm()
        return VForm(((i, t * r) for i, t in self.items()))

    __rmul__ = __mul__

    def __truediv__(self, r):
        return self * (F(1) / r)


def _q1000(n: int) -> F:
    return F(n, 1000)


HALF = F(1, 2)


@lru_cache(None)
def _width_036(z: F, H: F, base_int: int, top_int: int, opt: bool) -> F:
    out = F(10)
    beta = (z - 2) * (1 - H)
    for j in range(base_int, top_int):
        a = _q1000(j + 1)
        gap = HALF - a
        alpha = min(beta, (z - 2) * max(F(0), 2 * _q1000(j) - (H if opt else F(0))))
        b = min(a, max(F(0), gap - alpha / 2))
        y = max(F(0), gap - b - beta / 2)
        out = min(out, max(F(0), gap - b - y) ** 2 + alpha * b + beta * y)
    return out


def _cost_043(z: F, r: F) -> F:
    return r * (1 + r + (1 - 2 * (1 + r) / z) ** 2 / 8)


def pack_vform(row: VForm) -> tuple:
    """Represent exact rational VForm as (common_den, ((coord, scaled_int_num), ...))."""
    if not row:
        return (1, ())
    den = lcm(*(v.denominator for v in row.values()))
    items = tuple((k, v.numerator * (den // v.denominator)) for k, v in row.items())
    return (den, items)


class Model043Nine:
    """Exact rational checker for 043-wybor at t = 9 (24 trees, 9,614 leaves) with strict delta >= 141/70756 check."""

    def __init__(self, base_int: int, top_int: int, H: F, mode: str, d_min: F = F(141, 70756)):
        self.mode = mode
        self.d_min = d_min
        self.extra = []
        base = _q1000(base_int)
        top = _q1000(top_int)
        self.lo = base
        self.H = H
        count = 9
        L = self.L = F(3 * count + 1, count - 1)
        self.n = 35
        V0 = [VForm({i: F(1)}) for i in range(self.n)]
        D, k, U = self.D, self.k, self.U = V0[-3:]
        self.h = h = V0[:4]
        self.l = l = V0[4:8]
        self.t = t = [a - b for a, b in zip(l, h)]
        self.M = M = (L + 1 + 1 / (4 * L)) * k + U / (4 * L)
        self.b = []
        add = self.b.append
        self.true_c = -2 * M - (count - 3) * D
        self.mins = [F(0)] * 4
        self.maxs = [(1 + H) / 2] * 4
        add(count * D - M)
        add(k - _q1000(66) * U)
        add(M - _q1000(372) * U)
        add(M - H * U if H < _q1000(330) else _q1000(226) * U - M)
        add(h[1] - h[0])
        if mode == "dd":
            add(h[2] - h[1])
            add(h[2] - h[3])
        self.edges = []
        self.Z = [F(13, 5), F(29, 10), F(16, 5), L, F(18, 5), F(4), F(9, 2), F(5), F(6), F(7), F(9)]
        self.anchors = []
        for z in self.Z:
            dz = D + (z + 1 + 1 / (4 * z)) * k + U / (4 * z) - M
            add(-dz)
            if base * 2 > H:
                r = min(3 * (z - 2) * (2 * base - H) / 8, (z - 2) * (1 - H) / 4)
                T = [(1 + r) * a - z * b + (z / r + 8 / (3 * (z - 2))) * dz for a, b in zip(l, h)]
                self.anchors.append(T)
                self.extra.append((z, r, (z / r + 8 / (3 * (z - 2))) * dz))
                for a in T:
                    add(-a)
            if top < HALF:
                for bound in (True, False):
                    m0 = _width_036(z, H, base_int, top_int, bound)
                    add(m0 * U - z * dz - (F(0) if bound else (z - 2) * (_q1000(455) if H == _q1000(330) else H * 11 / 9) / 8 * (M + 2 * D)))

        def vertex(tv, hv):
            lv = tv + hv
            add(-tv); add(2 * tv + hv - U); add(hv - H * U)
            for z in self.Z:
                dz = D + (z + 1 + 1 / (4 * z)) * k + U / (4 * z) - M
                add(hv - M - dz + D)
                for c in (F(1, 4), HALF, F(3, 4), F(1)):
                    r = (z - 2) / 2 * c
                    add(r * (hv - (1 + r) / z * lv) - dz)

        for i in range(4):
            vertex(t[i], h[i])
        for i in range(3 if mode == "dd" else 2):
            j = i + 1
            R, xi, xj, li, hi, lj, hj = V0[8 + i * 7 : 15 + i * 7]
            if mode == "dy1" and i == 0:
                xi = xi - li
                xj = xj - lj
                self.inter = [(hi, li, V0[22]), (hj, lj, V0[23])]
                self.y = 2
                for g, a, b_v in self.inter:
                    add((1 - H) * a - g - b_v)
                    add((1 - H) * l[2] - h[2] - b_v)
                    add(a - g - (1 + H) / 2 * h[2] - b_v)
                    add(t[2] - (1 + H) / 2 * g - b_v)
            if i > 0 and mode != "dy1":
                xi, li, hi = (V0[8 + (i - 1) * 7 + 2], V0[8 + (i - 1) * 7 + 5], V0[8 + (i - 1) * 7 + 6])
            self.edges.append((i, j, R, xi, xj, li, hi, lj, hj))
            S = h[i] + h[j]
            W = l[i] + l[j]
            e = S - R + xi + xj
            if mode == "dy1" and i == 0:
                e = e - (V0[22] + V0[23])
            add(V0[-4 - i] + D - M)
            add(V0[-4 - i] - e)
            self.true_c = self.true_c + V0[-4 - i]
            add(R - 2 * l[i]); add(R - 2 * l[j])
            add(xi - t[i]); add(xj - t[j])
            for x, g, y in [(xi, hi, li), (xj, hj, lj)]:
                vertex(y - g, g)
                add(x - (1 + H) / 2 * g)
                if mode != "dy1" or i > 0:
                    add(x - (1 + H) / 2 * g - g + (1 - H) * y)
            for z in self.Z:
                dz = D + (z + 1 + 1 / (4 * z)) * k + U / (4 * z) - M
                for f in (F(1, 4), HALF, F(3, 4)):
                    r = (z - 2) / 2 * f
                    ss = (z - 2) / 2 - r
                    loss = _cost_043(z, r) * l[i] + _cost_043(z, ss) * l[j] + r * ss * R
                    add(r * h[i] + ss * h[j] - loss / z - dz)
            for A in map(_q1000, [1000, 1100, 900, 700, 1300]):
                for K in map(_q1000, [3000, 3500, 4000, 4500]):
                    B = 2 - A
                    for u0 in map(_q1000, [150, 250, 350, 450, 550, 650]):
                        gg = K * K * k + u0 * u0 * U - (K - u0) * (A * h[i] + B * h[j]) + A * B * R - A * (2 * u0 - A) * l[i] - B * (2 * u0 - B) * l[j]
                        add(-gg)
            for z in self.Z[:9]:
                gap = (z + HALF) ** 2 * k + _q1000(250) * U - z * S + R
                for w in map(_q1000, [-200, -100, 0, 100, 200, 300, 400]):
                    add(-(gap - w * (U - 2 * W + S) + w * w * U))
            helpers = [(hi, li, xi), (hj, lj, xj)]
            if mode == "dy1" and i == 0:
                helpers.append((V0[19], V0[18], V0[16]))
            for g, y, x in helpers:
                for r in map(_q1000, [600, 1100, 1600]):
                    for w in map(_q1000, [0, 150, 300]):
                        gap = (L + HALF) ** 2 * k + _q1000(250) * U - L * S + R - w * (U - 2 * W + S) + w * w * U
                        add(r * ((L - 1 - w) * g + x + (2 * w - r) * y) - gap)
        if mode == "dy1":
            self.true_c = self.true_c + M - D
            self.free = [0, 31]
        elif mode != "dd":
            self.j, self.y = J, Y = (3, 2) if mode == "dy" else (2, 3)
            Hk, Lk, Bj, Bk, rr = V0[22:27]
            vertex(Lk - Hk, Hk)
            rr = 2 * rr
            self.inter = [(h[J], l[J], Bj), (Hk, Lk, Bk)]
            EE = V0[29]
            add(EE + D - M)
            self.true_c = self.true_c + EE
            for g, a, b_v in self.inter:
                add(rr - 2 * a)
                add((1 - H) * a - g - b_v)
                add((1 - H) * l[Y] - h[Y] - b_v)
                add(a - g - (1 + H) / 2 * h[Y] - b_v)
                add(t[Y] - (1 + H) / 2 * g - b_v)
            H0 = Hk + h[J]
            L0 = Lk + l[J]
            BB = Bj + Bk
            U0 = (1 + H) / 2
            for g in [h[Y] + (1 - U0) * H0 + BB, h[Y] / 2 + (1 - U0) * L0, (1 - H) * l[Y] + (1 - U0) * H0]:
                add((L - 2) * g + L * (EE - M))
            for abc in [
                (0, 0, 0), (1600, 400, 700), (800, 300, 800), (500, 300, 400),
                (1000, 300, 1000), (1500, 400, 1200), (1250, 0, 800),
                (300, 300, 1000), (400, 400, 1500), (700, 700, 500),
                (900, 600, 1400), (1500, 0, 0), (1000, 0, 0), (750, 0, 500),
            ]:
                u, v, w = map(_q1000, abc)
                expr = (w - w * (u + v) / L) * h[Y] + w * (u + v - 1 - w) / L * l[Y] - u * v / L * rr
                for (g, a, b_v), r in zip(self.inter, [u, v]):
                    expr = expr + (r - r * (1 + w) / L - U0 * (1 - r / L)) * g + r * (w - r) / L * a + (1 - r * w / L) * b_v
                add(expr + EE - M)
                for (g, a, b_v), r in zip(self.inter, [u, v]):
                    expr = expr + min(r, U0 * (L - 1 - w), L - r) / L * (g - H * (a - g))
                add(expr + EE - M)
            self.free = [0, 29, 31]
        else:
            self.free = [0, 3, 29, 31]
        self.parts = lru_cache(None)(self.part)
        self.thirds = lru_cache(None)(self.third)
        self.extra_parts = lru_cache(None)(self.extra_part)
        self.mid_parts = lru_cache(None)(self.mid_part)
        self.box_parts = lru_cache(None)(self.box_part)
        self.neigh_parts = lru_cache(None)(self.neigh_part)
        self.b_packed = tuple(pack_vform(r) for r in self.b)
        self.true_c_packed = pack_vform(self.true_c)
        self.M_packed = pack_vform(self.M)
        assert set(self.free).isdisjoint(k for k, _ in self.M_packed[1])

    def part(self, i, lo, up, bl, bh):
        h, t, l = self.h, self.t, self.l
        cuts = []
        _, j, R, xi, xj, li, hi, lj, hj = self.edges[i]
        Uj = self.D * 2 / (self.L - 2)
        for ad in [
            lo * t[j] + max(F(0), bl - self.H) * (l[i] - lo * self.U),
            lo * t[j] + bl / 2 * (l[i] - lo * self.U) - (up - lo) * Uj,
            up * t[j] - bh * (up * self.U - l[i]),
        ]:
            for bd in [
                bl * t[i] + max(F(0), lo - self.H) * (l[j] - bl * self.U),
                bl * t[i] + lo / 2 * (l[j] - bl * self.U) - (bh - bl) * Uj,
                bh * t[i] - up * (bh * self.U - l[j]),
            ]:
                cuts.append(ad + bd - R)
        for a, b, x, g, y in [(i, j, xi, hi, li), (j, i, xj, hj, lj)]:
            for z in [F(3), self.L]:
                for w in map(_q1000, [0, 150, 300]):
                    gap = (z + HALF) ** 2 * self.k + _q1000(250) * self.U - z * (h[i] + h[j]) + R - w * (self.U - 2 * (l[i] + l[j]) + h[i] + h[j]) + w * w * self.U
                    for r in map(_q1000, [1350, 1650]):
                        cuts.append(r * ((z - w - bh + self.H) * g + x + (2 * w - r - self.H) * y) - gap)
            cuts.append(x - up * g + max(F(0), 1 - 2 * up) * (y - g))
            if self.mode != "dy1" or i > 0:
                cuts.append(x - up * g + max(F(0), 1 - 2 * up) * (y - g) + (1 - self.H) * y - g)
            for T in self.anchors:
                cuts.append(lo * (2 * l[b] - T[b]) - bh * T[a] - (1 - self.lo + self.H / 2) * R)
            lo, up, bl, bh = bl, bh, lo, up
        return tuple(pack_vform(c) for c in cuts)

    def third(self, i, o, diff, ratio):
        _, j, R, *_ = self.edges[i]
        h, l = self.h, self.l
        out = []
        for z in [F(3), F(7, 2)]:
            for w in [F(0), _q1000(150)]:
                gap = (z + HALF) ** 2 * self.k + _q1000(250) * self.U - z * (h[i] + h[j]) + R - w * (self.U - 2 * (l[i] + l[j]) + h[i] + h[j]) + w * w * self.U
                for r in map(_q1000, [200, 450]):
                    gain = (z + w) * h[o] + (1 - 2 * w - r) * l[o] - (l[i] + l[j])
                    out.append(r * (gain - diff * self.U - ratio * R) - gap)
        return tuple(pack_vform(c) for c in out)

    def extra_part(self, i, lo, bl, upper_sum):
        out = []
        _, j, R, *_ = self.edges[i]
        lower = lo * self.h[j] + bl * self.h[i]
        for z, r, E in self.extra:
            out.append((z - r) * lower - upper_sum * E - (1 - self.lo + self.H / 2 + r) * R)
        return tuple(pack_vform(c) for c in out)

    def mid_part(self, up_y, up_j):
        out = []
        Y = self.y
        h, t = self.h, self.t
        for g, a, b_v in self.inter:
            out.append(t[Y] - up_y * g + max(F(0), 1 - 2 * up_y) * (a - g) - b_v)
        if self.mode != "dy1":
            J = self.j
            out.append(t[J] - up_j * h[Y] + max(F(0), 1 - 2 * up_j) * t[Y] - self.inter[0][2])
        return tuple(pack_vform(c) for c in out)

    def box_part(self, i, lo_i, up_i):
        return (pack_vform(self.l[i] - up_i * self.U), pack_vform(lo_i * self.U - self.l[i]))

    def neigh_part(self, mx0, mx1, mx2):
        out = []
        mx = (mx0, mx1, mx2)
        _, _, R, xi, xj, li, hi, lj, hj = self.edges[0]
        _, _, R12, x1, _, l1, h1, _, _ = self.edges[1]
        points = [(xi, li, hi, 1), (xj, lj, hj, 0)]
        if self.mode == "dy1":
            points.append((x1, l1, h1, 0))
        s = F(3, 2)
        for z in [F(3), self.L]:
            for w in map(_q1000, [100, 150, 200]):
                gap = (z + HALF) ** 2 * self.k + _q1000(250) * self.U - z * (self.h[0] + self.h[1]) + R - w * (self.U - 2 * (self.l[0] + self.l[1]) + self.h[0] + self.h[1]) + w * w * self.U
                for r in map(_q1000, [650, 1050]):
                    A = r * ((z + w) * self.h[2] - (1 + 2 * w + r) * self.l[2] - R12)
                    for x, y, g, b_idx in points:
                        B = s * ((z - w - mx[b_idx] + self.H) * g + x + (2 * w - s - self.H) * y)
                        out.append(A + B - r * s * mx2 * y - gap)
        return tuple(pack_vform(c) for c in out)

    def cuts_packed(self) -> list:
        out = list(self.b_packed)
        for i in range(len(self.edges)):
            out.extend(self.parts(i, self.mins[i], self.maxs[i], self.mins[i + 1], self.maxs[i + 1]))
        if self.mode == "dd":
            for i, j, _R, *_ in self.edges:
                lo, up = self.mins[i], self.maxs[i]
                bl, bh = self.mins[j], self.maxs[j]
                if max(lo, bl) > 0:
                    for o in range(4):
                        if o not in (i, j):
                            out.extend(self.thirds(i, o, max(up - bl, bh - lo), self.maxs[o] / max(lo, bl)))
        if self.mode != "dd":
            up_j = F(0) if self.mode == "dy1" else self.maxs[self.j]
            out.extend(self.mid_parts(self.maxs[self.y], up_j))
        for i in range(4):
            out.extend(self.box_parts(i, self.mins[i], self.maxs[i]))
        for i, j, *_ in self.edges:
            out.extend(self.extra_parts(i, self.mins[i], self.mins[j], self.maxs[i] + self.maxs[j]))
        if self.mode in ("dj", "dy1"):
            out.extend(self.neigh_parts(self.maxs[0], self.maxs[1], self.maxs[2]))
        return out

    def verify_leaf(self, packed_rows: list, weights: list) -> bool:
        N = 10**11
        n_rows = len(packed_rows)
        active = []
        for i, w in weights:
            assert type(w) is int and w > 0 and type(i) is int and 0 <= i < n_rows
            active.append((packed_rows[i], w))

        tc_den, tc_items = self.true_c_packed
        m_den, m_items = self.M_packed
        common_den = lcm(tc_den, *(r_den for (r_den, _), _ in active))
        acc = [0] * 35
        tc_scale = N * (common_den // tc_den)
        for k, num in tc_items:
            acc[k] += tc_scale * num
        for (r_den, r_items), w in active:
            scale = w * (common_den // r_den)
            for k, num in r_items:
                acc[k] -= scale * num

        d_idx = 32
        u_idx = 34
        d_num = self.d_min.numerator
        d_den = self.d_min.denominator

        def std_ub_nonpos(vec: list) -> bool:
            return vec[u_idx] + 2 * sum(vec[idx] for idx in range(u_idx) if vec[idx] > 0) <= 0

        def strict_ub_neg(vec: list) -> bool:
            tot = d_den * vec[u_idx]
            for idx in range(u_idx):
                c = vec[idx]
                if c > 0:
                    tot += 2 * d_den * c
                elif idx == d_idx and c < 0:
                    tot += d_num * c
            return tot < 0

        b = [x * m_den for x in acc]
        for idx in self.free:
            c_orig = acc[idx]
            if c_orig != 0:
                for mk, m_num in m_items:
                    b[mk] += c_orig * m_num
                b[idx] = -c_orig * m_den

        assert std_ub_nonpos(acc) or std_ub_nonpos(b)
        assert strict_ub_neg(acc) or strict_ub_neg(b)
        return True

    def run(self, proof) -> int:
        a = proof[0]
        assert type(a) is int
        if a == -1:
            assert self.verify_leaf(self.cuts_packed(), proof[1])
            return 1
        assert 0 <= a < 4
        lo, up = self.mins[a], self.maxs[a]
        p = (lo + up) / 2
        self.maxs[a] = p
        left = self.run(proof[1])
        self.maxs[a] = up
        self.mins[a] = p
        right = self.run(proof[2])
        self.mins[a] = lo
        return left + right


def verify_043_t9_trees(proofs_043: dict) -> int:
    total = 0
    for mode in ("dd", "dj", "dy", "dy1"):
        for H_int in (226, 330):
            H = _q1000(H_int)
            for a_int, b_int in [(0, 300), (300, 340), (340, 500)]:
                key = f"{mode}_9_{a_int}_{H_int}"
                mdl = Model043Nine(a_int, b_int, H, mode)
                total += mdl.run(proofs_043[key])
    assert total == 9614
    return total


class BaseTree060:
    @staticmethod
    def _eval_int_comb(init_packed: tuple, terms: list) -> list:
        """Exact integer evaluation of `init_packed - sum((num/den) * row_packed)`."""
        init_den, init_items = init_packed
        common_den = lcm(init_den, *(r_den * w_den for (r_den, _), _, w_den in terms))
        acc = [0] * 36
        init_scale = common_den // init_den
        for k, num in init_items:
            acc[k] += init_scale * num
        for (r_den, r_items), w_num, w_den in terms:
            scale = w_num * (common_den // (r_den * w_den))
            for k, num in r_items:
                acc[k] -= scale * num
        return acc

    def run_with_duals(self, proof, dual_map: dict, leaf_ctr: list, stats: Counter) -> int:
        if getattr(self, "_b_packed", None) is None:
            self._b_packed = tuple(pack_vform(r) for r in self.b)
            self._tc_packed = pack_vform(self.true_c)
            self._neg_tc_packed = pack_vform(-self.true_c)
        a = proof[0]
        assert type(a) is int
        if a == -1:
            lid = str(leaf_ctr[0])
            leaf_ctr[0] += 1
            packed_rows = self.cuts_packed()
            n_rows = len(packed_rows)
            weights = proof[1]
            terms = []
            for i, n_num, d_den in weights:
                assert type(i) is int and type(n_num) is int and type(d_den) is int
                assert 0 <= i < n_rows and n_num > 0 and d_den > 0
                terms.append((packed_rows[i], n_num, d_den))
            res_acc = self._eval_int_comb(self._tc_packed, terms)
            assert all(v <= 0 for v in res_acc)
            if res_acc[34] < 0:
                stats["strict_neg_orig"] += 1
            else:
                cert = dual_map[lid]
                kind = cert["kind"]
                if kind in ("infeas", "strict_neg"):
                    init_p = (1, ()) if kind == "infeas" else self._tc_packed
                    c_terms = []
                    for idx_r, num, den in cert["w"]:
                        assert 0 <= idx_r < n_rows and num > 0 and den > 0
                        c_terms.append((packed_rows[idx_r], num, den))
                    c_acc = self._eval_int_comb(init_p, c_terms)
                    ub = c_acc[34] + sum(2 * c_acc[k] for k in range(36) if k != 34 and c_acc[k] > 0)
                    assert ub < 0
                    stats["strict_neg_farkas"] += 1
                elif kind == "zero_de":
                    ek = cert["ek"]
                    assert ek in (29, 30, 31) and self.true_c.get(ek, F(0)) > 0
                    for target_k, w_list in ((32, cert["wd"]), (ek, cert["we"])):
                        c_terms = []
                        for idx_r, num, den in w_list:
                            assert num > 0 and den > 0
                            row_p = self._neg_tc_packed if idx_r == -1 else packed_rows[idx_r]
                            c_terms.append((row_p, num, den))
                        c_acc = self._eval_int_comb((1, ((target_k, 1),)), c_terms)
                        assert all(v <= 0 for v in c_acc)
                    stats["zero_delta_and_e"] += 1
                else:
                    raise AssertionError(f"Unknown dual cert kind: {kind}")
            return 1
        assert 0 <= a < 4
        lo, up = self.mins[a], self.maxs[a]
        p = (lo + up) / 2
        self.maxs[a] = p
        left = self.run_with_duals(proof[1], dual_map, leaf_ctr, stats)
        self.maxs[a] = up
        self.mins[a] = p
        right = self.run_with_duals(proof[2], dual_map, leaf_ctr, stats)
        self.mins[a] = lo
        return left + right


class Model060(BaseTree060):
    def __init__(self, count: int, H: F, mode: str, low: F, high: F):
        self.mode = mode
        self.extra = []
        self.lo = base = _q1000(330)
        self.H = H
        L = self.L = low
        self.high = high
        self.n = 36
        V0 = [VForm({i: F(1)}) for i in range(self.n - 1)]
        D, k, U = self.D, self.k, self.U = V0[-3:]
        self.h = h = V0[:4]
        self.l = l = V0[4:8]
        self.t = t = [a - b for a, b in zip(l, h)]
        self.M = M = VForm({35: F(1)})
        self.b = []
        add = self.b.append
        self.true_c = -2 * M - (count - 3) * D
        self.mins = [F(0)] * 4
        self.maxs = [(1 + H) / 2] * 4
        add(count * D - M)
        add(k - _q1000(38) * U)
        add(M - H * U if H < _q1000(236) else _q1000(200) * U - M)
        k0 = 1 / (4 * high * high - 1)
        add((1 / (2 * high - 1)) * U + (L + 1 + 1 / (4 * L)) * (k - k0 * U) - M)
        add(M - (high + 1) * k - (U + k) / (4 * high))
        add(k0 * U - k)
        add(M - _q1000(245) * U)
        add(_q1000(165) * U - M)
        add(D - F(83, 10000) * U)
        add(D - (high - 3) * (k - (U + k) / (4 * high * high)))
        add((L - 3) * (k - (U + k) / (4 * L * L)) - D)
        add(M - D - 4 * k - (U + k) / 12)
        add(F(4, 49) * (U + k) + 4 * k - M + D)
        add(h[1] - h[0])
        if mode == "dd":
            add(h[2] - h[1])
            add(h[2] - h[3])
        self.edges = []
        self.Z = [F(13, 5), F(29, 10), F(31, 10), F(33, 10), F(7, 2), F(4), F(9, 2), F(5), F(6), F(7), F(9)]
        self.anchors = []
        for z in self.Z:
            dz = D + (z + 1 + 1 / (4 * z)) * k + U / (4 * z) - M
            add(-dz)
            if base * 2 > H:
                r = min(3 * (z - 2) * (2 * base - H) / 8, (z - 2) * (1 - H) / 4)
                T = [(1 + r) * a - z * b_v + (z / r + 8 / (3 * (z - 2))) * dz for a, b_v in zip(l, h)]
                self.anchors.append(T)
                self.extra.append((z, r, (z / r + 8 / (3 * (z - 2))) * dz))
                for a in T:
                    add(-a)
        r = 3 * (L - 2) * (2 * base - H) / 8
        E = (high / r + 8 / (3 * (L - 2))) * D
        T = [(1 + r) * a - L * b_v + E for a, b_v in zip(l, h)]
        self.anchors.append(T)
        self.extra.append((L, r, E))
        for a in T:
            add(-a)

        def vertex(tv, hv):
            lv = tv + hv
            add(-tv); add(2 * tv + hv - U); add(hv - H * U); add(hv - M)
            for c in (F(1, 4), HALF, F(3, 4), F(1)):
                r_v = (L - 2) / 2 * c
                add(r_v * (hv - (1 + r_v) / L * lv) - D)
            for z in self.Z:
                dz = D + (z + 1 + 1 / (4 * z)) * k + U / (4 * z) - M
                add(hv - M - dz + D)
                for c in (F(1, 4), HALF, F(3, 4), F(1)):
                    r_v = (z - 2) / 2 * c
                    add(r_v * (hv - (1 + r_v) / z * lv) - dz)

        for i in range(4):
            vertex(t[i], h[i])
        for i in range(3 if mode == "dd" else 2):
            j = i + 1
            R, xi, xj, li, hi, lj, hj = V0[8 + i * 7 : 15 + i * 7]
            if mode == "dy1" and i == 0:
                xi = xi - li
                xj = xj - lj
                self.inter = [(hi, li, V0[22]), (hj, lj, V0[23])]
                self.y = 2
                for g, a, b_v in self.inter:
                    add((1 - H) * a - g - b_v)
                    add((1 - H) * l[2] - h[2] - b_v)
                    add(a - g - (1 + H) / 2 * h[2] - b_v)
                    add(t[2] - (1 + H) / 2 * g - b_v)
            if i > 0 and mode != "dy1":
                xi, li, hi = (V0[8 + (i - 1) * 7 + 2], V0[8 + (i - 1) * 7 + 5], V0[8 + (i - 1) * 7 + 6])
            self.edges.append((i, j, R, xi, xj, li, hi, lj, hj))
            S = h[i] + h[j]
            W = l[i] + l[j]
            add(S - M - R / L)
            e = S - R + xi + xj
            if mode == "dy1" and i == 0:
                e = e - (V0[22] + V0[23])
            add(V0[-4 - i] + D - M)
            add(V0[-4 - i] - e)
            self.true_c = self.true_c + V0[-4 - i]
            add(R - 2 * l[i]); add(R - 2 * l[j])
            add(xi - t[i]); add(xj - t[j])
            for x, g, y in [(xi, hi, li), (xj, hj, lj)]:
                vertex(y - g, g)
                add(x - (1 + H) / 2 * g)
                if mode != "dy1" or i > 0:
                    add(x - (1 + H) / 2 * g - g + (1 - H) * y)
            for z in self.Z:
                dz = D + (z + 1 + 1 / (4 * z)) * k + U / (4 * z) - M
                for f in (F(1, 4), HALF, F(3, 4)):
                    r_v = (z - 2) / 2 * f
                    ss = (z - 2) / 2 - r_v
                    loss = _cost_043(z, r_v) * l[i] + _cost_043(z, ss) * l[j] + r_v * ss * R
                    add(r_v * h[i] + ss * h[j] - loss / z - dz)
            for f in (F(1, 4), HALF, F(3, 4)):
                r_v = (L - 2) / 2 * f
                ss = (L - 2) / 2 - r_v
                loss = _cost_043(high, r_v) * l[i] + _cost_043(high, ss) * l[j] + r_v * ss * R
                add(r_v * h[i] + ss * h[j] - loss / L - D)
            for A in map(_q1000, [1000, 1100, 900, 700, 1300]):
                for K in map(_q1000, [3000, 3500, 4000, 4500]):
                    B = 2 - A
                    for u0 in map(_q1000, [150, 250, 350, 450, 550, 650]):
                        gg = K * K * k + u0 * u0 * U - (K - u0) * (A * h[i] + B * h[j]) + A * B * R - A * (2 * u0 - A) * l[i] - B * (2 * u0 - B) * l[j]
                        add(-gg)
            for z in self.Z[:9]:
                gap = (z + HALF) ** 2 * k + _q1000(250) * U - z * S + R
                for w in map(_q1000, [-200, -100, 0, 100, 200, 300, 400]):
                    add(-(gap - w * (U - 2 * W + S) + w * w * U))
            helpers = [(hi, li, xi), (hj, lj, xj)]
            if mode == "dy1" and i == 0:
                helpers.append((V0[19], V0[18], V0[16]))
            for g, y, x in helpers:
                for r_v in map(_q1000, [600, 1100, 1600]):
                    add(r_v * ((1 - 1 / L) * g + x / high - r_v * y / L - (1 / L - 1 / high) * y) + S - M - R / L)
                for r_v in map(_q1000, [600, 1100, 1600]):
                    for w in map(_q1000, [0, 150, 300]):
                        gap = (L + HALF) ** 2 * k + _q1000(250) * U - L * S + R - w * (U - 2 * W + S) + w * w * U
                        add(r_v * ((L - 1 - w) * g + x + (2 * w - r_v) * y) - gap)
        if mode == "dy1":
            self.true_c = self.true_c + M - D
        elif mode != "dd":
            self.j, self.y = J, Y = (3, 2) if mode == "dy" else (2, 3)
            Hk, Lk, Bj, Bk, rr = V0[22:27]
            vertex(Lk - Hk, Hk)
            rr = 2 * rr
            self.inter = [(h[J], l[J], Bj), (Hk, Lk, Bk)]
            EE = V0[29]
            add(EE + D - M)
            self.true_c = self.true_c + EE
            for g, a, b_v in self.inter:
                add(rr - 2 * a)
                add((1 - H) * a - g - b_v)
                add((1 - H) * l[Y] - h[Y] - b_v)
                add(a - g - (1 + H) / 2 * h[Y] - b_v)
                add(t[Y] - (1 + H) / 2 * g - b_v)
            H0 = Hk + h[J]
            L0 = Lk + l[J]
            BB = Bj + Bk
            U0 = (1 + H) / 2
            for g in [h[Y] + (1 - U0) * H0 + BB, h[Y] / 2 + (1 - U0) * L0, (1 - H) * l[Y] + (1 - U0) * H0]:
                add((L - 2) * g + L * (EE - M))
            for abc in [
                (0, 0, 0), (1600, 400, 700), (800, 300, 800), (500, 300, 400),
                (1000, 300, 1000), (1500, 400, 1200), (1250, 0, 800),
                (300, 300, 1000), (400, 400, 1500), (700, 700, 500),
                (900, 600, 1400), (1500, 0, 0), (1000, 0, 0), (750, 0, 500),
            ]:
                u, v, w = map(_q1000, abc)
                assert not (any(r_v + (L - 1 - w) * U0 > L for r_v in (u, v)) or u + v > L or w > L - 1)
                expr = (w - w * (u + v) / L) * h[Y] + w * (u + v - 1 - w) / (L if u + v - 1 - w < 0 else high) * l[Y] - u * v / L * rr
                for (g, a, b_v), r_v in zip(self.inter, [u, v]):
                    expr = expr + (r_v - r_v * (1 + w) / L - U0 * (1 - r_v / L)) * g + r_v * (w - r_v) / (L if w < r_v else high) * a + (1 - r_v * w / L) * b_v
                add(expr + EE - M)
                for (g, a, b_v), r_v in zip(self.inter, [u, v]):
                    expr = expr + min(r_v, U0 * (L - 1 - w), L - r_v) * (g / high - H * (a - g) / L)
                add(expr + EE - M)
        self.parts = lru_cache(None)(self.part)
        self.thirds = lru_cache(None)(self.third)
        self.extra_parts = lru_cache(None)(self.extra_part)
        self.mid_parts = lru_cache(None)(self.mid_part)
        self.box_parts = lru_cache(None)(self.box_part)

    def part(self, i, lo, up, bl, bh):
        h, t, l = self.h, self.t, self.l
        cuts = []
        _, j, R, xi, xj, li, hi, lj, hj = self.edges[i]
        Uj = self.D * 2 / (self.L - 2)
        for ad in [
            lo * t[j] + max(F(0), bl - self.H) * (l[i] - lo * self.U),
            lo * t[j] + bl / 2 * (l[i] - lo * self.U) - (up - lo) * Uj,
            up * t[j] - bh * (up * self.U - l[i]),
        ]:
            for bd in [
                bl * t[i] + max(F(0), lo - self.H) * (l[j] - bl * self.U),
                bl * t[i] + lo / 2 * (l[j] - bl * self.U) - (bh - bl) * Uj,
                bh * t[i] - up * (bh * self.U - l[j]),
            ]:
                cuts.append(ad + bd - R)
        for a, b, x, g, y in [(i, j, xi, hi, li), (j, i, xj, hj, lj)]:
            for z in [F(3), self.L]:
                for w in map(_q1000, [0, 150, 300]):
                    gap = (z + HALF) ** 2 * self.k + _q1000(250) * self.U - z * (h[i] + h[j]) + R - w * (self.U - 2 * (l[i] + l[j]) + h[i] + h[j]) + w * w * self.U
                    for r_v in map(_q1000, [1350, 1650]):
                        cuts.append(r_v * ((z - w - bh + self.H) * g + x + (2 * w - r_v - self.H) * y) - gap)
            cuts.append(x - up * g + max(F(0), 1 - 2 * up) * (y - g))
            if self.mode != "dy1" or i > 0:
                cuts.append(x - up * g + max(F(0), 1 - 2 * up) * (y - g) + (1 - self.H) * y - g)
            for T in self.anchors:
                cuts.append(lo * (2 * l[b] - T[b]) - bh * T[a] - (1 - self.lo + self.H / 2) * R)
            lo, up, bl, bh = bl, bh, lo, up
        return tuple(pack_vform(c) for c in cuts)

    def third(self, i, o, diff, ratio):
        _, j, R, *_ = self.edges[i]
        h, l = self.h, self.l
        out = []
        for z in [F(3), F(7, 2)]:
            for w in [F(0), _q1000(150)]:
                gap = (z + HALF) ** 2 * self.k + _q1000(250) * self.U - z * (h[i] + h[j]) + R - w * (self.U - 2 * (l[i] + l[j]) + h[i] + h[j]) + w * w * self.U
                for r_v in map(_q1000, [200, 450]):
                    gain = (z + w) * h[o] + (1 - 2 * w - r_v) * l[o] - (l[i] + l[j])
                    out.append(r_v * (gain - diff * self.U - ratio * R) - gap)
        return tuple(pack_vform(c) for c in out)

    def extra_part(self, i, lo, bl, upper_sum):
        out = []
        _, j, R, *_ = self.edges[i]
        lower = lo * self.h[j] + bl * self.h[i]
        for z, r_v, E in self.extra:
            out.append((z - r_v) * lower - upper_sum * E - (1 - self.lo + self.H / 2 + r_v) * R)
        return tuple(pack_vform(c) for c in out)

    def mid_part(self, up_y, up_j):
        out = []
        Y = self.y
        h, t = self.h, self.t
        for g, a, b_v in self.inter:
            out.append(t[Y] - up_y * g + max(F(0), 1 - 2 * up_y) * (a - g) - b_v)
        if self.mode != "dy1":
            J = self.j
            out.append(t[J] - up_j * h[Y] + max(F(0), 1 - 2 * up_j) * t[Y] - self.inter[0][2])
        return tuple(pack_vform(c) for c in out)

    def box_part(self, i, lo_i, up_i):
        return (pack_vform(self.l[i] - up_i * self.U), pack_vform(lo_i * self.U - self.l[i]))

    def raw_cuts_packed_batches(self):
        for i in range(len(self.edges)):
            yield self.parts(i, self.mins[i], self.maxs[i], self.mins[i + 1], self.maxs[i + 1])
        if self.mode == "dd":
            for i, j, _R, *_ in self.edges:
                lo, up = self.mins[i], self.maxs[i]
                bl, bh = self.mins[j], self.maxs[j]
                if max(lo, bl) > 0:
                    for o in range(4):
                        if o not in (i, j):
                            yield self.thirds(i, o, max(up - bl, bh - lo), self.maxs[o] / max(lo, bl))
        if self.mode != "dd":
            up_j = F(0) if self.mode == "dy1" else self.maxs[self.j]
            yield self.mid_parts(self.maxs[self.y], up_j)
        for i in range(4):
            yield self.box_parts(i, self.mins[i], self.maxs[i])
        for i, j, *_ in self.edges:
            yield self.extra_parts(i, self.mins[i], self.mins[j], self.maxs[i] + self.maxs[j])

    def cuts_packed(self) -> list:
        out = list(self._b_packed)
        for batch in self.raw_cuts_packed_batches():
            out.extend(batch)
        return out


class Neighbours060(Model060):
    def __init__(self, count: int, H: F, mode: str, low: F, high: F):
        super().__init__(count, H, mode, low, high)
        self.neigh_parts = lru_cache(None)(self.neigh_part)

    def neigh_part(self, mx0, mx1, mx2):
        rows = []
        mx = (mx0, mx1, mx2)
        _, _, R, xi, xj, li, hi, lj, hj = self.edges[0]
        _, _, R12, x1, _, l1, h1, _, _ = self.edges[1]
        points = [(xi, li, hi, 1), (xj, lj, hj, 0)]
        if self.mode == "dy1":
            points.append((x1, l1, h1, 0))
        h, l = self.h, self.l
        s = F(3, 2)
        for z in [F(3), self.L]:
            for w in map(_q1000, [100, 150, 200]):
                gap = (z + HALF) ** 2 * self.k + _q1000(250) * self.U - z * (h[0] + h[1]) + R - w * (self.U - 2 * (l[0] + l[1]) + h[0] + h[1]) + w * w * self.U
                for r_v in map(_q1000, [650, 1050]):
                    A = r_v * ((z + w) * h[2] - (1 + 2 * w + r_v) * l[2] - R12)
                    for x, y, g, b_idx in points:
                        B = s * ((z - w - mx[b_idx] + self.H) * g + x + (2 * w - s - self.H) * y)
                        rows.append(A + B - r_v * s * mx2 * y - gap)
        L, high = self.L, self.high
        for r_v in map(_q1000, [400, 650, 850, 1050, 1300]):
            A = r_v * (h[2] - ((1 + r_v) * l[2] + R12) / L)
            for x, y, g, b_idx in points:
                B = s * ((1 - mx[b_idx] / L) * g + x / high - (s + self.H) * y / L + self.H * g / L - (1 / L - 1 / high) * y)
                rows.append(A + B - r_v * s * mx2 * y / L + h[0] + h[1] - self.M - R / L)
        return tuple(pack_vform(c) for c in rows)

    def cuts_packed(self) -> list:
        rows = super().cuts_packed()
        if self.mode in ("dj", "dy1"):
            rows.extend(self.neigh_parts(self.maxs[0], self.maxs[1], self.maxs[2]))
        return rows


class Blocked060(BaseTree060):
    _IGNORE = frozenset({0, 4, 8, 9, 11, 12, 31})
    _ORDER = {
        1: 2, 2: 1, 5: 6, 6: 5, 3: 0, 7: 4, 22: 8, 23: 9, 24: 11, 25: 12,
        26: 16, 29: 31, 10: 17, 17: 10, 13: 20, 20: 13, 14: 21, 21: 14,
    }

    def __init__(self, count: int, H: F, mode: str, low: F, high: F):
        self.mode = mode
        self.mins = [F(0)] * 4
        self.maxs = [(1 + H) / 2] * 4
        self.models = [Model060(count, H, "d" + k_ch, low, high) for k_ch in ("j" if mode == "both" else mode)]
        self.b = list(self.transform_base())
        T = [VForm({i: F(1)}) for i in range(36)]
        self.true_c = T[30] + T[29] - T[35] - (count - 2) * T[32]
        if mode != "both":
            self.true_c = self.true_c + T[31] - T[35] + T[32]
        self._tx_batch_cached = lru_cache(None)(self._tx_batch)

    def transform_base(self):
        ignore = self._IGNORE
        order = self._ORDER
        for i, m in enumerate(self.models):
            for row in m.b:
                if ignore.intersection(row.keys()):
                    continue
                if i:
                    yield VForm({order.get(t, t): a for t, a in row.items()})
                elif self.mode == "both":
                    v = VForm()
                    for t, a in row.items():
                        k_t = {22: 1, 23: 5, 26: 15}.get(t, t)
                        nv = v.get(k_t, F(0)) + (a / 2 if t == 26 else a)
                        if nv != 0:
                            v[k_t] = nv
                        elif k_t in v:
                            del v[k_t]
                    yield v
                else:
                    yield row

    def _tx_batch(self, i: int, batch: tuple) -> tuple:
        ignore = self._IGNORE
        order = self._ORDER
        out = []
        for den, items in batch:
            if any(k in ignore for k, _ in items):
                continue
            if i:
                out.append((den, tuple((order.get(k, k), num) for k, num in items)))
            elif self.mode == "both":
                acc = {}
                den2 = 2 * den
                for t, num in items:
                    k_t = {22: 1, 23: 5, 26: 15}.get(t, t)
                    acc[k_t] = acc.get(k_t, 0) + (num if t == 26 else 2 * num)
                nz = tuple((k, val) for k, val in acc.items() if val != 0)
                out.append((den2, nz) if nz else (1, ()))
            else:
                out.append((den, items))
        return tuple(out)

    def cuts_packed(self) -> list:
        order = self._ORDER
        out = list(self._b_packed)
        for i, m in enumerate(self.models):
            m.mins = [self.mins[order.get(t, t) if i else t] for t in range(4)]
            m.maxs = [self.maxs[order.get(t, t) if i else t] for t in range(4)]
            for batch in m.raw_cuts_packed_batches():
                out.extend(self._tx_batch_cached(i, batch))
        return out


MODES_060 = ("dj", "dd", "dy", "dy1", "jj", "jy", "yy", "both")


def verify_060_and_064_trees(proofs_060: dict, proofs_064: dict, duals: dict) -> dict:
    """Verify all 608 leaves of 060 and 1,490 leaves of 064 plus exact Farkas rigidity duals."""
    # 060 constants check
    s60 = F(4, 21)
    k60 = s60 ** 2 / (1 - s60 ** 2)
    L60 = F(7, 2)
    M60 = (L60 + 1) * k60 + (1 + k60) / (4 * L60)
    delta60 = (L60 - 3) * (k60 - (1 + k60) / (4 * L60 ** 2))
    assert F(1, 7) - 3 * F(1, 7) ** 2 == s60 - 3 * s60 ** 2 == F(4, 49)
    assert k60 < _q1000(38) and s60 / (1 - s60) < _q1000(236) and M60 < _q1000(245)
    assert delta60 == F(7, 850) and delta60 < F(83, 10000)
    assert L60 * delta60 + (M60 + 2 * delta60) ** 2 / 8 < _q1000(200) ** 2

    intervals_60 = [(9, F(17, 5), F(7, 2)), (11, F(13, 4), F(17, 5)), (17, F(3), F(13, 4))]
    ctr60 = [0]
    stats60 = Counter()
    tot60 = 0
    for count, low, high in intervals_60:
        for H_int in (200, 236):
            H = _q1000(H_int)
            for mode in MODES_060:
                key = f"{mode}_{count}_{H_int}"
                cls = Neighbours060 if mode.startswith("d") else Blocked060
                mdl = cls(count, H, mode, low, high)
                tot60 += mdl.run_with_duals(proofs_060[key], duals["060"], ctr60, stats60)
    assert tot60 == 608

    # 064 update & constants check
    def u_fn(L_v: F) -> F:
        return 1 / (2 * L_v) - 3 / (4 * L_v * L_v)

    def update_064(m: Model060, n_cnt: int, H_v: F):
        U, M, D, k = m.U, m.M, m.D, m.k
        a, z = m.L, m.high
        main = m.b[13:]
        assert main[0] == m.h[1] - m.h[0]
        rows = [n_cnt * D - M, k - _q1000(45) * U, M - _q1000(300) * U, D - _q1000(30) * U]
        rows += m.b[3:6] + m.b[9:11]
        rows += [M - D - 4 * k - u_fn(a) * (U + k), u_fn(z) * (U + k) + 4 * k - M + D]
        rows += [M - _q1000(200) * U if H_v == _q1000(200) else _q1000(200) * U - M]
        if n_cnt in (5, 6) and m.mode == "dj":
            rho = VForm({26: F(2)})
            EE = VForm({29: F(1)})
            U0 = (1 + H_v) / 2
            for r_v in map(_q1000, [600, 900, 1200, 1500, 1700, 1900]):
                for s_v in map(_q1000, [0, 200, 400, 600, 800]):
                    if r_v + s_v > a or r_v + (a - 1) * U0 > a:
                        continue
                    expr = EE - M - r_v * s_v * rho / a
                    for (g, l_v, loss), w_v in zip(m.inter, (r_v, s_v)):
                        beta = min(w_v, U0 * (a - 1), a - w_v)
                        c = beta - w_v * (1 - U0 + w_v)
                        expr = expr + (w_v - U0) * g + loss + c * g / (a if c < 0 else z) - (w_v * w_v + beta * H_v) * (l_v - g) / a
                    rows.append(expr)
        m.b = rows + main

    intervals_64 = [(6, F(11, 3), F(19, 5), 253), (7, F(7, 2), F(11, 3), 246)]
    ctr64 = [0]
    stats64 = Counter()
    tot64 = 0
    for n_cnt, low, high, H_up_int in intervals_64:
        s64 = F(1, 3) - 1 / (2 * high)
        k64 = s64 ** 2 / (1 - s64 ** 2)
        M64 = (high + 1) * k64 + (1 + k64) / (4 * high)
        D64 = (high - 3) * (k64 - (1 + k64) / (4 * high * high))
        assert s64 / (1 - s64) < _q1000(H_up_int) and k64 < _q1000(45) and M64 < _q1000(300) and D64 < _q1000(30)
        for H_int in (200, H_up_int):
            H = _q1000(H_int)
            for mode in MODES_060:
                key = f"{mode}_{n_cnt}_{H_int}_inside"
                cls = Neighbours060 if mode.startswith("d") else Blocked060
                mdl = cls(n_cnt, H, mode, low, high)
                if mode.startswith("d"):
                    update_064(mdl, n_cnt, H)
                else:
                    for sub_m in mdl.models:
                        update_064(sub_m, n_cnt, H)
                    mdl.b = list(mdl.transform_base())
                tot64 += mdl.run_with_duals(proofs_064[key], duals["064"], ctr64, stats64)
    assert tot64 == 1490
    return {"leaves_060": tot60, "stats_060": dict(stats60), "leaves_064": tot64, "stats_064": dict(stats64)}


def verify_all_13538_pentagon_leaves(bundle_dir: Path | None = None, mutate_027: bool = False) -> dict:
    """Load `pentagon_13538_certs_1..7.json` and execute all 13,538 leaf checks + 077."""
    if bundle_dir is None:
        bundle_dir = Path(__file__).resolve().parent
    bundle: dict = {}
    for sname in CERT_SHARD_NAMES:
        part = json.loads((bundle_dir / sname).read_text(encoding="utf-8"))
        for k, v in part["data"].items():
            if k in bundle and isinstance(bundle[k], dict) and isinstance(v, dict):
                bundle[k].update(v)
            else:
                bundle[k] = v
    opcodes = bundle["opcodes"]

    trees_027 = {k: decode_opcode_tree(v, opcodes) for k, v in bundle["027"].items()}
    r027 = verify_027_trees(trees_027, mutate_027=mutate_027)
    if mutate_027:
        return {"leaves_027": r027.total()}

    r077 = verify_077_rims_and_long_paths()
    trees_031 = {k: decode_opcode_tree(v, opcodes) for k, v in bundle["031_t9"].items()}
    trees_079 = {k: [decode_opcode_tree(t, opcodes) for t in v] for k, v in bundle["079"].items()}

    r031 = verify_031_t9_trees(trees_031)
    r079 = verify_079_trees(trees_079)
    r043 = verify_043_t9_trees(bundle["043_t9"])
    r60_64 = verify_060_and_064_trees(bundle["060"], bundle["064"], bundle["rigidity_duals"])

    total_leaves = (
        r027.total()
        + r079.total()
        + r031.total()
        + r043
        + r60_64["leaves_060"]
        + r60_64["leaves_064"]
    )
    assert total_leaves == 13538, f"Expected 13,538 pentagon leaves, got {total_leaves}"
    return {
        "total_pentagon_leaves": total_leaves,
        "leaves_027": r027.total(),
        "leaves_079": r079.total(),
        "leaves_031_t9": r031.total(),
        "leaves_043_t9": r043,
        "leaves_060": r60_64["leaves_060"],
        "leaves_064": r60_64["leaves_064"],
        "polys_077": r077["path_polys"] + r077["rim_polys"],
    }


if __name__ == "__main__":
    res = verify_all_13538_pentagon_leaves()
    print("PENTAGON 13,538-LEAF RIGIDITY SUITE PASSED:", res)
