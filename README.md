# Three-Site Equality Rigidity and Mixed-Odd-Length Phase Transitions for Ptolemaic Fractional Cycle Packings

This repository provides the manuscript ([`paper/ptolemaic_cycle_packings.pdf`](paper/ptolemaic_cycle_packings.pdf), [`paper/ptolemaic_cycle_packings.tex`](paper/ptolemaic_cycle_packings.tex)), exact rational certificates, zero-floating-point verification suites, and a zero-import Lean 4 (`leanprover/lean4:v4.37.1`) formalization resolving **Open Question 1** and settling the main regimes and mixed-pentagon phase transition of **Open Question 2** from Przemysław Lepiarz, *Sharp Ptolemaic bounds for fractional packings of incompatible cycles* (`hexagon:2612.10141v1`, release `v4.0`, December 28, 2026).

---

## 1. Mathematical Setting

Let $G = (V, E)$ be a finite simple graph with edge weights $w_e \ge 0$. A symmetric pseudometric $d$ on $V$ ($d_{ii} = 0$) is **admissible** if it satisfies:
1. **Ptolemy's inequality** for every ordered quadruple $(i, j, k, \ell) \in V^4$:
   $$d_{ij} d_{k\ell} \le d_{ik} d_{j\ell} + d_{i\ell} d_{jk},$$
2. **Zhou's continuous copositive mass test** across *all* nonnegative real vectors $u \in \mathbb{R}_{\ge 0}^V$:
   $$4 \sum_{i < j} u_i u_j d_{ij} \le \left(\sum_{i \in V} u_i\right)^2 \quad \Longleftrightarrow \quad \mathbf{1}\mathbf{1}^\top - 2 D \in \mathcal{COP}_{|V|}.$$

Define $\kappa_P(G, w) := \max_d \sum_{e \in E} w_e d_e$ over all admissible pseudometrics $d$. Given simple odd cycles $\mathcal{C}$ of lengths $n_C \ge 5$ with weights $c_C \ge 0$ summing to $w_e = \sum_{C \ni e} c_C$, write
$$T := \sum_{C \in \mathcal{C}} c_C, \qquad W := \sum_{C \in \mathcal{C}} n_C c_C,$$
and let $\nu := \sum_{I \in \mathcal{I}} \alpha_I$ ($\alpha_I \ge 0$, $\sum_{I \ni C} \alpha_I \le c_C$) be the weight of a fractional packing of pairwise **edge-disjoint incompatible** cycle subfamilies (subfamilies $I \subseteq \mathcal{C}$ of pairwise edge-disjoint cycles admitting no $\{A, B, S\}$-coloring in which every cycle visits $S$ once and alternates between $A$ and $B$ along the remaining path, while distinct subfamilies $I, I' \in \mathcal{I}$ may share cycles or edges).

Lepiarz (§5) posed two open problems:
- **Question 1 (Odd-cycle 3-site equality rigidity):** For common odd cycle length $n \ge 7$ ($0 < 2\nu \le T$) and for $n = 5$ ($T \ge 3\nu > 0$), must every maximizing admissible pseudometric at equality of Theorem 1 have **exact three metric sites** $\{A, B, S\}$ (after discarding zero-weight vertices and identifying distance-zero vertices) with edge-weight profile $((n - 2)T + \nu, \, T - \nu, \, T - \nu)$ — thereby forcing **integral** $\nu \in \mathbb{Z}$ whenever equality holds on a unit-weight decomposition?
- **Question 2 (Mixing different odd cycle lengths):** For cycles of possibly different odd lengths $n_C \ge 5$, does every network satisfy
  $$\kappa_P(G, w) \le Q_2(W, T, \nu) := W - T + \frac{(T - \nu)^2}{4(W - 2T + \nu)}\,?$$

---

## 2. Summary of Main Results (Evidence-Bounded)

| Problem / Regime | Verdict | Verification Tier |
|---|---|---|
| **Question 1** — Common odd length $n \ge 9$, all $0 < 2\nu \le T$ | **TRUE** (exact 3 sites $\{A, B, S\}$, profile $((n-2)T+\nu, T-\nu, T-\nu)$, $\nu \in \mathbb{Z}$ on unit decompositions) | Analytic + standalone zero-float Python verifier (`301` intervals, min margin $\frac{27833650667}{379631904900} > 0$) + Lean 4 Step 2 & integrality theorems |
| **Question 1** — Heptagons $n = 7$, all $0 < 2\nu \le T$ | **TRUE** (exact 3 sites, $\nu \in \mathbb{Z}$ on unit decompositions) | Analytic + standalone zero-float Python verifier (`600` intervals under strict expansion $[L-\frac{1}{2000}, U+\frac{1}{2000}]$) + Lean 4 Step 2 & integrality theorems |
| **Question 1** — Pentagons $n = 5$, $T = 3\nu$ ($B_3$ / triples) | **TRUE** (exact 3 sites, direct 10-line KKT + Ptolemy proof $\frac{8}{5} x_p x_q \le 0$) | Machine-checked in Lean 4 (`b3_equality_three_site_rigidity`) + bundled `027` (`108` leaves) |
| **Question 1** — Pentagons $n = 5$, all $T \ge 3\nu > 0$ | **TRUE** (exact 3 sites, $\nu \in \mathbb{Z}$ on unit decompositions) | Self-contained zero-float audit across all **`13,538` bundled certificate leaves** (`027`: `108`, `079`: `1,568` + `077`, `031`: `150`, `043`: `9,614`, `060`: `608`, `064`: `1,490`) + Lean 4 Step 2 theorem |
| **Question 1** — 4-site metric extension $\{A, B, S, X\}$ | Exists metrically ($\mathcal{COP}_4$ rank-3 SOS + Ptolemy equality), **excluded combinatorially** at equality | Machine-checked in Lean 4 (`fourSiteExtension_isAdmissible`, `step2_zero_excess_rigidity_bounds`) + standalone zero-float Python verifier |
| **Question 2** — **All mixed odd cycle lengths $n_C \ge 7$**, arbitrary weights, arbitrary sites, all $0 \le 2\nu \le T$ | **TRUE (Theorem 3.1)** — proved unconditionally in full | Standalone zero-float Python verifier (`1,005` intervals $[5.00, 15.05]$ including `check_two_mid_interval` + $[15, \infty)$) + Lean 4 diameter-cancellation & reduction theorems |
| **Question 2** — All edge-disjoint incompatible mixed pairs $(C_5, C_7)$ ($8$ isomorphism classes) and $(C_5, C_m)$ for odd $m \ge 7$ | **TRUE & SHARP** ($\max \kappa_P(C_5 \cup C_7) = \frac{361}{36}$, $\max \kappa_P(C_5 \cup C_m) = m + 3 + \frac{1}{4(m+2)}$ on $(m+1)$-vertex subdivision) | Exhaustive $8$-class isomorphism enumerator + $8$ exact rational Farkas dual certificates in standalone zero-float Python verifier; Pair `#2` Farkas theorem + attainment machine-checked in Lean 4 |
| **Question 2** — All mixed odd lengths $n_C \ge 5$ with $\nu = 0$ (all sites) or $\le 5$ sites (all $0 \le 2\nu \le T$) | **TRUE (Proposition 4.2)** | Analytic reduction via Paper II Theorem 1 ($b = T$) and Supplement A Theorem 4 ($\nu \le \beta$) |
| **Question 2** — **Mixed Pentagon Phase Transition ($3\nu > T + T_{\ge 7}$)**, $6$-vertex ($4$-shared) $B_2 \sqcup C_N$, $K_5 \sqcup C_N$, and $G_4$ | When $3\nu > T + T_{\ge 7}$, $p \ge 3\nu - T - T_{\ge 7} > 0$ forces $L_5(G, w) < Q_2$; across **all sites**, for the $6$-vertex ($4$-shared) pair $B_2$, $\kappa_P(B_2 \sqcup C_N) = N + 7 + \frac{1}{4(N+6)} < Q_2$ and $\frac{1225}{68} = L_5(G_4) \le \kappa_P(G_4) \le \frac{649}{36} < \frac{289}{16} = Q_2$ (while $\kappa_P(K_5 \sqcup C_N) \le N + \frac{25}{4}$) | Machine-checked in Lean 4 (`mixed_pentagon_forced_pairs`, `three_site_forced_pair_strict_gap`, `b2FourSite_at_1_26_admissible_and_exceeds_8D`, `b2_plus_cN_gt_diameter_mixed_mass`, `b2_plus_c7_values`) + Python |
| **Question 2** — Remaining Open Boundary | General $\ge 6$-site multi-subfamily mixed networks combining $n_C = 5$ ($T_5 > 0, \nu > 0$) with $n_C \ge 7$ outside single pairs and $B_2 \sqcup C_N$ | Open beyond $\le 5$ sites (no counterexample exists in any tested 6-, 7-, or 8-site mixed network) |

---

## 3. Core Proofs and Mathematical Contributions

### 3.1 Question 2: Full Unconditional Proof for Mixed Odd Lengths $n_C \ge 7$ (Theorem 3.1)

Let $\mathcal{C}$ consist of cycles of arbitrary mixed odd lengths $n_C \ge 7$ with weights $c_C \ge 0$, $T = \sum_C c_C > 0$, $W = \sum_C n_C c_C \ge 7T$, and pairwise edge-disjoint packing weight $0 \le 2\nu \le T$.
- For $\nu = 0$, treating $\mathcal{C}$ itself as an odd-cycle packing of weight $b = T$ in Lepiarz's unrestricted-length odd-cycle theorem (`odd.tex`, Theorem 1) immediately yields $\kappa_P(G, w) \le W - T + \frac{T^2}{4(W - 2T)} = Q_2(W, T, 0)$ (in fact for all $n_C \ge 5$).
- For $0 < 2\nu \le T$, fix an admissible pseudometric of diameter $D = 1 - s^2 > 0$ and define the **single global mixed scale**
  $$L := \frac{W - 2T + \nu}{T - \nu} = \frac{\bar{x} T + \nu}{T - \nu} > 5, \qquad \bar{x} := \frac{W - 2T}{T} \ge \max\!\left(5, \, \frac{L - 1}{2}\right),$$
  with common-diameter bonus $M_L(s) := \frac{(L + 1)s^2 + 1/(4L)}{D}$ and per-cycle normalized excess $e_C := \frac{Y_C}{D} - (n_C - 1)$, deficit $d_C := M_L(s) - e_C$.
  1. **Exact diameter cancellation (Lean 4: `q2_diameter_cancellation`):** Because $(T - \nu)(L + 1) = W - T$ holds identically regardless of individual cycle lengths,
     $$(W - T) D + (T - \nu) D M_L(s) = W - T + \frac{(T - \nu)^2}{4(W - 2T + \nu)} = Q_2(W, T, \nu).$$
  2. **Removing the common-length barrier $L \ge \frac{n_C - 1}{2}$:** Combining Paper II's unrestricted-length small-diameter bound `len:Ek` ($s > 1/4 \implies \sum_C c_C Y_C < W - T$; Lean 4: `q2_small_diameter_quarter_exclusion`) with Paper II's large-diameter bound `dia:high` ($0 \le s \le 1/4 \implies e_C \le \frac{s}{1 - s} \le M_L(s)$ for *every* odd length $n_C$ without upper bound) establishes both $d_C \ge 0$ for all $C \in \mathcal{C}$ and $s - \bar{x} s^2 > \frac{\bar{x} + 1}{4 L (L + 1)}$, keeping $H = \frac{s}{1 - s} \le \frac{24}{100}$ across $5 < L \le 15.05$ and $s < \frac{1}{7}$ across $L \ge 15$.
  3. **Closing the mixed two-interior-$Q$ obstruction (`check_two_mid_interval`):** Our standalone zero-float verifier certifies `short`, `check_two_mid_interval`, and `long` across all **1,005** intervals $L \in [5.00, 15.05]$, and the $L \ge 15$ ($s \le 1/7$) certificates cover $[15, \infty)$.

### 3.2 Complete Classification of Incompatible $(C_5, C_7)$ and $(C_5, C_m)$ Pairs (Theorem 4.1)

Any edge-disjoint $(C_5, C_m)$ pair sharing $\le 3$ vertices is compatible. Up to graph isomorphism, there are **exact $8$** edge-disjoint incompatible $(C_5, C_7)$ pairs (fixing $C_1 = (0, 1, 2, 3, 4)$):

| Class | $|V|$ | $C_2$ | Exact $\kappa_P(C_1 \cup C_2)$ | Exact Farkas Dual Upper Bound |
|---|---:|---|---|---|
| `#0` | $8$ | `(0, 2, 4, 1, 5, 6, 7)` | $10$ | $10$ (`18` terms, all $D_{\max} \le 1$) |
| `#1` | $8$ | `(0, 2, 4, 5, 3, 6, 7)` | $10$ | $10$ (`24` terms, all $D_{\max} \le 1$) |
| `#2` | $8$ | `(0, 2, 5, 1, 3, 6, 7)` | **$\frac{361}{36} = 10 + \frac{1}{36}$** | $\frac{169}{24} + 3 D_{\max}$ (`18` terms: $\le \frac{298001}{30000} < \frac{361}{36}$ for $s \ge \frac{19}{100}$) |
| `#3` | $8$ | `(0, 2, 5, 1, 6, 4, 7)` | **$\frac{361}{36} = 10 + \frac{1}{36}$** | $\frac{169}{24} + 3 D_{\max}$ (`21` terms: $\le \frac{298001}{30000} < \frac{361}{36}$ for $s \ge \frac{19}{100}$) |
| `#4` | $8$ | `(0, 2, 5, 3, 6, 4, 7)` | $9$ | $9$ (`7` terms, all $D_{\max} \le 1$) |
| `#5` | $7$ | `(0, 2, 4, 1, 3, 5, 6)` | $\le \frac{17}{2}$ | $\frac{17}{2}$ (`10` terms, all $D_{\max} \le 1$) |
| `#6` | $7$ | `(0, 2, 4, 1, 5, 3, 6)` | $10$ | $10$ (`16` terms, all $D_{\max} \le 1$) |
| `#7` | $7$ | `(0, 2, 4, 5, 3, 1, 6)` | $9$ | $9$ (`18` terms, all $D_{\max} \le 1$) |

Subdividing one unshared $C_2$-edge of Class `#2` or `#3` with $m - 7$ vertices yields an $(m + 1)$-vertex edge-disjoint incompatible pair $(C_5, C_m)$ attaining $\max \kappa_P(C_5 \cup C_m) = m + 3 + \frac{1}{4(m + 2)} = Q_2(m + 5, 2, 1)$ for every odd $m \ge 7$.

### 3.3 Mixed-Pentagon Phase Transition ($3\nu > T + T_{\ge 7}$), Four-Site $B_2$ Exceedance, and Exact $B_2 \sqcup C_N$ Value (Theorem 4.3)

- **Why $Y(B_2) \le 8D$ fails on four sites ($s = \frac{1}{26}$):** On $B_2 = \{(0,1,2,3,4), (1,3,0,2,5)\}$, identifying $4 \equiv 1$ and $5 \equiv 0$ with $d(0,3) = d(1,2) = 2s^2$ and cross distances $D = 1 - s^2$ yields an admissible four-site Ptolemaic table (3-square SOS identity saturated at $(1,1,1,1)$; Lean 4: `b2FourSite_at_1_26_admissible_and_exceeds_8D`) with $Y(B_2) = 8D + 4s^2 = 8D + \frac{4}{676} > 8D$ at $s = \frac{1}{26}$.
- **Forced Pure-Pentagon Pairs & Five-Site Gap (Lean 4: `mixed_pentagon_forced_pairs`, `three_site_forced_pair_strict_gap`):** Capacity constraints $2p + 3r + b \le T_5$ and $b + 2a \le T_{\ge 7}$ force $p \ge \max(0, 3\nu - T - T_{\ge 7})$. Because every edge-disjoint incompatible pure-pentagon pair $P_2 \in \{K_5, B_2\}$ satisfies $\sum_{C \in P_2}(m(C) + c(C)) \ge 2$ under *every* 3-coloring $\sigma : V \to \{A, B, S\}$, Wang's $U(p_{\mathrm{wt}}, q_{\mathrm{wt}}, r_{\mathrm{wt}})$ majorization proves
  $$L_5(G, w) = L_3(G, w) \le W - T + \frac{\bigl[T - \nu - p\bigr]_+^2}{4\bigl(W - 2T + \min(T, \nu + p)\bigr)} < Q_2(W, T, \nu)$$
  whenever $3\nu > T + T_{\ge 7}$.
- **Two-Regime All-Site Proof of $\kappa_P(B_2 \sqcup C_N) = N + 7 + \frac{1}{4(N + 6)}$ ($N = 2j + 1 \ge 7$ odd) for Six-Vertex ($4$-Shared) $B_2$, $K_5$ Case, and $G_4$ Bounds:**
  - On the five-vertex incompatible pentagon pair $K_5 = (0,1,2,3,4) \cup (0,2,4,1,3)$, unit masses give $Y(K_5) \le \frac{25}{4}$ and $Y(C_N) \le N$, so $\kappa_P(K_5 \sqcup C_N) \le N + \frac{25}{4} < N + 7 + \frac{1}{4(N+6)}$ and $\kappa_P(K_5 \sqcup (C_5 \cup C_7)) \le \frac{293}{18} < \frac{1225}{68}$.
  - On the six-vertex incompatible pentagon pair $B_2$ with four shared vertices, when $b := Y(B_2)/8 \le D$, combining $Y(B_2) \le 8D$ with `dia:high` gives $(N + 7) + s - (N + 6)s^2 \le N + 7 + \frac{1}{4(N + 6)}$ (`b2_plus_cN_common_diameter_sharp`).
  - When $b > D$ ($\delta := b - D > 0$, $0 < s^2 < \frac{1}{50}$), applying Zhou's mass test to the joint $K_4 + C_N$ vector $U_{C_N} + \frac{x}{2}(\mathbf{A} + \mathbf{B})$ at $z = N + 6 = 2j + 7$, $x = z - j = j + 7$ gives $(z + \frac{1}{2})^2 \ge z(Y(C_N) + 8D) + G$ with $G \ge \frac{19}{14} x^2 \delta > 8 z \delta$ (`b2_plus_cN_gt_diameter_mixed_mass`), proving $Y(B_2) + Y(C_N) < N + 7 + \frac{1}{4(N + 6)}$.
  - At $N = 7$, $\kappa_P(B_2 \sqcup C_7) = \frac{729}{52} < \frac{169}{12} = Q_2(17, 3, 1)$, and on $G_4 = B_2 \sqcup (C_5 \cup C_7)$,
    $$\frac{1225}{68} = L_5(G_4) \le \kappa_P(G_4) \le 8 + \frac{361}{36} = \frac{649}{36} < \frac{289}{16} = Q_2(22, 4, 2).$$

### 3.4 Question 1: Three-Site Equality Rigidity & All 13,538 Bundled Pentagon Leaves (Theorem 5.1)

1. **Admissible Four-Site Extension $\{A, B, S, X\}$ (Lean 4: `fourSiteExtension_isAdmissible`):** Satisfies Ptolemy with equality on $(A, B, S, X)$ and rank-3 SOS copositivity, demonstrating that 3-site equality rigidity is genuinely combinatorial rather than purely metric.
2. **Step 1 (Zero-Excess Cycle Forcing Across All Regimes):** Certified across `301` intervals + `016` for $n \ge 9$, `600` outward-expanded intervals for $n = 7$, and **all `13,538` bundled pentagon certificate leaves** (`108` in `027`; `1,568` in `079` + `4,128` polynomials in `077`; `150` in `031` and `9,614` in `043` at $\tau = 9, \delta \ge \frac{141}{70756}$; `608` in `060` and `1,490` in `064` active-basis Farkas duals) in `verifiers/verify_pentagon_13538_leaves.py`.
3. **Step 2 & Unit-Weight Integrality (Lean 4: `step2_zero_excess_rigidity_bounds`, `three_site_profile_and_unit_integrality`):** Excludes fourth sites on every zero-excess cycle for $0 < H < \frac{1}{5}$, forcing profile $((n - 2)T + \nu, T - \nu, T - \nu)$ and $\nu = T - W_{AS} \in \mathbb{Z}$ on unit-weight decompositions.

---

## 4. Software Attribution & Licensing (Apache-2.0)

All verification scripts, certificate archives, and Lean 4 formalization files are licensed under the **Apache License, Version 2.0** (see [`LICENSE`](LICENSE), [`NOTICE`](NOTICE), and [`verifiers/LICENSE-Apache-2.0.txt`](verifiers/LICENSE-Apache-2.0.txt)); manuscript files in `paper/` are distributed under CC BY 4.0.

Portions of `verifiers/verify_ptolemaic_cycle_packings.py` (interval checkers adapted from `049-wiele-siedem/sprawdz.py`, `016-dziewiec/sprawdz.py`, and `047-wiele-nieparzyste/sprawdz.py`) and `verifiers/verify_pentagon_13538_leaves.py` + `verifiers/pentagon_13538_certs_1.json`..`7.json` (adapted from `027`, `031`, `034`, `036`, `043`, `060`, `064`, `077`, and `079`) are adapted under Apache-2.0 from Przemysław Lepiarz's companion archive [`https://github.com/przemeqq/quantum-network`](https://github.com/przemeqq/quantum-network) (release `v4.0`, December 2026); see [`NOTICE`](NOTICE) for a complete modification summary.

---

## 5. Repository Structure & Verification Commands

```text
ptolemaic-cycle-packings/
├── LICENSE                                      # Apache-2.0 (code/Lean) & CC BY 4.0 (manuscript)
├── NOTICE                                       # Apache-2.0 attribution & modification notice
├── README.md
├── SHA256SUMS                                   # Exact artifact integrity digests
├── paper/
│   ├── ptolemaic_cycle_packings.tex             # Authoritative LaTeX manuscript
│   └── ptolemaic_cycle_packings.pdf             # Compiled PDF preprint
├── verifiers/
│   ├── LICENSE-Apache-2.0.txt                   # Full Apache-2.0 license text (shipped in anc/)
│   ├── NOTICE.txt                               # Attribution & modification notice (shipped in anc/)
│   ├── README.txt                               # Ancillary reproduction instructions
│   ├── pentagon_13538_certs_1..7.json          # 7 JSON shards (<3 MiB each) of all 13,538 pentagon trees + Farkas duals
│   ├── verify_pentagon_13538_leaves.py          # Standalone stdlib zero-float 13,538-leaf verifier
│   └── verify_ptolemaic_cycle_packings.py       # Main zero-float Python verifier + 9-mutation --selftest
└── lean/
    ├── README.md
    ├── lean-toolchain                           # leanprover/lean4:v4.37.1
    ├── lakefile.toml                            # Zero external dependencies (Init only)
    ├── PtolemaicCyclePackings.lean              # Top-level module + 23-theorem #print axioms audit
    └── PtolemaicCyclePackings/
        ├── Basic.lean                           # Admissibility, 3-site SOS, 4-site {A,B,S,X} SOS + Ptolemy
        ├── Question2.lean                       # Q2 cancellation, (C_5,C_7) Farkas, 4-site B_2, B_2+C_N & 5-site gap
        └── Question1.lean                       # B_3 KKT+Ptolemy rigidity, Universal Step 2 bounds, nu integrality
```

### Run the Zero-Float Python Verifier (`--selftest`)

Requires only Python 3.10+ standard library (enforces `0` floating-point literals and `0` references to `float` via `ast.parse` across both verifier modules, executes all exact `Fraction` suites including all `13,538` pentagon leaves, and rejects `9/9` planted mathematical mutations):

```powershell
python -I -B -S verifiers/verify_ptolemaic_cycle_packings.py --selftest
```

### Build and Check the Zero-Import Lean 4 (`v4.37.1`) Formalization

```powershell
cd lean
lake build
```
