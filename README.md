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
and let $\nu := \sum_{I \in \mathcal{I}} \alpha_I$ ($\alpha_I \ge 0$, $\sum_{I \ni C} \alpha_I \le c_C$) be the weight of a fractional packing of **incompatible** cycle subfamilies (subfamilies admitting no $\{A, B, S\}$-coloring in which every cycle visits $S$ once and alternates between $A$ and $B$ along the remaining path).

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
| **Question 1** — Pentagons $n = 5$, $T = 3\nu$ ($B_3$ / triples) | **TRUE** (exact 3 sites, direct 10-line KKT + Ptolemy proof $\frac{8}{5} x_p x_q \le 0$) | Machine-checked in Lean 4 (`b3_equality_three_site_rigidity`) + standalone zero-float Python verifier |
| **Question 1** — Pentagons $n = 5$, all $T > 3\nu > 0$ | **TRUE** (exact 3 sites, $\nu \in \mathbb{Z}$ on unit decompositions) | Analytic + exact `Fraction` dual-certificate audit across upstream `079` (`1,568` leaves), `031` (`150` leaves), `043` (`9,614` leaves), `060` (`608` leaves), and `064` (`1,490` leaves) + Lean 4 Step 2 theorem |
| **Question 1** — 4-site metric extension $\{A, B, S, X\}$ | Exists metrically ($\mathcal{COP}_4$ rank-3 SOS + Ptolemy equality), **excluded combinatorially** at equality | Machine-checked in Lean 4 (`fourSiteExtension_isAdmissible`, `step2_zero_excess_rigidity_bounds`) + standalone zero-float Python verifier |
| **Question 2** — **All mixed odd cycle lengths $n_C \ge 7$**, arbitrary weights, arbitrary sites, all $0 \le 2\nu \le T$ | **TRUE (Theorem Q2-I)** — proved unconditionally in full | Standalone zero-float Python verifier (`1,005` intervals $[5.00, 15.05]$ including new `check_two_mid_interval` + $[15, \infty)$) + Lean 4 diameter-cancellation & reduction theorems |
| **Question 2** — All incompatible mixed pairs $(C_5, C_7)$ ($8$ isomorphism classes) and $(C_5, C_m)$ for odd $m \ge 7$ | **TRUE & SHARP** ($\max \kappa_P(C_5 \cup C_7) = \frac{361}{36}$, $\max \kappa_P(C_5 \cup C_m) = m + 3 + \frac{1}{4(m+2)}$) | Exhaustive $8$-class isomorphism enumerator + $8$ exact rational Farkas dual certificates in standalone zero-float Python verifier; Pair `#2` Farkas theorem + attainment machine-checked in Lean 4 |
| **Question 2** — All mixed odd lengths $n_C \ge 5$ with $\nu = 0$ (all sites) or $\le 5$ sites (all $0 \le 2\nu \le T$) | **TRUE (Theorem Q2-II)** | Analytic reduction via Paper II Theorem 1 ($b = T$) and Supplement A Theorem 4 ($\nu \le \beta$) |
| **Question 2** — **Mixed Pentagon Phase Transition ($3\nu > T + T_{\ge 7}$)** and $B_2 \sqcup C_N$ | **$Q_2$ holds but is STRICTLY SLACK** whenever $p \ge [3\nu - T - T_{\ge 7}]_+ > 0$ or on $B_2 \sqcup C_N$ ($\kappa_P(B_2 \sqcup C_N) = N + 7 + \frac{1}{4(N+6)} < Q_2$) | Machine-checked in Lean 4 (`mixed_pentagon_forced_pairs`, `b2_plus_cN_common_diameter_sharp`, `b2_plus_c7_values`) + standalone zero-float Python verifier |
| **Question 2** — Remaining Open Boundary | General $\ge 6$-site multi-subfamily mixed networks combining $n_C = 5$ ($T_5 > 0, \nu > 0$) with $n_C \ge 7$ outside single pairs | Open beyond $\le 5$ sites (no counterexample exists in any tested 6-, 7-, or 8-site mixed network) |

---

## 3. Core Proofs and Mathematical Contributions

### 3.1 Question 2: Full Unconditional Proof for Mixed Odd Lengths $n_C \ge 7$ (Theorem Q2-I)

Let $\mathcal{C}$ consist of cycles of arbitrary mixed odd lengths $n_C \ge 7$ with weights $c_C \ge 0$, $T = \sum_C c_C > 0$, $W = \sum_C n_C c_C \ge 7T$, and packing weight $0 \le 2\nu \le T$.
- For $\nu = 0$, treating $\mathcal{C}$ itself as an odd-cycle packing of weight $b = T$ ($W/b \ge 7 > 4$) in Lepiarz's unrestricted-length odd-cycle theorem (`odd.tex`, Theorem 1) immediately yields $\kappa_P(G, w) \le W - T + \frac{T^2}{4(W - 2T)} = Q_2(W, T, 0)$ (in fact for all $n_C \ge 5$).
- For $0 < 2\nu \le T$, fix an admissible pseudometric of diameter $D = 1 - s^2 > 0$ and define the **single global mixed scale**
  $$L := \frac{W - 2T + \nu}{T - \nu} = \frac{\bar{x} T + \nu}{T - \nu} > 5, \qquad \bar{x} := \frac{W - 2T}{T} \ge \max\!\left(5, \, \frac{L - 1}{2}\right),$$
  with common-diameter bonus $M_L(s) := \frac{(L + 1)s^2 + 1/(4L)}{D}$ and per-cycle normalized excess $e_C := \frac{Y_C}{D} - (n_C - 1)$, deficit $d_C := M_L(s) - e_C$.
  1. **Exact diameter cancellation (Lean 4: `q2_diameter_cancellation`):** Because $(T - \nu)(L + 1) = W - T$ holds identically regardless of individual cycle lengths,
     $$(W - T) D + (T - \nu) D M_L(s) = W - T + \frac{(T - \nu)^2}{4(W - 2T + \nu)} = Q_2(W, T, \nu).$$
  2. **Removing the common-length barrier $L \ge \frac{n_C - 1}{2}$:** In Supplement D alone, `eq:obwod` required $L \ge \frac{n_C - 1}{2}$, which fails whenever a long odd cycle (e.g. $C_{21}$) mixes with heptagons ($L \approx 6$). Combining Paper II's unrestricted-length small-diameter bound `len:Ek` ($s > 1/4 \implies \sum_C c_C Y_C \le W - T + \frac{6T - W}{16} < W - T$; Lean 4: `q2_small_diameter_quarter_exclusion`) with Paper II's large-diameter bound `dia:high` ($0 \le s \le 1/4 \implies e_C \le \frac{s}{1 - s} \le M_L(s)$ for *every* odd length $n_C$ without upper bound!) establishes both $d_C \ge 0$ for all $C \in \mathcal{C}$ and the uniform diameter upper bound
     $$s - \bar{x} s^2 > \frac{\bar{x} + 1}{4 L (L + 1)},$$
     which keeps $H = \frac{s}{1 - s} \le \frac{24}{100}$ across $5 < L \le 15.05$ and $s < \frac{1}{7}$ across $L \ge 15$. Moreover, $\frac{T}{\nu} = 1 + \frac{\bar{x} + 1}{L - \bar{x}} \ge 1 + \frac{6}{L - 5}$ holds for all $\bar{x} \ge 5$ on $5 < L < 8$.
  3. **Closing the sole new mixed combinatorial obstruction (`check_two_mid_interval`):** When cycles of length $n_C \ge 9$ mix into $5 < L \le 15$, a length-1 monochromatic path on $B$ can have *both* blocked endpoints $f, g$ assigned to **two distinct interior $Q$-side positions** on a single cycle $C$ of length $n_C \ge 9$ (impossible on $C_7$, which has only one interior $Q$-position). On $n_C \ge 9$, the inner path has $\ge 6$ edges, providing $\gamma = 2$ disjoint inner edge losses at both $f$ and $g$ while leaving the outer losses at $J_c, J_d$ free, and tightening $\xi_i \le E \ell_i$ when $\ell_i \le 1/3$. Our standalone zero-float verifier certifies `short`, `check_two_mid_interval`, and `long` across all **1,005** intervals $L \in [5.00, 15.05]$, and the $L \ge 15$ ($s \le 1/7$) certificates cover $[15, \infty)$.

### 3.2 Complete Classification of Incompatible $(C_5, C_7)$ Pairs & Refutation of Grid Artifacts

Any edge-disjoint $(C_5, C_m)$ pair sharing $\le 3$ vertices is compatible (an odd number of the three shared segments have matching parities, so placing $S$ at the opposite shared vertex yields a valid $\{A, B, S\}$-coloring). Up to graph isomorphism, there are **exact $8$** edge-disjoint incompatible $(C_5, C_7)$ pairs (fixing $C_1 = (0, 1, 2, 3, 4)$):

| Class | $V$ | $C_2$ | Exact $\kappa_P(C_1 \cup C_2)$ | Exact Farkas Dual Upper Bound |
|---|---:|---|---|---|
| `#0` | $8$ | `(0, 2, 4, 1, 5, 6, 7)` | $10$ | $10$ (`18` terms, all $D_{\max} \le 1$) |
| `#1` | $8$ | `(0, 2, 4, 5, 3, 6, 7)` | $10$ | $10$ (`24` terms, all $D_{\max} \le 1$) |
| `#2` | $8$ | `(0, 2, 5, 1, 3, 6, 7)` | **$\frac{361}{36} = 10 + \frac{1}{36}$** | $\frac{169}{24} + 3 D_{\max}$ (`18` terms: $\frac{298001}{30000} < \frac{361}{36}$ for $D_{\max} \le \frac{9639}{10000}$) |
| `#3` | $8$ | `(0, 2, 5, 1, 6, 4, 7)` | **$\frac{361}{36} = 10 + \frac{1}{36}$** | $\frac{169}{24} + 3 D_{\max}$ (`21` terms: $\frac{298001}{30000} < \frac{361}{36}$ for $D_{\max} \le \frac{9639}{10000}$) |
| `#4` | $8$ | `(0, 2, 5, 3, 6, 4, 7)` | $9$ | $9$ (`7` terms, all $D_{\max} \le 1$) |
| `#5` | $7$ | `(0, 2, 4, 1, 3, 5, 6)` | $\le \frac{17}{2}$ | $\frac{17}{2}$ (`10` terms, all $D_{\max} \le 1$) |
| `#6` | $7$ | `(0, 2, 4, 1, 5, 3, 6)` | $10$ | $10$ (`16` terms, all $D_{\max} \le 1$) |
| `#7` | $7$ | `(0, 2, 4, 5, 3, 1, 6)` | $9$ | $9$ (`18` terms, all $D_{\max} \le 1$) |

> **Why coarse simplex-grid tests gave `10.04167`:** Our Lean-formalized 18-term Farkas certificate (`c5c7_pair2_farkas_upper_bound`) proves $Y(C_1) + Y(C_2) \le \frac{169}{24} + 3 D_{\max}$ using *only* triangle inequalities and the single mass vector $m = (2,2,2,2,1,2,1,1)$. Without Ptolemy (or under coarse finite-grid copositivity sampling at $D_{\max} = 1$), the relaxation reaches $\frac{169}{24} + 3 = \frac{241}{24} = 10.041666\ldots$. Under exact continuous copositivity $\mathbf{1}\mathbf{1}^\top - 2D \in \mathcal{COP}_8$ + Ptolemy, $s \ge \frac{19}{100}$ gives $D_{\max} \le \frac{9639}{10000} \implies Y(C_1) + Y(C_2) \le \frac{298001}{30000} < \frac{361}{36}$, while $0 < s \le \frac{19}{100}$ at $L = 9$ is certified by `check_short_interval` + `check_two_mid_interval`, proving $\max \kappa_P(C_5 \cup C_7) = \frac{361}{36} = Q_2(12, 2, 1)$ (and more generally $\max \kappa_P(C_5 \cup C_m) = m + 3 + \frac{1}{4(m+2)}$ for all odd $m \ge 7$).

### 3.3 Sharp Mixed Pentagon Phase Transition ($3\nu > T + T_{\ge 7}$) & $B_2 \sqcup C_N$ Slackness

While a single mixed pair $(C_5, C_7)$ attains $Q_2(12, 2, 1) = \frac{361}{36}$ with 3-site profile $(9, 1, 1)$, pure incompatible pentagon pairs $B_2 = \{(0,1,2,3,4), (1,3,0,2,5)\}$ satisfy $Y(B_2) \le 8 D = 8 - 8 s^2$ (profile $(8, 0, 0)$).
- **Forced Pure-Pentagon Pairs (Lean 4: `mixed_pentagon_forced_pairs`):** In any mixed packing of weight $\nu = p + r + b + a$ into pure pentagon pairs ($p$), subfamilies using $\ge 3$ pentagons ($r$), mixed subfamilies using $\ge 1$ pentagon and $\ge 1$ long cycle ($b$), and subfamilies using $\ge 2$ long cycles ($a$), capacity constraints $2p + 3r + b \le T_5$ and $b + 2a \le T_{\ge 7}$ force
  $$p \ge [3\nu - T - T_{\ge 7}]_+, \qquad T = T_5 + T_{\ge 7}.$$
  At $T_{\ge 7} = 0$, this recovers Lepiarz's dense-pentagon threshold $3\nu - T > 0$ ($2\nu \le T < 3\nu$). Whenever $3\nu > T + T_{\ge 7}$ (for instance $T_5 = 3, T_7 = 1, T = 4, \nu = 2$ on $B_2 \sqcup (C_5 \cup C_7)$, where $p \ge 1$ forces $\kappa_P = \frac{1225}{68} < \frac{289}{16} = Q_2(22, 4, 2)$), **$Q_2(W, T, \nu)$ is strictly unattainable**.
- **Exact Value on $B_2 \sqcup C_N$ (Lean 4: `b2_plus_cN_common_diameter_sharp`):** Combining $Y(B_2) \le 8 - 8 s^2$ with $Y(C_N) \le (N - 1) + s - (N - 2)s^2$ yields the exact common-diameter maximum (attained by 3-site profile $(N + 6, 1, 1)$ at $s = \frac{1}{2(N + 6)}$):
  $$\kappa_P(B_2 \sqcup C_N) = N + 7 + \frac{1}{4(N + 6)} < N + 7 + \frac{1}{N + 5} = Q_2(N + 10, 3, 1),$$
  giving $\kappa_P(B_2 \sqcup C_7) = \frac{729}{52} < 8 + U_7 = \frac{281}{20} < \frac{169}{12} = Q_2(17, 3, 1)$ at $N = 7$.

### 3.4 Question 1: Positive Resolution — 3-Site Equality Rigidity & Integrality of $\nu$

1. **Why 4-Site Metric Extensions Require Combinatorial Exclusion:**
   On four sites $\{A, B, S, X\}$ with $0 < u \le 1$, define
   $$d(A, B) = 1 - u^2, \qquad d(A, S) = d(B, S) = d(S, X) = \frac{1 + u}{2}, \qquad d(A, X) = d(B, X) = \frac{1 - u^2}{2}.$$
   As proved in Lean 4 (`fourSiteExtension_isAdmissible`), this 4-site table satisfies Ptolemy **with equality** on $(A, B, S, X)$ and satisfies continuous copositivity via the exact rank-3 SOS decomposition
   $$(w_A + w_B + w_S + w_X)^2 - 4 \sum_{\alpha < \beta} w_\alpha w_\beta d_{\alpha\beta} = (1 - u^2)(w_B - w_A)^2 + \bigl(w_S - u(w_A + w_B + w_X)\bigr)^2 + (1 - u^2) w_X^2 \ge 0.$$
   Thus $\{A, B, S\}$ is *not* rigid purely as an abstract metric table; 3-site rigidity holds combinatorially because no $e_C = H$ cycle can visit $X$ (every odd-cycle assignment using $X$ has perimeter $\le (n - 1)D$), and the *only* zero-excess cycle assignment visiting $X$ that reaches $(n - 1)D$ is $(A, B, \dots, A, B, X)$ (all others lose at least $(\frac{1}{2} - H)D > \frac{3}{10}D$), where $X \notin V(I \setminus \{C_0\})$ would be private to $C_0$ in $I$ so recoloring $X \mapsto S$ would make $I$ compatible.

2. **Two-Step Proof of Question 1 Across All Odd $n \ge 7$ ($0 < 2\nu \le T$) and $n = 5$ ($T \ge 3\nu > 0$):**
   - **Step 1 (Zero-excess cycle forced in every packed subfamily):** Strict positivity of all obstruction margins across $n \ge 9$ (`047` exact minimum margin $\frac{27833650667}{379631904900} > 0$, `016` margin $> \frac{9}{100}$, plus KKT row-difference $\ell_i = L h_i \implies t_i = (1 - \frac{1}{L})\ell_i \implies \ell_i \ell_{i+1} = 0$ on zero-slack odd rims/paths), $n = 7$ (`049` certified across all 600 intervals under strict expansion $[L - \frac{1}{2000}, U + \frac{1}{2000}]$), and $n = 5$ (`027` on $T = 3\nu$; `079` + `077` on $3\nu < T < 6\nu$; and exact `Fraction` active-basis Farkas dual certificates across all `608` leaves of `060`, `1,490` leaves of `064`, `150` leaves of `031`, and `9,614` leaves of `043` on $T \ge 6\nu$, certifying $\delta = 0$ and $\min_{C \in B} e_C = 0$) proves that at equality, every packed subfamily $I$ ($\alpha_I > 0$) contains a cycle $C_0 \in I$ with $e_{C_0} = 0$, while every $C \in I \setminus \{C_0\}$ and every unused cycle ($q_C > 0$) satisfies $e_C = M_L(s) = H$, forcing $s = \frac{1}{2L} \in (0, \frac{1}{6})$ and yielding $\{P, Q, S\}$ via Paper II Lemmas `len:short-equality` and `len:three`.
   - **Step 2 (Universal Zero-Excess Cycle Rigidity Lemma, $0 < H < \frac{1}{5}$; Lean 4: `step2_zero_excess_rigidity_bounds`):**
     On $C_0 \in I$ with $e_{C_0} = 0$:
     1. Summing `len:three-pt` around $C_0$ yields $(1 - H) J_{C_0} \le H \implies J_{C_0} \le \frac{H}{1 - H} < \frac{1}{4}$.
     2. For any monochromatic edge $(i, j)$, writing $\ell_i = \frac{1 + h_i}{2} - \delta_i$ ($\delta_i \ge 0$) gives
        $$p_{ij} \le \ell_i w_j + \ell_j w_i = \frac{(1 + h_i)(1 + h_j)}{2} - 2 \delta_i \delta_j \le \frac{1}{2}\left(1 + \frac{h_i + h_j}{2}\right)^2 < \frac{81}{128} < \frac{2}{3},$$
        ruling out $\ge 3$ monochromatic edges ($(n - 3) + 3 \cdot \frac{81}{128} = (n - 1) - \frac{13}{128} < n - 1$). Thus $C_0$ has a unique monochromatic edge $(v_{n-1}, v_0)$ (say of color $P$).
     3. Site $S$ cannot appear at any interior vertex $v_{2r}$ ($1 \le 2r \le n - 2$), which would force perimeter $< (n - 3) + (1 + H) + \frac{81}{128} < (n - 1) - \frac{107}{640} < n - 1$.
     4. By incompatibility of $I$ with $I \setminus \{C_0\}$ (whose cycles already map into $\{P, Q, S\}$ with one $S$ and $n - 1$ alternating $P, Q$) and $2U + (n - 3) = (n - 2) + H < n - 1$ (excluding $v_0 = v_{n-1} = S$), both $v_0$ and $v_{n-1}$ lie in $V(I \setminus \{C_0\})$ at site $P$, forcing $d(v_{n-1}, v_0) = 0$. The remaining $n - 1$ edges each attain $D$, so by uniqueness of the diameter pair $\{P, Q\}$ in `len:three`, every vertex of $C_0$ lies in $\{P, Q\}$.
   - **Profile & Integrality of $\nu$ (Lean 4: `three_site_profile_and_unit_integrality`):** Summing $((n - 2)|I| + 1, |I| - 1, |I| - 1)$ over packed subfamilies and $(n - 2, 1, 1)$ over unused cycles gives total profile $((n - 2)T + \nu, \, T - \nu, \, T - \nu)$ on exact 3 sites $\{A, B, S\}$. On a unit-weight decomposition, $T \in \mathbb{Z}$ and the edge count $W_{AS} = T - \nu \in \mathbb{Z}$ between vertex classes $A$ and $S$ immediately imply $\nu = T - W_{AS} \in \mathbb{Z}$.

---

## 4. Repository Structure & Verification Commands

```text
ptolemaic-cycle-packings/
├── LICENSE                                  # Apache-2.0 (code/Lean) & CC BY 4.0 (manuscript)
├── README.md
├── SHA256SUMS                               # Exact artifact integrity digests
├── paper/
│   ├── ptolemaic_cycle_packings.tex         # Authoritative LaTeX manuscript
│   └── ptolemaic_cycle_packings.pdf         # Compiled 13-page PDF preprint
├── verifiers/
│   ├── README.txt                           # Ancillary reproduction instructions
│   └── verify_ptolemaic_cycle_packings.py   # Standalone stdlib zero-float Python verifier + 8-mutation --selftest
└── lean/
    ├── README.md
    ├── lean-toolchain                       # leanprover/lean4:v4.37.1
    ├── lakefile.toml                        # Zero external dependencies (Init only)
    ├── PtolemaicCyclePackings.lean          # Top-level module + #print axioms audit
    └── PtolemaicCyclePackings/
        ├── Basic.lean                       # Admissibility, 3-site SOS, 4-site {A,B,S,X} SOS + Ptolemy
        ├── Question2.lean                   # Q2 diameter cancellation, (C_5,C_7) 18-term Farkas, B_2+C_N & phase transition
        └── Question1.lean                   # B_3 KKT+Ptolemy rigidity, Universal Step 2 bounds, profile & nu integrality
```

### Run the Zero-Float Python Verifier (`--selftest`)

Requires only Python 3.10+ standard library (enforces `0` floating-point literals and `0` references to `float` via `ast.parse` self-inspection, then runs all exact `Fraction` suites and rejects 8 planted mathematical mutations):

```powershell
python verifiers/verify_ptolemaic_cycle_packings.py --selftest
```

### Build and Check the Zero-Import Lean 4 (`v4.37.1`) Formalization

```powershell
cd lean
lake build
```
