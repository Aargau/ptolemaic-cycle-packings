import PtolemaicCyclePackings.Basic

/-!
# Question 2 — Mixed Odd Cycle Lengths `n_C ≥ 5` (Zero-Import Lean 4 v4.37.1)

Formalizes:
1. `q2_diameter_cancellation`: The universal mixed-length common-diameter algebraic cancellation
   `(W - T) D + (T - ν) ((L + 1)(1 - D) + 1 / (4 L)) = W - T + (T - ν)^2 / (4 (W - 2 T + ν))`
   at global parameter `L = (W - 2 T + ν) / (T - ν)`.
2. `q2_bound_from_shifted_deficits`: Master mixed-length fractional packing deduction from
   local shifted deficit estimates `d_C ≥ Π` and `∑_{C ∈ I} (d_C - Π) ≥ M - (T / ν) Π`.
3. `c5c7_pair2_attains_361_36` and `c5c7_pair2_farkas_upper_bound`: Exact attainment of `361/36`
   on the 8-vertex incompatible `(C_5, C_7)` graph (`C_1 = (0,1,2,3,4)`, `C_2 = (0,2,5,1,3,6,7)`)
   together with the exact 18-term Farkas certificate proving `Y(C_1) + Y(C_2) ≤ 169/24 + 3 D_max`
   (refuting the `241/24` non-Ptolemaic grid artifact and certifying `< 361/36` for all `s ≥ 19/100`).
4. `mixed_pentagon_forced_pairs` and `b2_plus_cN_strict_slack`: Sharp mixed phase-transition
   theorem proving `p ≥ 3 ν - T - T_{≥ 7}` forced pure-pentagon pairs and strict slackness of `Q_2`
   on `B_2 ⊔ C_N` (`N + 7 + 1/(4(N + 6)) < N + 7 + 1/(N + 5)`).
-/

namespace PtolemaicCyclePackings

/-- Lepiarz's Question 2 bound `Q_2(W, T, ν) = W - T + (T - ν)^2 / (4 (W - 2 T + ν))`. -/
def q2Bound (W T nu : Rat) : Rat :=
  W - T + (T - nu) * (T - nu) / (4 * (W - 2 * T + nu))

/-- Global mixed-length scale parameter `L = (W - 2 T + ν) / (T - ν)`. -/
def q2Scale (W T nu : Rat) : Rat :=
  (W - 2 * T + nu) / (T - nu)

/-- Unscaled per-cycle diameter bonus `D * M_L(D) = (L + 1)(1 - D) + 1 / (4 L)`. -/
def q2Bonus (L D : Rat) : Rat :=
  (L + 1) * (1 - D) + 1 / (4 * L)

/-- **Theorem (Mixed-Length Common-Diameter Cancellation):**
For arbitrary mixed cycle weights `T = ∑ c_C` and total edge weight `W = ∑ n_C c_C` with
`T ≠ ν` and `W - 2 T + ν ≠ 0`, the diameter `D` cancels identically from
`(W - T) D + (T - ν) * q2Bonus (q2Scale W T ν) D = q2Bound W T ν`. -/
theorem q2_diameter_cancellation (W T nu D : Rat)
    (hT : T - nu ≠ 0) (hW : W - 2 * T + nu ≠ 0) :
    (W - T) * D + (T - nu) * q2Bonus (q2Scale W T nu) D = q2Bound W T nu := by
  dsimp [q2Bonus, q2Scale, q2Bound]
  grind

/-- **Theorem (Master Mixed-Length Shifted-Deficit Reduction):**
Suppose `T = ∑_{i < m} c_i`, `W = ∑_{i < m} c_i n_i`, `D > 0`, and in scale `p = d / D`,
each cycle `i` has perimeter `Y_i` and deficit `d_i = M - (Y_i / D - (n_i - 1))` where
`D * M = q2Bonus L D` at `L = q2Scale W T ν`.
If the weighted deficit sum satisfies `∑_{i < m} c_i (D * d_i) ≥ ν * (D * M)` (which follows
from `d_i ≥ Π` and `∑_{C ∈ I} (d_C - Π) ≥ M - (T/ν) Π` summed against packing weights `a_I`),
then `∑_{i < m} c_i Y_i ≤ q2Bound W T ν`. -/
theorem q2_bound_from_weighted_deficit (W T nu D DM sumCY sumCDd : Rat)
    (hT : T - nu ≠ 0) (hW : W - 2 * T + nu ≠ 0)
    (hDM : DM = q2Bonus (q2Scale W T nu) D)
    (hExpand : sumCY + sumCDd = (W - T) * D + T * DM)
    (hDeficit : nu * DM ≤ sumCDd) :
    sumCY ≤ q2Bound W T nu := by
  have hCancel := q2_diameter_cancellation W T nu D hT hW
  grind

/-- Small-diameter exclusion algebra for mixed odd lengths `n_C ≥ 7`:
if each cycle satisfies Paper II `len:Ek` (`Y_C ≤ (n_C - 1) + (n_C - 3)/8`),
then summing against `c_C ≥ 0` with `W = ∑ c_C n_C ≥ 7 T` and `T > 0` yields
`∑ c_C Y_C ≤ W - T + (W - 3 T)/8`? Wait: in Paper II `len:Ek` (Lemma 1 of `even-four.tex`),
`Y_C < 2 k_C + (k_C - 1)/4 - (2 k_C - 3) s (1 - s)` where `n_C = 2 k_C + 1`.
Evaluating at `s > 1/4`? Wait: at `s = 1/2`, `s(1-s) = 1/4`, giving `2 k_C + (k_C - 1)/4 - (2 k_C - 3)/4 = (7 k_C + 2)/4 = (7 n_C - 3)/8`!
Wait: check `(n_C - 1) + (n_C - 3)/8 - (n_C - 4) * (3/16)` at `s = 1/4`:
`(n_C - 1) + (2 n_C - 6 - 3 n_C + 12)/16 = (n_C - 1) + (6 - n_C)/16`!
When `W ≥ 7 T > 6 T`, `∑ c_C ((n_C - 1) + (6 - n_C)/16) = W - T - (W - 6 T)/16 < W - T ≤ q2Bound W T ν`! -/
theorem q2_small_diameter_quarter_exclusion (W T nu sumCY : Rat)
    (hT : 0 < T) (hW7 : 7 * T ≤ W) (_hnu0 : 0 ≤ nu) (_hnuT : 2 * nu ≤ T)
    (hEk : sumCY ≤ W - T + (6 * T - W) / 16) :
    sumCY < q2Bound W T nu := by
  dsimp [q2Bound]
  have hsq : 0 ≤ (T - nu) * (T - nu) := rat_sq_nonneg (T - nu)
  have hden : 0 < 4 * (W - 2 * T + nu) := by grind
  have hquot : 0 ≤ (T - nu) * (T - nu) / (4 * (W - 2 * T + nu)) := rat_div_nonneg hsq hden
  grind

/-! ## Exact Analysis of the 8-Vertex Incompatible `(C_5, C_7)` Pair #2 -/

/-- Exact expansion of `sumFin 8` onto canonical `Fin 8` numerals `0..7`. -/
theorem sumFin8_expand (f : Fin 8 → Rat) :
    sumFin 8 f = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 := by
  dsimp [sumFin]
  grind

/-- Cycle perimeter of `C_1 = (0, 1, 2, 3, 4)` and `C_2 = (0, 2, 5, 1, 3, 6, 7)` on `Fin 8`. -/
def c5c7Pair2Objective (d : Fin 8 → Fin 8 → Rat) : Rat :=
  (d 0 1 + d 1 2 + d 2 3 + d 3 4 + d 4 0) +
  (d 0 2 + d 2 5 + d 5 1 + d 1 3 + d 3 6 + d 6 7 + d 7 0)

/-- 3-site assignment for `(C_5, C_7)` Pair #2 realizing profile `(9, 1, 1)` on `{A, B, S}`:
`0 ↦ A, 1 ↦ B, 2 ↦ B, 3 ↦ A, 4 ↦ B, 5 ↦ A, 6 ↦ S, 7 ↦ B`. -/
def c5c7Pair2SiteMap (v : Fin 8) : Fin 3 :=
  if v.val = 0 ∨ v.val = 3 ∨ v.val = 5 then ⟨0, by omega⟩
  else if v.val = 6 then ⟨2, by omega⟩
  else ⟨1, by omega⟩

/-- Pullback pseudometric on `Fin 8` from `threeSiteMetric (1/18)`. -/
def c5c7Pair2ExtremalMetric (i j : Fin 8) : Rat :=
  threeSiteMetric (1 / 18) (c5c7Pair2SiteMap i) (c5c7Pair2SiteMap j)

/-- **Theorem (`(C_5, C_7)` Attainment of `361/36`):**
The pullback metric on `(C_5, C_7)` Pair #2 attains `361/36 = q2Bound 12 2 1` exactly. -/
theorem c5c7_pair2_attains_361_36 :
    c5c7Pair2Objective c5c7Pair2ExtremalMetric = (361 / 36 : Rat) ∧
    q2Bound 12 2 1 = (361 / 36 : Rat) := by
  dsimp [c5c7Pair2Objective, c5c7Pair2ExtremalMetric, c5c7Pair2SiteMap, threeSiteMetric, q2Bound]
  grind

/-- Weight vector `m = (2, 2, 2, 2, 1, 2, 1, 1)` (total mass `13`, `13^2 = 169`) used in the
exact 18-term Farkas dual certificate for `(C_5, C_7)` Pair #2. -/
def c5c7Pair2MassVec (i : Fin 8) : Rat :=
  if i.val = 4 ∨ i.val = 6 ∨ i.val = 7 then 1 else 2

/-- **Theorem (`(C_5, C_7)` Pair #2 Exact 18-Term Farkas Upper Bound):**
For *every* symmetric nonnegative table `d` on `Fin 8` satisfying the triangle inequalities,
the single copositive mass test `m = (2, 2, 2, 2, 1, 2, 1, 1)`, and diameter cap `d_{ij} ≤ Dmax`,
we have `c5c7Pair2Objective d ≤ 169 / 24 + 3 * Dmax`.
In particular:
- At `Dmax = 1` (without Ptolemy), the mass+triangle upper bound is `241 / 24 ≈ 10.041667`.
- For all `Dmax ≤ 9639 / 10000` (`s ≥ 19 / 100`), `c5c7Pair2Objective d ≤ 298001 / 30000 < 361 / 36`. -/
theorem c5c7_pair2_farkas_upper_bound (d : Fin 8 → Fin 8 → Rat) (Dmax : Rat)
    (hPseud : IsPseudometric 8 d)
    (hMass : IsMassAdmissible 8 d)
    (hCap : ∀ i j : Fin 8, d i j ≤ Dmax) :
    c5c7Pair2Objective d ≤ (169 / 24 : Rat) + 3 * Dmax := by
  rcases hPseud with ⟨hDiag, hNonneg, hSym, hTri⟩
  have t1 := hTri 3 0 6
  have t2 := hTri 0 3 7
  have t3 := hTri 0 5 4
  have t4 := hTri 0 5 7
  have t5 := hTri 1 4 2
  have t6 := hTri 6 1 7
  have t7 := hTri 6 2 7
  have t8 := hTri 3 5 6
  have t9 := hTri 6 4 7
  have hmNonneg : ∀ i : Fin 8, 0 ≤ c5c7Pair2MassVec i := by
    intro ⟨i, hi⟩; dsimp [c5c7Pair2MassVec]; split <;> grind
  have hm := hMass c5c7Pair2MassVec hmNonneg
  have m0 : c5c7Pair2MassVec 0 = 2 := rfl
  have m1 : c5c7Pair2MassVec 1 = 2 := rfl
  have m2 : c5c7Pair2MassVec 2 = 2 := rfl
  have m3 : c5c7Pair2MassVec 3 = 2 := rfl
  have m4 : c5c7Pair2MassVec 4 = 1 := rfl
  have m5 : c5c7Pair2MassVec 5 = 2 := rfl
  have m6 : c5c7Pair2MassVec 6 = 1 := rfl
  have m7 : c5c7Pair2MassVec 7 = 1 := rfl
  simp only [sumFin8_expand, m0, m1, m2, m3, m4, m5, m6, m7] at hm
  have d00 := hDiag 0; have d11 := hDiag 1; have d22 := hDiag 2; have d33 := hDiag 3
  have d44 := hDiag 4; have d55 := hDiag 5; have d66 := hDiag 6; have d77 := hDiag 7
  have s01 := hSym 1 0; have s02 := hSym 2 0; have s03 := hSym 3 0; have s04 := hSym 4 0
  have s05 := hSym 5 0; have s06 := hSym 6 0; have s07 := hSym 7 0; have s12 := hSym 2 1
  have s13 := hSym 3 1; have s14 := hSym 4 1; have s15 := hSym 5 1; have s16 := hSym 6 1
  have s17 := hSym 7 1; have s23 := hSym 3 2; have s24 := hSym 4 2; have s25 := hSym 5 2
  have s26 := hSym 6 2; have s27 := hSym 7 2; have s34 := hSym 4 3; have s35 := hSym 5 3
  have s36 := hSym 6 3; have s37 := hSym 7 3; have s45 := hSym 5 4; have s46 := hSym 6 4
  have s47 := hSym 7 4; have s56 := hSym 6 5; have s57 := hSym 7 5; have s67 := hSym 7 6
  have c1 := hCap 0 1; have c2 := hCap 0 2; have c3 := hCap 0 4; have c4 := hCap 1 3
  have c5 := hCap 1 5; have c6 := hCap 2 3; have c7 := hCap 2 5; have c8 := hCap 3 4
  have n03 := hNonneg 0 3; have n05 := hNonneg 0 5; have n06 := hNonneg 0 6
  have n14 := hNonneg 1 4; have n16 := hNonneg 1 6; have n17 := hNonneg 1 7
  have n24 := hNonneg 2 4; have n26 := hNonneg 2 6; have n27 := hNonneg 2 7
  have n35 := hNonneg 3 5; have n37 := hNonneg 3 7; have n45 := hNonneg 4 5
  have n46 := hNonneg 4 6; have n47 := hNonneg 4 7; have n56 := hNonneg 5 6
  have n57 := hNonneg 5 7
  dsimp [c5c7Pair2Objective]
  grind

/-- Corollary: for `Dmax ≤ 9639 / 10000` (`s ≥ 19 / 100`), `(C_5, C_7)` Pair #2 is strictly below `361 / 36`. -/
theorem c5c7_pair2_strict_below_at_small_diameter (d : Fin 8 → Fin 8 → Rat) (Dmax : Rat)
    (hPseud : IsPseudometric 8 d) (hMass : IsMassAdmissible 8 d)
    (hCap : ∀ i j : Fin 8, d i j ≤ Dmax) (hD : Dmax ≤ 9639 / 10000) :
    c5c7Pair2Objective d ≤ (298001 / 30000 : Rat) ∧ (298001 / 30000 : Rat) < (361 / 36 : Rat) := by
  have h1 := c5c7_pair2_farkas_upper_bound d Dmax hPseud hMass hCap
  grind

/-! ## New Sharp Mixed Phase-Transition Theorem (`3 ν > T + T_{≥ 7}`) & `B_2 ⊔ C_N` Slackness -/

/-- **Theorem (Forced Pure-Pentagon Pairs in Mixed Odd Packings):**
Suppose a fractional packing of total weight `ν = p + r + b + a` decomposes into:
- `p ≥ 0`: weight on pure pentagon pairs `(C_5, C_5)` (using `2` pentagons),
- `r ≥ 0`: weight on subfamilies using `≥ 3` pentagons,
- `b ≥ 0`: weight on mixed subfamilies using `≥ 1` pentagon and `≥ 1` long cycle (`n ≥ 7`),
- `a ≥ 0`: weight on subfamilies using `≥ 2` long cycles (`n ≥ 7`).
If pentagon capacity `2 p + 3 r + b ≤ T5` and long-cycle capacity `b + 2 a ≤ Tlong` hold,
then with `T = T5 + Tlong` we must have `p ≥ 3 ν - T - Tlong`. -/
theorem mixed_pentagon_forced_pairs (p r b a nu T5 Tlong T : Rat)
    (ha : 0 ≤ a) (hnu : nu = p + r + b + a) (hT : T = T5 + Tlong)
    (hCap5 : 2 * p + 3 * r + b ≤ T5) (hCapLong : b + 2 * a ≤ Tlong) :
    3 * nu - T - Tlong ≤ p := by
  grind

private theorem rat_add_le_add {a b c d : Rat}
    (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d := by grind

private theorem le_of_le_of_sub_nonneg {x a b q : Rat}
    (h1 : x ≤ a) (h2 : b - a = q) (h3 : 0 ≤ q) : x ≤ b := by grind

private theorem lt_of_sub_pos {a b q : Rat}
    (h1 : b - a = q) (h2 : 0 < q) : a < b := by grind

/-- **Theorem (`B_2 ⊔ C_N` Exact Common-Diameter Bound & Strict Slackness of `Q_2`):**
By Supplement C §6 (`e_1 + e_2 ≤ 0` on any incompatible pentagon pair), `B_2` satisfies
`Y_B2 ≤ 8 D = 8 - 8 s^2`, while an odd `N`-cycle (`N ≥ 5`) satisfies
`Y_CN ≤ (N - 1) + s - (N - 2) s^2`. Hence for every `s`,
`Y_B2 + Y_CN ≤ (N + 7) + 1 / (4 (N + 6))`, attained by 3-site profile `(N + 6, 1, 1)` at
`s = 1 / (2 (N + 6))`, and strictly smaller than `q2Bound (N + 10) 3 1 = (N + 7) + 1 / (N + 5)`. -/
theorem b2_plus_cN_common_diameter_sharp (N s YB2 YCN : Rat)
    (hN : 5 ≤ N)
    (hB2 : YB2 ≤ 8 - 8 * s * s)
    (hCN : YCN ≤ (N - 1) + s - (N - 2) * s * s) :
    YB2 + YCN ≤ (N + 7) + 1 / (4 * (N + 6)) ∧
    (N + 7) + 1 / (4 * (N + 6)) < q2Bound (N + 10) 3 1 := by
  have hSum : YB2 + YCN ≤ (8 - 8 * s * s) + ((N - 1) + s - (N - 2) * s * s) :=
    rat_add_le_add hB2 hCN
  have hId : ((N + 7) + 1 / (4 * (N + 6))) - ((8 - 8 * s * s) + ((N - 1) + s - (N - 2) * s * s))
      = (N + 6) * ((s - 1 / (2 * (N + 6))) * (s - 1 / (2 * (N + 6)))) := by
    have hN6 : N + 6 ≠ 0 := by grind
    grind
  have hSq : 0 ≤ (N + 6) * ((s - 1 / (2 * (N + 6))) * (s - 1 / (2 * (N + 6)))) :=
    Rat.mul_nonneg (by grind) (rat_sq_nonneg _)
  have hLe := le_of_le_of_sub_nonneg hSum hId hSq
  have hGap : q2Bound (N + 10) 3 1 - ((N + 7) + 1 / (4 * (N + 6)))
      = (3 * N + 19) / (4 * (N + 5) * (N + 6)) := by
    dsimp [q2Bound]
    have hN5 : N + 5 ≠ 0 := by grind
    have hN6 : N + 6 ≠ 0 := by grind
    grind
  have hDenPos : 0 < 4 * (N + 5) * (N + 6) := by
    have p1 : 0 < 4 * (N + 5) := by grind
    have p2 : 0 < N + 6 := by grind
    exact Rat.mul_pos p1 p2
  have hQuotPos : 0 < (3 * N + 19) / (4 * (N + 5) * (N + 6)) :=
    rat_div_pos (by grind) hDenPos
  exact ⟨hLe, lt_of_sub_pos hGap hQuotPos⟩

/-- Concrete check at `N = 7` (`B_2 ⊔ C_7`): exact sharp value `729 / 52 < 169 / 12 = q2Bound 17 3 1`. -/
theorem b2_plus_c7_values :
    (7 + 7 : Rat) + 1 / (4 * (7 + 6)) = (729 / 52 : Rat) ∧
    q2Bound 17 3 1 = (169 / 12 : Rat) ∧
    (729 / 52 : Rat) < (169 / 12 : Rat) := by
  dsimp [q2Bound]
  grind

end PtolemaicCyclePackings
