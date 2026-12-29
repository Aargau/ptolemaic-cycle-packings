import PtolemaicCyclePackings.Basic

/-!
# Question 1 — Odd-Cycle 3-Site Equality Rigidity & Integrality of `ν` (Zero-Import Lean 4 v4.37.1)

Formalizes:
1. `b3_equality_three_site_rigidity`: Direct exact algebraic proof of 3-site equality rigidity on
   Lepiarz's pentagon triple `B_3 = {(0,1,2,3,4), (0,3,5,1,6), (1,4,6,3,7)}` (`n = 5, T = 3, ν = 1`,
   `κ_P = 121/10`), proving from the saturated `(5, 3, 1, 1, 1)` mass test + Ptolemy that at least
   two of `x_0, x_1, x_2` vanish, forcing the unique 3-site table `(99/100, 11/20, 11/20)`.
2. `step2_zero_excess_rigidity_bounds`: Universal Step 2 inequalities valid across the entire odd-cycle
   diameter range `0 < H < 1/5` (`0 < s < 1/6`, covering all `n ≥ 7, 0 < 2 ν ≤ T` and `n = 5, T ≥ 3 ν > 0`):
   - `J_{C_0} ≤ H / (1 - H) < 1 / 4`,
   - exact monochromatic Ptolemy identity `ℓ_i w_j + ℓ_j w_i = (1 + h_i)(1 + h_j)/2 - 2 δ_i δ_j < 81/128`,
   - exclusion of `≥ 3` monochromatic edges (`3 * (81/128) + (n - 3) < n - 1`),
   - exclusion of `S` at interior cycle positions (`(n - 3) + (1 + H) + 81/128 < n - 1`).
3. `three_site_profile_and_unit_integrality`: Profile aggregation across packed subfamilies and
   unused cycles yielding `((n - 2) T + ν, T - ν, T - ν)`, together with the exact deduction that
   unit-weight equality decompositions have integral packing weight `ν ∈ ℤ`.
-/

namespace PtolemaicCyclePackings

/-! ## Direct Exact Algebraic 3-Site Rigidity of `B_3` (`n = 5, T = 3, ν = 1`) -/

/-- **Theorem (`B_3` Exact Algebraic 3-Site Rigidity):**
Suppose `x0, x1, x2 ≥ 0` and `y0, y1, y2, d01, d02, d12` represent distances from sites `B`, `A`,
and pairwise among the three candidate `S`-vertices `{v_0, v_1, v_2}` at equality `121 / 10` on `B_3`,
where:
- the saturated `(5, 3, 1, 1, 1)` mass-test KKT rows give `d(A, B) = 99 / 100`,
  `x0 + x1 + x2 = 11 / 20`, and `y_p = 99 / 100 - (4 / 5) x_p` for `p ∈ {0, 1, 2}`;
- cycle perimeter saturation gives `d01 = x0 + x1`, `d02 = x0 + x2`, `d12 = x1 + x2`;
- Ptolemy on `(A, B, v_p, v_q)` gives `(99 / 100) * d_{pq} ≤ y_p * x_q + y_q * x_p`.
Then **exact two of `(x0, x1, x2)` are `0` and the third equals `11 / 20` with `y = 11 / 20`**,
collapsing `{A, B, v_0, v_1, v_2}` onto exact 3 sites with distances `(99/100, 11/20, 11/20)`. -/
theorem b3_equality_three_site_rigidity
    (x0 x1 x2 y0 y1 y2 d01 d02 d12 : Rat)
    (hx0 : 0 ≤ x0) (hx1 : 0 ≤ x1) (hx2 : 0 ≤ x2)
    (hsum : x0 + x1 + x2 = 11 / 20)
    (hy0 : y0 = 99 / 100 - (4 / 5) * x0)
    (hy1 : y1 = 99 / 100 - (4 / 5) * x1)
    (hy2 : y2 = 99 / 100 - (4 / 5) * x2)
    (hd01 : d01 = x0 + x1) (hd02 : d02 = x0 + x2) (hd12 : d12 = x1 + x2)
    (hPtol01 : (99 / 100) * d01 ≤ y0 * x1 + y1 * x0)
    (hPtol02 : (99 / 100) * d02 ≤ y0 * x2 + y2 * x0)
    (hPtol12 : (99 / 100) * d12 ≤ y1 * x2 + y2 * x1) :
    (x0 = 11 / 20 ∧ y0 = 11 / 20 ∧ x1 = 0 ∧ x2 = 0) ∨
    (x1 = 11 / 20 ∧ y1 = 11 / 20 ∧ x0 = 0 ∧ x2 = 0) ∨
    (x2 = 11 / 20 ∧ y2 = 11 / 20 ∧ x0 = 0 ∧ x1 = 0) := by
  have hId01 : y0 * x1 + y1 * x0 - (99 / 100) * d01 = -(8 / 5) * (x0 * x1) := by grind
  have hId02 : y0 * x2 + y2 * x0 - (99 / 100) * d02 = -(8 / 5) * (x0 * x2) := by grind
  have hId12 : y1 * x2 + y2 * x1 - (99 / 100) * d12 = -(8 / 5) * (x1 * x2) := by grind
  have hp01 : x0 * x1 ≤ 0 := by
    apply Classical.byContradiction; intro h; have hp : 0 < x0 * x1 := by grind
    have hm : 0 < (8 / 5 : Rat) * (x0 * x1) := Rat.mul_pos (by grind) hp
    grind
  have hp02 : x0 * x2 ≤ 0 := by
    apply Classical.byContradiction; intro h; have hp : 0 < x0 * x2 := by grind
    have hm : 0 < (8 / 5 : Rat) * (x0 * x2) := Rat.mul_pos (by grind) hp
    grind
  have hp12 : x1 * x2 ≤ 0 := by
    apply Classical.byContradiction; intro h; have hp : 0 < x1 * x2 := by grind
    have hm : 0 < (8 / 5 : Rat) * (x1 * x2) := Rat.mul_pos (by grind) hp
    grind
  rcases rat_eq_zero_of_nonneg_mul_nonpos hx0 hx1 hp01 with h0 | h1
  · rcases rat_eq_zero_of_nonneg_mul_nonpos hx1 hx2 hp12 with h1' | h2'
    · exact Or.inr (Or.inr ⟨by grind, by grind, h0, h1'⟩)
    · exact Or.inr (Or.inl ⟨by grind, by grind, h0, h2'⟩)
  · rcases rat_eq_zero_of_nonneg_mul_nonpos hx0 hx2 hp02 with h0' | h2'
    · exact Or.inr (Or.inr ⟨by grind, by grind, h0', h1⟩)
    · exact Or.inl ⟨by grind, by grind, h1, h2'⟩

/-! ## Universal Step 2 (`e_{C_0} = 0`) Rigidity Inequalities Across `0 < H < 1/5` -/

/-- Exact same-color Ptolemy identity: when `ℓ_i = (1 + h_i)/2 - δ_i` and `w_i = (1 + h_i)/2 + δ_i`
for `i, j` of the same tie-broken color (`δ_i, δ_j ≥ 0`),
`ℓ_i w_j + ℓ_j w_i = (1 + h_i)(1 + h_j)/2 - 2 δ_i δ_j`. -/
theorem same_color_ptolemy_identity (hi hj li wi lj wj di dj : Rat)
    (hli : li = (1 + hi) / 2 - di) (hwi : wi = (1 + hi) / 2 + di)
    (hlj : lj = (1 + hj) / 2 - dj) (hwj : wj = (1 + hj) / 2 + dj) :
    li * wj + lj * wi = (1 + hi) * (1 + hj) / 2 - 2 * di * dj := by
  grind

/-- AM-GM bound `(1 + h_i)(1 + h_j)/2 ≤ (1/2) (1 + (h_i + h_j)/2)^2`. -/
theorem same_color_amgm_bound (hi hj : Rat) :
    (1 + hi) * (1 + hj) / 2 ≤ (1 / 2 : Rat) * ((1 + (hi + hj) / 2) * (1 + (hi + hj) / 2)) := by
  have hsq : 0 ≤ (hi - hj) * (hi - hj) := rat_sq_nonneg (hi - hj)
  grind

/-- **Theorem (Universal Step 2 Zero-Excess Cycle Exclusions, `0 < H < 1/5`):**
For any odd cycle length `n ≥ 5`, parameter `0 < H < 1 / 5` (`0 < s < 1 / 6`), and cycle height
sum `0 ≤ J` satisfying `(1 - H) J ≤ H` (from summing `len:three-pt` around a zero-excess cycle `e_{C_0} = 0`):
1. `J < 1 / 4`;
2. Every monochromatic edge `(i, j)` with `h_i, h_j ≥ 0`, `h_i + h_j ≤ J`, `δ_i, δ_j ≥ 0`, and
   `p_{ij} ≤ (1 + h_i)(1 + h_j)/2 - 2 δ_i δ_j` satisfies `p_{ij} < 81 / 128`;
3. Three monochromatic edges would force perimeter `< (n - 3) + 3 * (81 / 128) = (n - 1) - 13 / 128 < n - 1`;
4. Placing `S` at an interior vertex (two incident edges `≤ (1 + H)/2` each, plus one monochromatic edge `< 81/128`,
   plus `n - 3` edges `≤ 1`) forces perimeter `< (n - 1) - 107 / 640 < n - 1`. -/
theorem step2_zero_excess_rigidity_bounds
    (n H J hi hj di dj pij : Rat)
    (_hn : 5 ≤ n) (_hH0 : 0 < H) (hH1 : H < 1 / 5)
    (_hJ0 : 0 ≤ J) (hJH : (1 - H) * J ≤ H)
    (hhi : 0 ≤ hi) (hhj : 0 ≤ hj) (hhsum : hi + hj ≤ J)
    (hdi : 0 ≤ di) (hdj : 0 ≤ dj)
    (hpij : pij ≤ (1 + hi) * (1 + hj) / 2 - 2 * di * dj) :
    J < (1 / 4 : Rat) ∧
    pij < (81 / 128 : Rat) ∧
    (n - 3) + 3 * pij < n - 1 ∧
    (n - 3) + (1 + H) + pij < (n - 1) - (107 / 640 : Rat) := by
  -- 1. Prove `J < 1/4` from `(1 - H) J ≤ H < 1/5` and `4/5 < 1 - H`
  have hJlt : J < 1 / 4 := by
    apply Classical.byContradiction
    intro hge
    have hJge : (1 / 4 : Rat) ≤ J := by grind
    have h1mH : (4 / 5 : Rat) < 1 - H := by grind
    have hprod : (4 / 5 : Rat) * (1 / 4) < (1 - H) * J := by
      have hsub1 : 0 < (1 - H) - 4 / 5 := by grind
      have hsub2 : 0 ≤ J - 1 / 4 := by grind
      have hp1 := Rat.mul_pos hsub1 (by grind : (0 : Rat) < J)
      have hp2 := Rat.mul_nonneg (by grind : (0 : Rat) ≤ 4 / 5) hsub2
      have hexp : ((1 - H) - 4 / 5) * J + (4 / 5 : Rat) * (J - 1 / 4)
          = (1 - H) * J - (4 / 5 : Rat) * (1 / 4) := by grind
      grind
    grind
  -- 2. Prove `pij < 81 / 128`
  have hdd : 0 ≤ di * dj := Rat.mul_nonneg hdi hdj
  have hamgm := same_color_amgm_bound hi hj
  have hs_lt : 1 + (hi + hj) / 2 < 9 / 8 := by grind
  have hsq_lt : (1 + (hi + hj) / 2) * (1 + (hi + hj) / 2) < (9 / 8 : Rat) * (9 / 8) := by
    have hdiff : 0 < (9 / 8 : Rat) - (1 + (hi + hj) / 2) := by grind
    have hsum2 : 0 < (9 / 8 : Rat) + (1 + (hi + hj) / 2) := by grind
    have hp := Rat.mul_pos hdiff hsum2
    have hexp : ((9 / 8 : Rat) - (1 + (hi + hj) / 2)) * ((9 / 8 : Rat) + (1 + (hi + hj) / 2))
        = (9 / 8 : Rat) * (9 / 8) - (1 + (hi + hj) / 2) * (1 + (hi + hj) / 2) := by grind
    grind
  have hdd2 : (1 + hi) * (1 + hj) / 2 - 2 * di * dj ≤ (1 + hi) * (1 + hj) / 2 := by grind
  have hpij_lt : pij < 81 / 128 := by grind
  refine ⟨hJlt, hpij_lt, by grind, by grind⟩

/-! ## Profile Aggregation & Unit-Weight Integrality of `ν` -/

/-- **Theorem (3-Site Edge-Weight Profile & Integrality of `ν` on Unit Decompositions):**
Suppose every packed incompatible subfamily `I` of size `m_I` contributes 3-site edge weights
`((n - 2) m_I + 1, m_I - 1, m_I - 1)` weighted by `α_I`, and unused cycle weights sum to `Q_unused`,
so that `∑ α_I = ν` and `∑ m_I α_I + Q_unused = T`.
1. The total 3-site edge weights `(W_AB, W_AS, W_BS)` equal `((n - 2) T + ν, T - ν, T - ν)`.
2. At `u = (T - ν) / (2 ((n - 2) T + ν))`, this 3-site profile evaluates to
   `T (n - 1) + (T - ν)^2 / (4 ((n - 2) T + ν))` (Theorem 1's bound!).
3. If the cycle decomposition has unit weights (`T = ↑t_int` and `W_AS = ↑w_int` for integers
   `t_int, w_int : Int`, since every edge has unit weight and partitioned classes `A, S` have an
   integer number of edges between them), then `ν` is an integer: `ν = ↑(t_int - w_int)`. -/
theorem three_site_profile_and_unit_integrality
    (n T nu sumMAlpha Qunused WAB WAS WBS : Rat) (tInt wInt : Int)
    (hCap : sumMAlpha + Qunused = T)
    (hWAB : WAB = (n - 2) * sumMAlpha + nu + (n - 2) * Qunused)
    (hWAS : WAS = (sumMAlpha - nu) + Qunused)
    (hWBS : WBS = (sumMAlpha - nu) + Qunused)
    (hDen : (n - 2) * T + nu ≠ 0)
    (hTint : T = (tInt : Rat))
    (hWint : WAS = (wInt : Rat)) :
    WAB = (n - 2) * T + nu ∧
    WAS = T - nu ∧
    WBS = T - nu ∧
    (let u := (T - nu) / (2 * ((n - 2) * T + nu))
     WAB * (1 - u * u) + WAS * ((1 + u) / 2) + WBS * ((1 + u) / 2)
       = T * (n - 1) + (T - nu) * (T - nu) / (4 * ((n - 2) * T + nu))) ∧
    nu = ((tInt - wInt : Int) : Rat) := by
  refine ⟨by grind, by grind, by grind, ?_, ?_⟩
  · grind
  · grind

end PtolemaicCyclePackings
