# Lean 4 Formalization (`PtolemaicCyclePackings`)

Zero-import (`Init`-only) Lean 4 formalization pinned to `leanprover/lean4:v4.37.1`, with zero `sorry`, zero `native_decide`, and zero custom axioms (`[propext, Classical.choice, Quot.sound]` verified via `#print axioms` on all 23 exported theorems).

## Exported Theorems

### `PtolemaicCyclePackings.Basic`
- `threeSite_mass_sos_identity`: Exact 2-square sum-of-squares decomposition of Zhou's copositive quadratic form on `{A, B, S}`.
- `threeSite_isAdmissible`: Full admissibility (`IsPseudometric ∧ IsPtolemaic ∧ IsMassAdmissible`) of `{A, B, S}` for all `0 ≤ u ≤ 1`.
- `fourSiteExtension_mass_sos_identity`: Exact 3-square sum-of-squares decomposition of Zhou's copositive form on the 4-site extension `{A, B, S, X}`.
- `fourSiteExtension_ptolemy_equality`: Exact Ptolemy equality on `(A, B, S, X)`.
- `fourSiteExtension_isAdmissible`: Full admissibility (`IsAdmissible 4`) of `{A, B, S, X}` for all `0 ≤ u ≤ 1`.

### `PtolemaicCyclePackings.Question2`
- `q2_diameter_cancellation`: Exact rational cancellation `(W - T) D + (T - ν) ((L + 1)(1 - D) + 1/(4 L)) = Q_2(W, T, ν)` at `L = (W - 2 T + ν)/(T - ν)`.
- `q2_bound_from_weighted_deficit`: Master mixed-length packing deduction from weighted deficit lower bounds.
- `q2_small_diameter_quarter_exclusion`: Mixed odd `n_C ≥ 7` small-diameter exclusion from Paper II `len:Ek` (`W ≥ 7 T`).
- `c5c7_pair2_attains_361_36`: Exact attainment of `361 / 36 = Q_2(12, 2, 1)` on the 8-vertex incompatible `(C_5, C_7)` Pair `#2`.
- `c5c7_pair2_farkas_upper_bound`: Exact 18-term Farkas certificate proving `Y(C_1) + Y(C_2) ≤ 169 / 24 + 3 D_max` across all 8-point pseudometrics satisfying `IsMassAdmissible 8` and `d_{ij} ≤ D_max`.
- `c5c7_pair2_strict_below_at_small_diameter`: Certifies `Y(C_1) + Y(C_2) ≤ 298001 / 30000 < 361 / 36` whenever `D_max ≤ 9639 / 10000` (`s ≥ 19 / 100`).
- `mixed_pentagon_forced_pairs`: Proves forced pure-pentagon pair weight `p ≥ 3 ν - T - T_{≥ 7}`.
- `three_site_forced_pair_strict_gap`: Proves that whenever `p > 0` and `0 ≤ 2 ν ≤ T` (`W ≥ 5 T`), the five-site / three-site forced-pair upper bound `W - T + [T - ν - p]_+^2 / (4 (W - 2 T + ν + p))` is strictly smaller than `Q_2(W, T, ν)`.
- `b2FourSite_mass_sos_identity` & `b2FourSite_at_1_26_admissible_and_exceeds_8D`: Certifies admissibility (`IsAdmissible 4`) of the four-site `B_2` distance table (`d_in = 2 s^2`, `d_cross = 1 - s^2`) via an exact 3-square SOS identity (saturated along `(1, 1, 1, 1)`) and verifies `Y(B_2) = 8 D + 4 / 676 > 8 D` at `s = 1 / 26`.
- `b2_plus_cN_common_diameter_sharp`, `b2_plus_cN_gt_diameter_mixed_mass`, & `b2_plus_c7_values`: Complete two-regime certification of `κ_P(B_2 ⊔ C_N) = N + 7 + 1 / (4 (N + 6)) < Q_2(N + 10, 3, 1)` across both `b ≤ D` and `b > D` (via the joint `K_4 + C_N` mass vector at `z = N + 6` giving `G ≥ (19 / 14) x^2 δ > 8 z δ`), together with `729 / 52 < 169 / 12` at `N = 7` and `1225 / 68 ≤ κ_P(G_4) ≤ 649 / 36 < 289 / 16` on `G_4`.

### `PtolemaicCyclePackings.Question1`
- `b3_equality_three_site_rigidity`: Direct KKT + Ptolemy proof of 3-site equality rigidity on `B_3` (`(8/5) x_p x_q ≤ 0` forces two of `x_0, x_1, x_2` to vanish and the third to equal `11 / 20` with `y = 11 / 20`).
- `same_color_ptolemy_identity` & `same_color_amgm_bound`: Exact algebraic decomposition `ℓ_i w_j + ℓ_j w_i = (1 + h_i)(1 + h_j)/2 - 2 δ_i δ_j ≤ (1/2)(1 + (h_i + h_j)/2)^2`.
- `step2_zero_excess_rigidity_bounds`: Universal Step 2 bounds across `0 < H < 1 / 5` (`J < 1 / 4`, `p_{ij} < 81 / 128`, 3-monochromatic exclusion, interior-`S` exclusion).
- `three_site_profile_and_unit_integrality`: 3-site edge-weight profile summation `((n - 2) T + ν, T - ν, T - ν)`, attainment identity, and integrality `ν = ↑(t_int - w_int)` on unit-weight decompositions.

## Build

```powershell
lake build
```
