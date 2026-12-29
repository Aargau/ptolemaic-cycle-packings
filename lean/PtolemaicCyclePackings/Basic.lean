/-!
# Ptolemaic and Copositive Admissibility Foundations (Zero-Import Lean 4 v4.37.1)

Formalizes exact rational Ptolemaic + Zhou-copositive admissibility predicates,
the 3-site extremal table `{A, B, S}` with its sum-of-squares copositivity
decomposition, and our 4-site metric extension `{A, B, S, X}` with its exact
Ptolemy equalities and rank-3 sum-of-squares copositivity identity.
-/

namespace PtolemaicCyclePackings

/-- A finite symmetric pseudometric on `Fin k` over `Rat`. -/
def IsPseudometric (k : Nat) (d : Fin k → Fin k → Rat) : Prop :=
  (∀ i, d i i = 0) ∧
  (∀ i j, 0 ≤ d i j) ∧
  (∀ i j, d i j = d j i) ∧
  (∀ i j m, d i m ≤ d i j + d j m)

/-- Ptolemy's inequality across all quadruples of sites in `Fin k`. -/
def IsPtolemaic (k : Nat) (d : Fin k → Fin k → Rat) : Prop :=
  ∀ a b c e : Fin k, d a c * d b e ≤ d a b * d c e + d a e * d b c

/-- Zhou's continuous copositive mass test `4 ∑_{i < j} u_i u_j d_{ij} ≤ (∑_i u_i)^2`,
written symmetrically as `2 ∑_{i, j} u_i u_j d_{ij} ≤ (∑_i u_i)^2` since `d_{ii} = 0`
(equivalently `1 1ᵀ - 2 D ∈ COP_k`). -/
def sumFin : (k : Nat) → (Fin k → Rat) → Rat
  | 0, _ => 0
  | k + 1, f => sumFin k (fun i => f ⟨i.val, by omega⟩) + f ⟨k, by omega⟩

def IsMassAdmissible (k : Nat) (d : Fin k → Fin k → Rat) : Prop :=
  ∀ u : Fin k → Rat, (∀ i, 0 ≤ u i) →
    2 * sumFin k (fun i => sumFin k (fun j => u i * u j * d i j)) ≤
      (sumFin k u) * (sumFin k u)

/-- Full Lepiarz (2026) admissibility (1): pseudometric + Ptolemy + continuous copositive mass test. -/
def IsAdmissible (k : Nat) (d : Fin k → Fin k → Rat) : Prop :=
  IsPseudometric k d ∧ IsPtolemaic k d ∧ IsMassAdmissible k d

/-- Helper: squares over `Rat` are nonnegative. -/
theorem rat_sq_nonneg (x : Rat) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Rat.mul_nonneg h h
  · have hn : 0 ≤ -x := by grind
    have hmul : 0 ≤ (-x) * (-x) := Rat.mul_nonneg hn hn
    grind

/-- Helper: product of two nonnegative rationals is nonnegative. -/
theorem rat_mul_nonneg {x y : Rat} (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ x * y :=
  Rat.mul_nonneg hx hy

/-- Helper: quotient `a / b ≥ 0` for `a ≥ 0` and `b > 0`. -/
theorem rat_div_nonneg {a b : Rat} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ a / b := by
  apply Classical.byContradiction
  intro hnot
  have hneg : 0 < -(a / b) := by grind
  have hmul : 0 < (-(a / b)) * b := Rat.mul_pos hneg hb
  have hid : (-(a / b)) * b = -a := by
    have hbne : b ≠ 0 := by grind
    grind
  grind

/-- Helper: quotient `a / b > 0` for `a > 0` and `b > 0`. -/
theorem rat_div_pos {a b : Rat} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := by
  apply Classical.byContradiction
  intro hnot
  have hnonpos : 0 ≤ -(a / b) := by grind
  have hmul : 0 ≤ (-(a / b)) * b := Rat.mul_nonneg hnonpos (by grind)
  have hid : (-(a / b)) * b = -a := by
    have hbne : b ≠ 0 := by grind
    grind
  grind

/-- If `0 ≤ x`, `0 ≤ y`, and `x * y ≤ 0`, then `x = 0 ∨ y = 0`. -/
theorem rat_eq_zero_of_nonneg_mul_nonpos {x y : Rat}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x * y ≤ 0) : x = 0 ∨ y = 0 := by
  by_cases hx0 : x = 0
  · exact Or.inl hx0
  · by_cases hy0 : y = 0
    · exact Or.inr hy0
    · exfalso
      have hxp : 0 < x := by grind
      have hyp : 0 < y := by grind
      have hpos : 0 < x * y := Rat.mul_pos hxp hyp
      grind

/-! ## The 3-Site Extremal Metric `{A, B, S}` -/

/-- The canonical 3-site table `0 = A, 1 = B, 2 = S` with parameter `u`:
`d(A, B) = 1 - u^2`, `d(A, S) = d(B, S) = (1 + u) / 2`. -/
def threeSiteMetric (u : Rat) (i j : Fin 3) : Rat :=
  if i.val = j.val then 0
  else if (i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 0) then 1 - u * u
  else (1 + u) / 2

/-- Exact 2-square sum-of-squares identity for the 3-site mass form:
`(wA + wB + wS)^2 - 4 ((1 - u^2) wA wB + ((1 + u)/2)(wA + wB) wS)`
`= (wS - u (wA + wB))^2 + (1 - u^2)(wA - wB)^2`. -/
theorem threeSite_mass_sos_identity (u wA wB wS : Rat) :
    (wA + wB + wS) * (wA + wB + wS)
      - 4 * ((1 - u * u) * wA * wB + ((1 + u) / 2) * (wA + wB) * wS)
    = (wS - u * (wA + wB)) * (wS - u * (wA + wB))
      + (1 - u * u) * ((wA - wB) * (wA - wB)) := by
  grind

/-- Continuous copositivity (`IsMassAdmissible 3`) of the 3-site table for all `0 ≤ u ≤ 1`. -/
theorem threeSite_isMassAdmissible (u : Rat) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    IsMassAdmissible 3 (threeSiteMetric u) := by
  intro w _hw
  have h1u : 0 ≤ 1 - u * u := by
    have : (1 - u) * (1 + u) = 1 - u * u := by grind
    have h1 : 0 ≤ 1 - u := by grind
    have h2 : 0 ≤ 1 + u := by grind
    have hp := Rat.mul_nonneg h1 h2
    grind
  have hs1 : 0 ≤ (w ⟨2, by omega⟩ - u * (w ⟨0, by omega⟩ + w ⟨1, by omega⟩)) *
      (w ⟨2, by omega⟩ - u * (w ⟨0, by omega⟩ + w ⟨1, by omega⟩)) := rat_sq_nonneg _
  have hs2 : 0 ≤ (1 - u * u) * ((w ⟨0, by omega⟩ - w ⟨1, by omega⟩) *
      (w ⟨0, by omega⟩ - w ⟨1, by omega⟩)) :=
    Rat.mul_nonneg h1u (rat_sq_nonneg _)
  dsimp [sumFin, threeSiteMetric]
  grind

/-- Full admissibility (`IsAdmissible 3`) of the 3-site table for all `0 ≤ u ≤ 1`. -/
theorem threeSite_isAdmissible (u : Rat) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    IsAdmissible 3 (threeSiteMetric u) := by
  refine ⟨?_, ?_, threeSite_isMassAdmissible u hu0 hu1⟩
  · have h1u : 0 ≤ 1 - u * u := by
      have h1 : 0 ≤ 1 - u := by grind
      have h2 : 0 ≤ 1 + u := by grind
      have hp := Rat.mul_nonneg h1 h2
      grind
    have hsq : 0 ≤ u * u := rat_sq_nonneg u
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro ⟨i, hi⟩; simp [threeSiteMetric]
    · intro ⟨i, hi⟩ ⟨j, hj⟩; dsimp [threeSiteMetric]
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;>
      grind
    · intro ⟨i, hi⟩ ⟨j, hj⟩; dsimp [threeSiteMetric]
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;>
      grind
    · intro ⟨i, hi⟩ ⟨j, hj⟩ ⟨m, hm⟩; dsimp [threeSiteMetric]
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;>
      rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2) with rfl | rfl | rfl <;>
      grind
  · intro ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ ⟨e, he⟩
    have h1u : 0 ≤ 1 - u * u := by
      have h1 : 0 ≤ 1 - u := by grind
      have h2 : 0 ≤ 1 + u := by grind
      have hp := Rat.mul_nonneg h1 h2
      grind
    have h2 : 0 ≤ (1 + u) * (1 + u) := rat_sq_nonneg (1 + u)
    have h3 : 0 ≤ (1 - u * u) * (1 + u) := Rat.mul_nonneg h1u (by grind)
    have h4 : 0 ≤ (1 - u * u) * (1 - u * u) := rat_sq_nonneg (1 - u * u)
    dsimp [threeSiteMetric]
    rcases (by omega : a = 0 ∨ a = 1 ∨ a = 2) with rfl | rfl | rfl <;>
    rcases (by omega : b = 0 ∨ b = 1 ∨ b = 2) with rfl | rfl | rfl <;>
    rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2) with rfl | rfl | rfl <;>
    rcases (by omega : e = 0 ∨ e = 1 ∨ e = 2) with rfl | rfl | rfl <;>
    grind

/-! ## The 4-Site Admissible Extension `{A, B, S, X}` -/

/-- The 4-site metric extension `0 = A, 1 = B, 2 = S, 3 = X` where `X` is the
`A`--`B` midpoint at distance `(1 + u)/2` from `S`:
`d(A, B) = 1 - u^2`, `d(A, S) = d(B, S) = d(S, X) = (1 + u)/2`,
`d(A, X) = d(B, X) = (1 - u^2)/2`.
This proves that 4-site admissible extensions of `{A, B, S}` exist metrically;
Question 1's 3-site rigidity holds because no incompatible odd-cycle network
can realize `X` at equality. -/
def fourSiteExtension (u : Rat) (i j : Fin 4) : Rat :=
  if i.val = j.val then 0
  else if i.val = 2 ∨ j.val = 2 then (1 + u) / 2
  else if (i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 0) then 1 - u * u
  else (1 - u * u) / 2

/-- Exact 3-square sum-of-squares copositivity identity for `{A, B, S, X}`:
`(wA + wB + wS + wX)^2 - 4 ∑_{α < β} w_α w_β d_{αβ}`
`= (1 - u^2)(wB - wA)^2 + (wS - u(wA + wB + wX))^2 + (1 - u^2) wX^2`. -/
theorem fourSiteExtension_mass_sos_identity (u wA wB wS wX : Rat) :
    (wA + wB + wS + wX) * (wA + wB + wS + wX)
      - 4 * ((1 - u * u) * wA * wB
             + ((1 + u) / 2) * (wA + wB + wX) * wS
             + ((1 - u * u) / 2) * (wA + wB) * wX)
    = (1 - u * u) * ((wB - wA) * (wB - wA))
      + (wS - u * (wA + wB + wX)) * (wS - u * (wA + wB + wX))
      + (1 - u * u) * (wX * wX) := by
  grind

/-- Exact Ptolemy equality on the non-degenerate 4-tuple `(A, B, S, X)`. -/
theorem fourSiteExtension_ptolemy_equality (u : Rat) :
    let d := fourSiteExtension u
    d ⟨0, by omega⟩ ⟨1, by omega⟩ * d ⟨2, by omega⟩ ⟨3, by omega⟩
    = d ⟨0, by omega⟩ ⟨2, by omega⟩ * d ⟨1, by omega⟩ ⟨3, by omega⟩
      + d ⟨0, by omega⟩ ⟨3, by omega⟩ * d ⟨1, by omega⟩ ⟨2, by omega⟩ := by
  dsimp [fourSiteExtension]
  grind

/-- Full admissibility (`IsAdmissible 4`) of `{A, B, S, X}` for all `0 ≤ u ≤ 1`. -/
theorem fourSiteExtension_isAdmissible (u : Rat) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    IsAdmissible 4 (fourSiteExtension u) := by
  have h1u : 0 ≤ 1 - u * u := by
    have h1 : 0 ≤ 1 - u := by grind
    have h2 : 0 ≤ 1 + u := by grind
    have hp := Rat.mul_nonneg h1 h2
    grind
  have hsq : 0 ≤ u * u := rat_sq_nonneg u
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro ⟨i, hi⟩; simp [fourSiteExtension]
    · intro ⟨i, hi⟩ ⟨j, hj⟩; dsimp [fourSiteExtension]
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;>
      grind
    · intro ⟨i, hi⟩ ⟨j, hj⟩; dsimp [fourSiteExtension]
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;>
      grind
    · intro ⟨i, hi⟩ ⟨j, hj⟩ ⟨m, hm⟩; dsimp [fourSiteExtension]
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;>
      rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3) with rfl | rfl | rfl | rfl <;>
      grind
  · intro ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ ⟨e, he⟩
    have h2 : 0 ≤ (1 + u) * (1 + u) := rat_sq_nonneg (1 + u)
    have h3 : 0 ≤ (1 - u * u) * (1 + u) := Rat.mul_nonneg h1u (by grind)
    have h4 : 0 ≤ (1 - u * u) * (1 - u * u) := rat_sq_nonneg (1 - u * u)
    dsimp [fourSiteExtension]
    rcases (by omega : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3) with rfl | rfl | rfl | rfl <;>
    rcases (by omega : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3) with rfl | rfl | rfl | rfl <;>
    rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3) with rfl | rfl | rfl | rfl <;>
    rcases (by omega : e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3) with rfl | rfl | rfl | rfl <;>
    grind
  · intro w _hw
    let w0 := w ⟨0, by omega⟩
    let w1 := w ⟨1, by omega⟩
    let w2 := w ⟨2, by omega⟩
    let w3 := w ⟨3, by omega⟩
    have hs1 : 0 ≤ (1 - u * u) * ((w1 - w0) * (w1 - w0)) :=
      Rat.mul_nonneg h1u (rat_sq_nonneg _)
    have hs2 : 0 ≤ (w2 - u * (w0 + w1 + w3)) * (w2 - u * (w0 + w1 + w3)) :=
      rat_sq_nonneg _
    have hs3 : 0 ≤ (1 - u * u) * (w3 * w3) :=
      Rat.mul_nonneg h1u (rat_sq_nonneg _)
    have hId := fourSiteExtension_mass_sos_identity u w0 w1 w2 w3
    have hExpand :
        2 * sumFin 4 (fun i => sumFin 4 (fun j => w i * w j * fourSiteExtension u i j))
        = 4 * ((1 - u * u) * w0 * w1
               + ((1 + u) / 2) * (w0 + w1 + w3) * w2
               + ((1 - u * u) / 2) * (w0 + w1) * w3) := by
      simp [sumFin, fourSiteExtension, w0, w1, w2, w3]
      grind
    have hSum : sumFin 4 w = w0 + w1 + w2 + w3 := by
      simp [sumFin, w0, w1, w2, w3]
      grind
    rw [hExpand, hSum]
    grind

end PtolemaicCyclePackings
