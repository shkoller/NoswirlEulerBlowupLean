import EulerBlowup.InitialSupport

namespace EulerBlowup

theorem abs_initialVorticity_le {α : ℝ} (χ : RingCutoff) (hα₀ : 0 < α)
    (hα : α < 1/3) {R : ℝ} (hR : 0 ≤ R) (Z : ℝ) :
    |initialVorticity α χ R Z| ≤ R ^ α := by
  have hcut (a b : ℝ) : 0 ≤ χ.toFun a * χ.toFun b ∧ χ.toFun a * χ.toFun b ≤ 1 :=
    ⟨mul_nonneg (χ.nonneg _) (χ.nonneg _), mul_le_one₀ (χ.le_one _) (χ.nonneg _) (χ.le_one _)⟩
  have hbound (a b : ℝ) : |R ^ α * (χ.toFun a * χ.toFun b)| ≤ R ^ α := by
    rw [abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hR _) (hcut a b).1)]
    exact mul_le_of_le_one_right (Real.rpow_nonneg hR _) (hcut a b).2
  by_cases h : ∃ n, (R,Z) ∈ upperRing α χ n ∪ reflectedRing α χ n
  · obtain ⟨n, hu | hl⟩ := h
    · rw [initialVorticity_on_upperRing hα₀ hα hu, neg_mul, abs_neg]
      exact hbound _ _
    · rw [initialVorticity_on_reflectedRing hα₀ hα hl]
      exact hbound _ _
  · rw [initialVorticity_zero_off_rings (not_exists.mp h), abs_zero]
    exact Real.rpow_nonneg hR _

theorem norm_cartesianInitialVorticity (α : ℝ) (χ : RingCutoff) (x : Space) :
    ‖cartesianInitialVorticity α χ x‖ =
      |initialVorticity α χ (cylindricalRadius x) (x 2)| := by
  let v : Space := WithLp.toLp 2 ![-x 1, x 0, 0]
  have hv : ‖v‖ = cylindricalRadius x := by
    have h := EuclideanSpace.real_norm_sq_eq v
    rw [Fin.sum_univ_three] at h
    change ‖v‖ ^ 2 = (-x 1)^2 + (x 0)^2 + (0:ℝ)^2 at h
    have hs := Real.sq_sqrt (by positivity : 0 ≤ x 0 ^ 2 + x 1 ^ 2)
    unfold cylindricalRadius
    nlinarith [norm_nonneg v, Real.sqrt_nonneg (x 0 ^ 2 + x 1 ^ 2)]
  change ‖(_ / cylindricalRadius x) • v‖ = _
  have hr : 0 ≤ cylindricalRadius x := Real.sqrt_nonneg _
  rw [norm_smul, hv, Real.norm_eq_abs, abs_div, abs_of_nonneg hr]
  by_cases h : cylindricalRadius x = 0
  · simp [h]
  · exact div_mul_cancel₀ _ h

theorem norm_cartesianInitialVorticity_le {α : ℝ} (χ : RingCutoff) (hα₀ : 0 < α)
    (hα : α < 1/3) (x : Space) :
    ‖cartesianInitialVorticity α χ x‖ ≤ cylindricalRadius x ^ α := by
  rw [norm_cartesianInitialVorticity]
  exact abs_initialVorticity_le χ hα₀ hα (Real.sqrt_nonneg _) _

/-- The explicit large-distance Hölder bound in Section 3. -/
theorem cartesianInitialVorticity_far {α : ℝ} (χ : RingCutoff) (hα₀ : 0 < α)
    (hα : α < 1/3) (x y : Space)
    (hxy : max (cylindricalRadius x) (cylindricalRadius y) ≤ 2 * ‖x-y‖) :
    ‖cartesianInitialVorticity α χ x - cartesianInitialVorticity α χ y‖ ≤
      2 ^ (1 + α) * ‖x-y‖ ^ α := by
  have bound (p : Space) (hp : cylindricalRadius p ≤ 2 * ‖x-y‖) :=
    (norm_cartesianInitialVorticity_le χ hα₀ hα p).trans
      (Real.rpow_le_rpow (Real.sqrt_nonneg _) hp hα₀.le)
  have hx := bound x ((le_max_left _ _).trans hxy)
  have hy := bound y ((le_max_right _ _).trans hxy)
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (norm_nonneg _)] at hx hy
  rw [Real.rpow_add (by norm_num : (0:ℝ) < 2), Real.rpow_one]
  linarith [norm_sub_le (cartesianInitialVorticity α χ x) (cartesianInitialVorticity α χ y)]

end EulerBlowup
