import EulerBlowup.VelocityDecay
import Mathlib.MeasureTheory.Function.L2Space

/-! The finite kinetic energy assertion in Section 3, Step 2. -/

namespace EulerBlowup
open MeasureTheory Set

noncomputable section

/-- The explicit Biot–Savart initial velocity has finite kinetic energy. -/
theorem initialVelocity_memLp_two {α : ℝ} (χ : RingCutoff) (hα₀ : 0 < α) (hα : α < 1/3) :
    MemLp (initialVelocity α χ) 2 volume := by
  have hmeas : AEStronglyMeasurable (initialVelocity α χ) volume :=
    (initialVelocity_measurable χ hα₀ hα).aestronglyMeasurable
  apply (memLp_two_iff_integrable_sq_norm hmeas).2
  obtain ⟨B, hB⟩ := initialVelocity_bounded χ hα₀ hα
  obtain ⟨K, _, hdecay⟩ := initialVelocity_fourth_power_decay χ hα₀ hα
  let C := K * ∫ y, ‖y‖ ^ 2 * ‖cartesianInitialVorticity α χ y‖
  let ball := Metric.closedBall (0 : Space) 6
  have hball : Integrable (ball.indicator (fun _ : Space => B ^ 2)) :=
    (integrableOn_const (measure_closedBall_lt_top.ne)).integrable_indicator
      Metric.isClosed_closedBall.measurableSet
  have hout := (integrable_exterior_inverse_fourth (A := 6) (by norm_num)).const_mul (C^2)
  apply (hball.add hout).mono' (hmeas.norm.pow 2)
  apply Filter.Eventually.of_forall
  intro x
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  change ‖initialVelocity α χ x‖ ^ 2 ≤ ball.indicator (fun _ => B ^ 2) x +
    C ^ 2 * (if 6 < ‖x‖ then (‖x‖ ^ 4)⁻¹ else 0)
  by_cases hx : ‖x‖ ≤ 6
  · have hmem : x ∈ ball := by simpa [ball, Metric.mem_closedBall] using hx
    simp only [Set.indicator_of_mem hmem, if_neg (not_lt.mpr hx), mul_zero, add_zero]
    exact pow_le_pow_left₀ (norm_nonneg _) (hB x) 2
  · have hx' := lt_of_not_ge hx
    have hn : x ∉ ball := by simpa [ball, Metric.mem_closedBall] using hx
    simp only [Set.indicator_of_notMem hn, if_pos hx', zero_add]
    have hf : ‖initialVelocity α χ x‖ ≤ C * (‖x‖ ^ 4)⁻¹ :=
      (hdecay x hx'.le).trans_eq (by dsimp [C]; ring)
    have hge : 1 ≤ ‖x‖ ^ 4 := one_le_pow₀ (by linarith)
    have hd : 0 ≤ (‖x‖ ^ 4)⁻¹ := by positivity
    calc
      _ ≤ (C * (‖x‖ ^ 4)⁻¹) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hf 2
      _ ≤ C ^ 2 * (‖x‖ ^ 4)⁻¹ := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_left (by
          rw [sq]
          exact mul_le_of_le_one_right hd (inv_le_one_of_one_le₀ hge)) (sq_nonneg C)

end

end EulerBlowup
