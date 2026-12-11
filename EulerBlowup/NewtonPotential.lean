import EulerBlowup.BiotSavartVelocity
import EulerBlowup.NewtonKernelTaylor
import Mathlib.Analysis.Convolution

/-! The Newtonian potential integral in Section 3 and the continuous
Biot–Savart velocity obtained from the same compact vorticity. -/

namespace EulerBlowup
open MeasureTheory Set Filter
open scoped Topology Convolution
noncomputable section

theorem locallyIntegrable_inverse_square :
    LocallyIntegrable (fun z : Space => (‖z‖ ^ 2)⁻¹) volume := by
  intro x
  let A := ‖x‖ + 1
  refine ⟨Metric.ball 0 A, Metric.isOpen_ball.mem_nhds ?_, ?_⟩
  · simp [A]
  · apply (integrable_truncated_inverse_square A).integrableOn.congr_fun _ Metric.isOpen_ball.measurableSet
    intro y hy
    have h : ‖y‖ < A := by simpa using hy
    simp [h.le]

theorem locallyIntegrable_newtonGradientKernel :
    LocallyIntegrable newtonGradientKernel volume := by
  apply locallyIntegrable_inverse_square.mono
  · exact (by unfold newtonGradientKernel; fun_prop : Measurable newtonGradientKernel).aestronglyMeasurable
  · filter_upwards with z
    by_cases hz : z = 0
    · simp [newtonGradientKernel, hz]
    have hn := norm_pos_iff.mpr hz
    simp only [newtonGradientKernel, norm_smul, Real.norm_eq_abs, abs_inv,
      abs_pow, abs_of_nonneg (norm_nonneg z)]
    field_simp; rfl

theorem locallyIntegrable_inverse_norm : LocallyIntegrable (fun z : Space => ‖z‖⁻¹) volume := by
  apply (locallyIntegrable_inverse_square.add (continuous_const.locallyIntegrable
    (μ := volume) (f := fun _ : Space => (1 : ℝ)))).mono
  · exact (continuous_norm.measurable.inv).aestronglyMeasurable
  · filter_upwards with z
    change ‖‖z‖⁻¹‖ ≤ ‖(‖z‖^2)⁻¹ + 1‖
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ ‖z‖⁻¹),
      abs_of_nonneg (by positivity : 0 ≤ (‖z‖^2)⁻¹ + 1), ← inv_pow]
    nlinarith [sq_nonneg (‖z‖⁻¹ - 1/2)]

/-- The Newtonian vector potential, written as an integral. -/
def newtonPotential (ω : Space → Space) (x : Space) : Space :=
  (4 * Real.pi)⁻¹ • ∫ y, ‖x-y‖⁻¹ • ω y

theorem newtonPotential_integrable {ω : Space → Space} (hc : Continuous ω)
    (hs : HasCompactSupport ω) (x : Space) : Integrable (fun y => ‖x-y‖⁻¹ • ω y) :=
  hs.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ).flip hc locallyIntegrable_inverse_norm x

theorem newtonPotential_continuous {ω : Space → Space} (hc : Continuous ω)
    (hs : HasCompactSupport ω) : Continuous (newtonPotential ω) :=
  (hs.continuous_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ).flip hc
    locallyIntegrable_inverse_norm).const_smul _

theorem newtonPotential_bounded {ω : Space → Space} (hc : Continuous ω)
    (hs : HasCompactSupport ω) : ∃ B : ℝ, ∀ x, ‖newtonPotential ω x‖ ≤ B := by
  obtain ⟨M, hM⟩ := hs.exists_bound_of_continuous hc
  let k := fun z : Space => if ‖z‖ ≤ 1 then (‖z‖ ^ 2)⁻¹ else 0
  have hk : Integrable k := integrable_truncated_inverse_square 1
  have hω : Integrable (fun y => ‖ω y‖) volume := (hc.integrable_of_hasCompactSupport hs).norm
  refine ⟨‖(4 * Real.pi)⁻¹‖ * (M * (∫ z, k z) + ∫ y, ‖ω y‖), fun x => ?_⟩
  rw [newtonPotential, norm_smul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have hi := (integrable_comp_sub_left k x).2 hk
  calc
    _ ≤ ∫ y, M * k (x-y) + ‖ω y‖ := by
      apply norm_integral_le_of_norm_le ((hi.const_mul M).add hω)
      filter_upwards with y
      change ‖‖x-y‖⁻¹ • ω y‖ ≤ M * k (x-y) + ‖ω y‖
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      by_cases hd : ‖x-y‖ ≤ 1
      · simp only [k, if_pos hd]
        have hr : ‖x-y‖⁻¹ ≤ (‖x-y‖ ^ 2)⁻¹ := by
          by_cases hz : x-y = 0
          · simp [hz]
          apply (inv_anti₀ (by positivity : 0 < ‖x-y‖ ^ 2))
          simpa [sq] using mul_le_of_le_one_right (norm_nonneg (x-y)) hd
        have hp := mul_le_mul hr (hM y) (norm_nonneg (ω y)) (by positivity)
        linarith [norm_nonneg (ω y)]
      · simp only [k, if_neg hd, mul_zero, zero_add]
        exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ (le_of_not_ge hd))
    _ = _ := by rw [integral_add (hi.const_mul M) hω, integral_const_mul, integral_sub_left_eq_self]

/-- The potential vanishes at spatial infinity. -/
theorem newtonPotential_tendsto_zero {ω : Space → Space} (hc : Continuous ω)
    (hs : HasCompactSupport ω) : Tendsto (newtonPotential ω) (cocompact Space) (𝓝 0) := by
  obtain ⟨R, hR⟩ := hs.isBounded.subset_closedBall (0 : Space)
  have hω := (hc.integrable_of_hasCompactSupport (μ := volume) hs).norm
  let C := 2 * ‖(4 * Real.pi)⁻¹‖ * ∫ y, ‖ω y‖
  have hf : Tendsto (fun x : Space => C * ‖x‖⁻¹) (cocompact Space) (𝓝 0) := by
    simpa only [mul_zero] using
      ((tendsto_inv_atTop_zero.comp (tendsto_norm_cocompact_atTop (E := Space))).const_mul C)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero_norm' _ hf
  filter_upwards [tendsto_norm_cocompact_atTop.eventually_gt_atTop (max (2*R) 1)] with x hx
  rw [Real.norm_of_nonneg (norm_nonneg _), newtonPotential, norm_smul]
  have hx₀ : 0 < ‖x‖ := lt_trans zero_lt_one ((le_max_right _ _).trans_lt hx)
  have hbound : ‖∫ y, ‖x-y‖⁻¹ • ω y‖ ≤ (2 * ‖x‖⁻¹) * ∫ y, ‖ω y‖ := by
    rw [← integral_const_mul]
    apply norm_integral_le_of_norm_le (hω.const_mul _)
    filter_upwards with y
    by_cases hy : ω y = 0
    · simp [hy]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    have hyR := hR (subset_tsupport _ hy)
    rw [mem_closedBall_zero_iff] at hyR
    have hxy : ‖x‖ / 2 ≤ ‖x-y‖ := by
      linarith [norm_sub_norm_le x y, (le_max_left (2*R) 1).trans_lt hx]
    exact (inv_anti₀ (by positivity) hxy).trans_eq (by rw [inv_div]; ring)
  calc
    _ ≤ ‖(4 * Real.pi)⁻¹‖ * ((2 * ‖x‖⁻¹) * ∫ y, ‖ω y‖) := by gcongr
    _ = _ := by unfold C; ring

end
end EulerBlowup
