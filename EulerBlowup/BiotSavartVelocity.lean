import EulerBlowup.BiotSavartIntegrability
import Mathlib.Geometry.Euclidean.Angle.Unoriented.CrossProduct
import Mathlib.MeasureTheory.Group.Integral

/-! Absolute convergence and boundedness for the Biot–Savart integral
in the definition of the initial velocity. -/

namespace EulerBlowup
open MeasureTheory Set

noncomputable section

def cartesianCross (a b : Space) : Space :=
  WithLp.toLp 2 (crossProduct (WithLp.ofLp a) (WithLp.ofLp b))

theorem norm_cartesianCross_le (a b : Space) : ‖cartesianCross a b‖ ≤ ‖a‖ * ‖b‖ := by
  rw [cartesianCross, InnerProductGeometry.norm_ofLp_crossProduct]
  exact mul_le_of_le_one_right (by positivity) (Real.sin_le_one _)

theorem continuous_cartesianCross : Continuous (fun p : Space × Space => cartesianCross p.1 p.2) := by
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro i
  have h₁ (k : Fin 3) : Continuous (fun p : Space × Space => p.1 k) :=
    (PiLp.continuous_apply 2 _ k).comp continuous_fst
  have h₂ (k : Fin 3) : Continuous (fun p : Space × Space => p.2 k) :=
    (PiLp.continuous_apply 2 _ k).comp continuous_snd
  fin_cases i
  · exact ((h₁ 1).mul (h₂ 2)).sub ((h₁ 2).mul (h₂ 1))
  · exact ((h₁ 2).mul (h₂ 0)).sub ((h₁ 0).mul (h₂ 2))
  · exact ((h₁ 0).mul (h₂ 1)).sub ((h₁ 1).mul (h₂ 0))

def biotIntegrand (ω : Space → Space) (x y : Space) : Space :=
  (‖x-y‖ ^ 3)⁻¹ • cartesianCross (ω y) (x-y)

theorem biotIntegrand_norm_le (ω : Space → Space) (x y : Space) :
    ‖biotIntegrand ω x y‖ ≤ (‖x-y‖ ^ 2)⁻¹ * ‖ω y‖ := by
  by_cases h : x = y
  · simp [biotIntegrand, h]
  have hd : 0 < ‖x-y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h)
  rw [biotIntegrand, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc
    _ ≤ (‖x-y‖ ^ 3)⁻¹ * (‖ω y‖ * ‖x-y‖) := by
      exact mul_le_mul_of_nonneg_left (norm_cartesianCross_le _ _) (by positivity)
    _ = _ := by field_simp

theorem biotIntegrand_measurable {ω : Space → Space} (hω : Continuous ω) :
    Measurable (fun p : Space × Space => biotIntegrand ω p.1 p.2) := by
  have hc := continuous_cartesianCross.comp ((hω.comp continuous_snd).prodMk
    (continuous_fst.sub continuous_snd))
  exact (((continuous_fst.sub continuous_snd).norm.pow 3).measurable.inv).smul hc.measurable

private def nearKernel (z : Space) : ℝ := if ‖z‖ ≤ 1 then (‖z‖ ^ 2)⁻¹ else 0

private theorem nearKernel_integrable : Integrable nearKernel :=
  integrable_truncated_inverse_square 1

private theorem biotIntegrand_majorant {ω : Space → Space} {M : ℝ}
    (hM : ∀ y, ‖ω y‖ ≤ M) (x y : Space) :
    ‖biotIntegrand ω x y‖ ≤ M * nearKernel (x-y) + ‖ω y‖ := by
  apply (biotIntegrand_norm_le _ _ _).trans
  by_cases hd : ‖x-y‖ ≤ 1
  · simp only [nearKernel, if_pos hd]
    have h := mul_le_mul_of_nonneg_left (hM y) (by positivity : 0 ≤ (‖x-y‖ ^ 2)⁻¹)
    linarith [norm_nonneg (ω y)]
  · simp only [nearKernel, if_neg hd, mul_zero, zero_add]
    exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀
      (one_le_pow₀ (le_of_not_ge hd)))

private theorem majorant_integrable {ω : Space → Space} (hint : Integrable ω) (M : ℝ) (x : Space) :
    Integrable (fun y : Space => M * nearKernel (x-y) + ‖ω y‖) :=
  (((integrable_comp_sub_left nearKernel x).2 nearKernel_integrable).const_mul M).add hint.norm

theorem biotIntegrand_integrable {ω : Space → Space} (hc : Continuous ω)
    (hs : HasCompactSupport ω) (x : Space) : Integrable (biotIntegrand ω x) := by
  obtain ⟨M, hM⟩ := hs.exists_bound_of_continuous hc
  apply (majorant_integrable (hc.integrable_of_hasCompactSupport hs) M x).mono'
  · exact ((biotIntegrand_measurable hc).comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  · exact Filter.Eventually.of_forall (biotIntegrand_majorant hM x)

theorem initialVelocity_integrand_integrable {α : ℝ} (χ : RingCutoff)
    (hα₀ : 0 < α) (hα : α < 1/3) (x : Space) :
    Integrable (fun y : Space => (‖x-y‖ ^ 3)⁻¹ •
      (WithLp.toLp 2 (crossProduct (WithLp.ofLp (cartesianInitialVorticity α χ y))
        (WithLp.ofLp (x-y))) : Space)) :=
  biotIntegrand_integrable (cartesianInitialVorticity_continuous χ hα₀ hα)
    (cartesianInitialVorticity_hasCompactSupport χ hα₀ hα) x

theorem initialVelocity_measurable {α : ℝ} (χ : RingCutoff) (hα₀ : 0 < α)
    (hα : α < 1/3) : Measurable (initialVelocity α χ) := by
  have h := biotIntegrand_measurable (cartesianInitialVorticity_continuous χ hα₀ hα)
  exact measurable_const.smul h.stronglyMeasurable.integral_prod_right'.measurable

/-- The singular part uses the universal inverse-square mass of the unit ball.
The exterior part is bounded by the integral norm of the source. -/
theorem biotIntegrand_integral_uniform_bound : ∃ N : ℝ, 0 ≤ N ∧
    ∀ {ω : Space → Space} {M : ℝ}, Integrable ω → (∀ y, ‖ω y‖ ≤ M) →
      ∀ x, ‖∫ y, biotIntegrand ω x y‖ ≤ M * N + ∫ z, ‖ω z‖ := by
  refine ⟨∫ z, nearKernel z, integral_nonneg (fun z => by unfold nearKernel; split <;> positivity),
    fun {ω M} hf hM x => ?_⟩
  have hk := (integrable_comp_sub_left nearKernel x).2 nearKernel_integrable
  calc
    _ ≤ ∫ y, M * nearKernel (x-y) + ‖ω y‖ := norm_integral_le_of_norm_le
      (majorant_integrable hf M x) (Filter.Eventually.of_forall (biotIntegrand_majorant hM x))
    _ = _ := by rw [integral_add (hk.const_mul M) hf.norm, integral_const_mul, integral_sub_left_eq_self]

theorem biotIntegrand_integral_bounded {ω : Space → Space} (hc : Continuous ω)
    (hs : HasCompactSupport ω) : ∃ B : ℝ, ∀ x, ‖∫ y, biotIntegrand ω x y‖ ≤ B := by
  obtain ⟨M,hM⟩ := hs.exists_bound_of_continuous hc
  obtain ⟨N, _, hN⟩ := biotIntegrand_integral_uniform_bound
  exact ⟨M * N + ∫ z, ‖ω z‖, hN (hc.integrable_of_hasCompactSupport hs) hM⟩

theorem initialVelocity_bounded {α : ℝ} (χ : RingCutoff) (hα₀ : 0 < α)
    (hα : α < 1/3) : ∃ B : ℝ, ∀ x : Space, ‖initialVelocity α χ x‖ ≤ B := by
  obtain ⟨B,hB⟩ := biotIntegrand_integral_bounded (cartesianInitialVorticity_continuous χ hα₀ hα)
    (cartesianInitialVorticity_hasCompactSupport χ hα₀ hα)
  refine ⟨‖(4 * Real.pi)⁻¹‖ * B, fun x => ?_⟩
  rw [initialVelocity, norm_smul]
  exact mul_le_mul_of_nonneg_left (hB x) (norm_nonneg _)

end

end EulerBlowup
