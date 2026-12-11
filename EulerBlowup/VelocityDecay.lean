import EulerBlowup.NewtonKernelTaylor
import EulerBlowup.InitialMoments
import EulerBlowup.BiotSavartVelocity

/-! Cancellation of the constant and linear Taylor terms in the far-field
Biot–Savart integral. -/

namespace EulerBlowup
open MeasureTheory Set

private theorem cross_integrable {ω b : Space → Space} (hω : Continuous ω)
    (hs : HasCompactSupport ω) (hb : Continuous b) :
    Integrable (fun y => cartesianCross (ω y) (b y)) := by
  apply (continuous_cartesianCross.comp (hω.prodMk hb)).integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact hs
  intro y hy
  apply subset_tsupport
  intro hz
  apply hy
  change cartesianCross (ω y) (b y) = 0
  simp [cartesianCross, hz]

/-- For a compact source with the two reflection symmetries of an odd
azimuthal field, the Biot–Savart velocity decays as the inverse fourth
power outside twice the radius of the support. -/
theorem biotSavart_fourth_power_decay :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ω : Space → Space), Continuous ω → HasCompactSupport ω →
      (∀ y, ω (reflectAxial y) = -ω y) → (∀ y, ω (-y) = ω y) →
      ∀ x : Space, (∀ y, ω y ≠ 0 → 2 * ‖y‖ ≤ ‖x‖) →
      ‖(4 * Real.pi)⁻¹ • ∫ y, biotIntegrand ω x y‖ ≤
        C * (‖x‖^4)⁻¹ * ∫ y, ‖y‖^2 * ‖ω y‖ := by
  obtain ⟨K, hK, hTaylor⟩ := newtonGradientKernel_taylor_bound
  refine ⟨‖(4 * Real.pi)⁻¹‖ * K, by positivity, ?_⟩
  intro ω hc hs hax hcentral x hrad
  by_cases hx : 0 < ‖x‖
  swap
  · have hx0 : x = 0 := norm_eq_zero.mp (le_antisymm (le_of_not_gt hx) (norm_nonneg _))
    subst x
    have hzero (y : Space) : biotIntegrand ω 0 y = 0 := by
      by_cases hy : y = 0
      · simp [biotIntegrand, hy]
      · have hy' := norm_pos_iff.mpr hy
        have hz : ω y = 0 := by
          by_contra hn
          have h := hrad y hn
          simp only [norm_zero] at h
          linarith
        simp [biotIntegrand, cartesianCross, hz]
    simp [hzero]
  let v := newtonGradientKernel x
  let L := fderiv ℝ newtonGradientKernel x
  let c := fun y => cartesianCross (ω y) v
  let l := fun y => cartesianCross (ω y) (L y)
  have hic : Integrable c := cross_integrable hc hs continuous_const
  have hil : Integrable l := cross_integrable hc hs L.continuous
  have hi := biotIntegrand_integrable hc hs x
  have hc0 : (∫ y, c y) = 0 := by
    apply integral_zero_of_axial_reflection
    intro y
    simp only [c, hax, cartesianCross, WithLp.ofLp_neg, map_neg, LinearMap.neg_apply, WithLp.toLp_neg]
  have hl0 : (∫ y, l y) = 0 := by
    apply integral_zero_of_central_reflection
    intro y
    simp only [l, hcentral, cartesianCross, WithLp.ofLp_neg, map_neg, WithLp.toLp_neg]
  have hi₂ : Integrable (fun y : Space => ‖y‖^2 * ‖ω y‖) := by
    apply ((continuous_norm.pow 2).mul hc.norm).integrable_of_hasCompactSupport
    exact hs.norm.mul_left (f := fun y : Space => ‖y‖^2)
  have hcancel : (∫ y, biotIntegrand ω x y) =
      ∫ y, biotIntegrand ω x y - c y + l y := by
    have hi' : Integrable (fun y => biotIntegrand ω x y - c y) := hi.sub hic
    rw [integral_add hi' hil, integral_sub hi hic, hc0, hl0, sub_zero, add_zero]
  have hp (y : Space) : ‖biotIntegrand ω x y - c y + l y‖ ≤
      (K * (‖x‖^4)⁻¹) * (‖y‖^2 * ‖ω y‖) := by
    by_cases hz : ω y = 0
    · simp [biotIntegrand, cartesianCross, c, l, hz]
    have heq : biotIntegrand ω x y - c y + l y =
        cartesianCross (ω y) (newtonGradientKernel (x-y) - v + L y) := by
      simp [biotIntegrand, c, l, cartesianCross, newtonGradientKernel, map_add, map_sub]
    rw [heq]
    exact (norm_cartesianCross_le _ _).trans
      ((mul_le_mul_of_nonneg_left (hTaylor x y hx (hrad y hz)) (norm_nonneg _)).trans_eq (by ring))
  rw [norm_smul, hcancel]
  calc
    _ ≤ ‖(4 * Real.pi)⁻¹‖ * (∫ y, (K * (‖x‖^4)⁻¹) * (‖y‖^2 * ‖ω y‖)) :=
      mul_le_mul_of_nonneg_left (norm_integral_le_of_norm_le (hi₂.const_mul _)
        (Filter.Eventually.of_forall hp)) (norm_nonneg _)
    _ = _ := by rw [integral_const_mul]; ring

theorem azimuthalVorticity_fourth_power_decay :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : ℝ → ℝ → ℝ), (∀ r, 0 ≤ r → ∀ z, q r (-z) = -q r z) →
      Continuous (azimuthalVorticity q) → HasCompactSupport (azimuthalVorticity q) →
      ∀ x : Space, (∀ y, azimuthalVorticity q y ≠ 0 → 2 * ‖y‖ ≤ ‖x‖) →
      ‖(4 * Real.pi)⁻¹ • ∫ y, biotIntegrand (azimuthalVorticity q) x y‖ ≤
        C * (‖x‖^4)⁻¹ * ∫ y, ‖y‖^2 * ‖azimuthalVorticity q y‖ := by
  obtain ⟨C, hC, h⟩ := biotSavart_fourth_power_decay
  exact ⟨C, hC, fun q hodd hc hs => h (azimuthalVorticity q) hc hs
    (azimuthalVorticity_axial_reflection hodd) (azimuthalVorticity_central_reflection hodd)⟩

theorem initialVelocity_fourth_power_decay {α : ℝ} (χ : RingCutoff)
    (hα₀ : 0 < α) (hα : α < 1/3) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Space, 6 ≤ ‖x‖ →
    ‖initialVelocity α χ x‖ ≤ C * (‖x‖^4)⁻¹ *
      ∫ y, ‖y‖^2 * ‖cartesianInitialVorticity α χ y‖ := by
  obtain ⟨C, hC, h⟩ := biotSavart_fourth_power_decay
  refine ⟨C, hC, fun x hx => h _ (cartesianInitialVorticity_continuous χ hα₀ hα)
    (cartesianInitialVorticity_hasCompactSupport χ hα₀ hα) (vorticity_axial_reflection α χ)
    (vorticity_central_reflection α χ) x ?_⟩
  intro y hy
  have hb := cartesianInitialVorticity_support_subset_closedBall χ hα₀ hα hy
  rw [Metric.mem_closedBall, dist_zero_right] at hb
  linarith

end EulerBlowup
