import EulerBlowup.VerticalBiotSavart
import EulerBlowup.QuadrantPreservation

/-! The equatorial plane is invariant for the Biot–Savart velocity of odd azimuthal vorticity. -/
namespace EulerBlowup
open MeasureTheory Set
noncomputable section

theorem biotSavart_equatorial_zero {q : ℝ → ℝ → ℝ}
    (hc : Continuous (azimuthalVorticity q)) (hs : HasCompactSupport (azimuthalVorticity q))
    (ho : ∀ r z, q r (-z) = -q r z) (r : ℝ) :
    ((4*Real.pi)⁻¹ • ∫ y, biotIntegrand (azimuthalVorticity q) (meridionalEmbedding (r,0)) y : Space) 2 = 0 := by
  let x := meridionalEmbedding (r,0)
  let F := biotIntegrand (azimuthalVorticity q) x
  let f := fun y => F y 2
  have hx : reflectAxial x = x := by ext i; fin_cases i <;> simp [x,meridionalEmbedding_coords,reflectAxial]
  have hodd (y : Space) : f (reflectAxial y) = -f y := by
    have hnorm : ‖x-reflectAxial y‖ = ‖x-y‖ := by
      simpa only [hx] using norm_reflectAxial_sub x y
    have hw := azimuthalVorticity_axial_reflection (fun a _ b => ho a b) y
    have hz (a b : Space) : cartesianCross a b 2 = a 0 * b 1 - a 1 * b 0 := rfl
    simp [f,F,biotIntegrand,hnorm,hw,hz,PiLp.smul_apply,PiLp.neg_apply,PiLp.sub_apply]
    ring
  have hr := axialReflectionEquiv.measurePreserving.integral_comp axialReflectionEquiv.toMeasurableEquiv.measurableEmbedding f
  change (∫ y, f (reflectAxial y)) = ∫ y, f y at hr
  simp only [hodd,integral_neg] at hr
  have hproj := (EuclideanSpace.proj (𝕜 := ℝ) (2:Fin 3)).integral_comp_comm (biotIntegrand_integrable hc hs x)
  change (∫ y, f y) = (∫ y, F y) 2 at hproj
  have hz : (∫ y, F y) 2 = 0 := by linarith
  change (4*Real.pi)⁻¹ * (∫ y, F y) 2 = 0
  rw [hz,mul_zero]

end
end EulerBlowup
