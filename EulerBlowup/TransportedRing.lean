import EulerBlowup.RingMeasure
import EulerBlowup.Lifetime
import Mathlib.MeasureTheory.Function.Jacobian

/-! Change of variables for the vorticity measure on each transported vortex ring. -/
namespace EulerBlowup
open Set MeasureTheory Filter
noncomputable section
local notation "Plane" => ℝ × ℝ

theorem integral_ringMeasure {α : ℝ} (χ : RingCutoff) (hp : 0 < α) (hα : α < 1/3)
    (n : ℕ) (f : Plane → ℝ) :
    (∫ Y, f Y ∂ringMeasure α χ n) = ∫ Y in upperRing α χ n, (-initialVorticity α χ Y.1 Y.2) * f Y := by
  unfold ringMeasure
  rw [integral_withDensity_eq_integral_toReal_smul (ringSourceDensity_measurable α hp.le χ n).ennreal_ofReal
    (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  apply setIntegral_congr_fun (measurableSet_upperRing ..)
  intro Y hY
  change (ENNReal.ofReal (ringSourceDensity α χ n Y)).toReal * f Y = _
  rw [ENNReal.toReal_ofReal (ringSourceDensity_nonneg hY),ringSourceDensity_eq_neg_initialVorticity hp hα hY]

/-- The meridional Jacobian cancels the radial factor in transport of vorticity.
Both the domain and the measure on the right are the initial ones. -/
theorem integral_transported_ring {α : ℝ} (χ : RingCutoff) (hp : 0 < α) (hα : α < 1/3)
    (n : ℕ) {φ : Plane → Plane} {ω : Plane → ℝ}
    (hd : ∀ Y ∈ upperRing α χ n, DifferentiableAt ℝ φ Y) (hinj : InjOn φ (upperRing α χ n))
    (hr : ∀ Y ∈ upperRing α χ n, 0 < (φ Y).1)
    (hj : ∀ Y ∈ upperRing α χ n, (φ Y).1 * LinearMap.det (fderiv ℝ φ Y).toLinearMap = Y.1)
    (hw : ∀ Y ∈ upperRing α χ n, ω (φ Y) = (φ Y).1 / Y.1 * initialVorticity α χ Y.1 Y.2)
    (g : Plane → ℝ) :
    (∫ x in φ '' upperRing α χ n, (-ω x) * g x) = ∫ Y, g (φ Y) ∂ringMeasure α χ n := by
  letI : (volume : Measure Plane).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  rw [integral_ringMeasure χ hp hα n,integral_image_eq_integral_abs_det_fderiv_smul (volume : Measure Plane)
    (measurableSet_upperRing α χ n) (fun Y hY => (hd Y hY).hasFDerivAt.hasFDerivWithinAt) hinj (fun x => -ω x * g x)]
  apply setIntegral_congr_fun (measurableSet_upperRing ..)
  intro Y hY
  have hR : 0 < Y.1 := hY.1
  have hv := hj Y hY
  have hdet : 0 < LinearMap.det (fderiv ℝ φ Y).toLinearMap :=
    pos_of_mul_pos_right (show 0 < (φ Y).1 * LinearMap.det (fderiv ℝ φ Y).toLinearMap by rw [hv]; exact hR) (hr Y hY).le
  change |LinearMap.det (fderiv ℝ φ Y).toLinearMap| * (-ω (φ Y) * g (φ Y)) = _
  rw [abs_of_pos hdet, hw Y hY]
  field_simp [hR.ne']
  linear_combination - initialVorticity α χ Y.1 Y.2 * g (φ Y) * hv

/-- Substitution at the exact axial kernel used in the partial clocks. -/
theorem labelStrain_eq_current_integral {α : ℝ} (χ : RingCutoff) (hp : 0 < α) (hα : α < 1/3)
    (n : ℕ) (φ : Plane → ℝ → Plane) (s : ℝ) {ω : Plane → ℝ}
    (hd : ∀ Y ∈ upperRing α χ n, DifferentiableAt ℝ (φ · s) Y)
    (hinj : InjOn (φ · s) (upperRing α χ n)) (hr : ∀ Y ∈ upperRing α χ n, 0 < (φ Y s).1)
    (hj : ∀ Y ∈ upperRing α χ n, (φ Y s).1 * LinearMap.det (fderiv ℝ (φ · s) Y).toLinearMap = Y.1)
    (hw : ∀ Y ∈ upperRing α χ n, ω (φ Y s) = (φ Y s).1 / Y.1 * initialVorticity α χ Y.1 Y.2) :
    labelStrain (ringMeasure α χ) φ n s =
      ∫ x in (φ · s) '' upperRing α χ n, axialKernel x.1 x.2 * ω x := by
  rw [labelStrain,← integral_transported_ring χ hp hα n hd hinj hr hj hw (fun x => axialKernel x.1 x.2),
    ← integral_neg]
  apply integral_congr_ae
  exact Eventually.of_forall (fun x => by dsimp; ring)

end
end EulerBlowup
