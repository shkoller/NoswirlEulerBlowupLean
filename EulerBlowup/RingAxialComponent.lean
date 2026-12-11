import EulerBlowup.VerticalPairContinuity
import EulerBlowup.VerticalBiotSavart
import EulerBlowup.VelocitySeries

/-! Axial velocity of a single material vortex ring cut out of the full Euler vorticity. -/
namespace EulerBlowup
open MeasureTheory Set Filter
noncomputable section
local notation "Plane" => ℝ × ℝ

/-- For the full vorticity, integrating only over the two current rings of
index n gives the signed two-label velocity at each observation label. -/
theorem transportedRingVelocity_vertical_eq {α : ℝ} (χ : RingCutoff) (hp : 0 < α) (hα : α < 1/3)
    (n : ℕ) {φ : Plane → Plane} {q : ℝ → ℝ → ℝ} (hc : Continuous (azimuthalVorticity q))
    (hsp : HasCompactSupport (azimuthalVorticity q)) (ho : ∀ r z, q r (-z) = -q r z)
    (hd : ∀ y ∈ upperRing α χ n, DifferentiableAt ℝ φ y) (hi : InjOn φ (upperRing α χ n))
    (hpos : ∀ y ∈ upperRing α χ n, 0 < (φ y).1 ∧ 0 < (φ y).2)
    (hj : ∀ y ∈ upperRing α χ n, (φ y).1 * LinearMap.det (fderiv ℝ φ y).toLinearMap = y.1)
    (ht : ∀ y ∈ upperRing α χ n, q (φ y).1 (φ y).2 = (φ y).1/y.1 * initialVorticity α χ y.1 y.2)
    {y : Plane} (hy : y ∈ upperRing α χ n) :
    transportedRingVelocity α χ φ q n (meridionalEmbedding (φ y)) 2 = verticalPairVelocity (ringMeasure α χ n) φ y := by
  classical
  let B := φ '' upperRing α χ n
  let S := reflectedCylindricalRing B
  let x := meridionalEmbedding (φ y)
  let cut := fun r z : ℝ => if (r,|z|) ∈ B then q r z else 0
  let v := biotIntegrand (azimuthalVorticity q) x
  have hB := (isCompact_upperRing χ n hp hα).image_of_continuousOn (fun y hy => (hd y hy).continuousAt.continuousWithinAt)
  have hS : MeasurableSet S := (isCompact_reflectedCylindricalRing hB).measurableSet
  have hcut : biotIntegrand (azimuthalVorticity cut) x = S.indicator v := by
    funext a
    by_cases h : (cylindricalRadius a,|a 2|) ∈ B
    · rw [indicator_of_mem (show a ∈ S from h)]
      simp [v,biotIntegrand,azimuthalVorticity,cut,h]
    · rw [indicator_of_notMem (show a ∉ S from h)]
      simp [biotIntegrand,azimuthalVorticity,cut,h,cartesianCross]
  have hodd (r z : ℝ) : cut r (-z) = - cut r z := by
    by_cases h : (r,|z|) ∈ B <;> simp [cut,abs_neg,h,ho]
  have hm : Measurable (biotIntegrand (azimuthalVorticity cut) x) := hcut ▸
    (((biotIntegrand_measurable hc).comp (measurable_const.prodMk measurable_id)).indicator hS)
  have hiv : Integrable (biotIntegrand (azimuthalVorticity cut) x) := hcut ▸
    (biotIntegrand_integrable hc hsp x).indicator hS
  have heq := biotSavart_vertical_of_integrable (q := cut) (φ y) (hpos y hy) hm hiv hodd
  rw [show biotIntegrand (azimuthalVorticity cut) (meridionalEmbedding (φ y)) = S.indicator v from hcut,
    integral_indicator hS] at heq
  let K := fun p : Plane => ∫ θ, (verticalPairKernel false (φ y) p θ - verticalPairKernel true (φ y) p θ) ∂verticalPairAngleMeasure
  change ( (4*Real.pi)⁻¹ • ∫ a in S, v a : Space) 2 = _
  rw [heq,verticalPairVelocity]
  apply congrArg ((4*Real.pi)⁻¹ * ·)
  have sub : B ⊆ Ioi (0:ℝ) ×ˢ Ioi (0:ℝ) := by rintro z ⟨w,hw,rfl⟩; exact hpos w hw
  calc
    _ = ∫ w in B, -cut w.1 w.2 * K w := setIntegral_eq_of_subset_of_forall_diff_eq_zero
      (f := fun w => -cut w.1 w.2 * K w) (measurableSet_Ioi.prod measurableSet_Ioi) sub
      (fun w hw => by simp [cut,abs_of_pos (show 0 < w.2 from hw.1.2),hw.2])
    _ = ∫ w in B, -q w.1 w.2 * K w := by
      apply setIntegral_congr_fun hB.measurableSet
      intro w hw; change w ∈ B at hw; simp [cut,abs_of_pos (show 0 < w.2 from (sub hw).2),hw]
    _ = _ := integral_transported_ring χ hp hα n hd hi (fun y hy => (hpos y hy).1) hj ht K

end
end EulerBlowup
