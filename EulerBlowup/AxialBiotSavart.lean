import EulerBlowup.AxialBiotSavartCut
import EulerBlowup.SchauderExpansion

/-! The vertical derivative at the origin of the actual Biot–Savart
velocity, expressed as a three-dimensional volume integral. -/

namespace EulerBlowup

open MeasureTheory Set Filter ContinuousLinearMap
open scoped Topology

noncomputable section

private theorem hasDerivAt_axial_projection {u : Space → Space} {D : Space →L[ℝ] Space}
    (hu : HasFDerivAt u D 0) :
    HasDerivAt (fun t : ℝ => u (t • axialUnitVector) 2) (D axialUnitVector 2) 0 := by
  have hline : HasDerivAt (fun t : ℝ => t • axialUnitVector) axialUnitVector 0 := by
    simpa only [one_smul] using (hasDerivAt_id (0 : ℝ)).smul_const axialUnitVector
  have h := hu.comp_hasDerivAt_of_eq 0 hline (zero_smul _ _).symm
  exact (EuclideanSpace.proj 2).hasFDerivAt.comp_hasDerivAt 0 h

private def evalAxialDerivative : (Space →L[ℝ] Space) →L[ℝ] ℝ :=
  (EuclideanSpace.proj 2).comp (ContinuousLinearMap.apply ℝ Space axialUnitVector)

private theorem axialBiotSavart_unnormalized {w : Space → Space} {α H : ℝ}
    (hw : Continuous w) (hs : HasCompactSupport w) (hzero : w 0 = 0) (hα : 0 < α)
    (hH : 0 ≤ H) (hh : ∀ x y, ‖w x - w y‖ ≤ H * ‖x-y‖ ^ α) :
    ∃ D : Space →L[ℝ] Space, HasFDerivAt (fun x => ∫ y, biotIntegrand w x y) D 0 ∧
      D axialUnitVector 2 = 3 * ∫ y, (y 2) * ‖y‖ ^ (-5 : ℝ) * cartesianCross (w y) (-y) 2 := by
  let F := biotKernelConvolution w schauderFarKernel
  let V := fun n => biotKernelConvolution w (schauderDyadicKernel n)
  let D₀ := fderiv ℝ F 0
  let Dₙ := fun n => fderiv ℝ (V n) 0
  let D := D₀ + ∑' n, Dₙ n
  have hi := hw.integrable_of_hasCompactSupport (μ := volume) hs
  have hF : HasFDerivAt F D₀ 0 :=
    (((schauderFarConvolution_estimates hw hi).1).differentiable (by norm_num) 0).hasFDerivAt
  have hV (n : ℕ) (x : Space) : HasFDerivAt (V n) (fderiv ℝ (V n) x) x :=
    ((schauderDyadicConvolution_contDiff_two hw n).differentiable (by norm_num) x).hasFDerivAt
  obtain ⟨A, _, hsize⟩ := schauderDyadicConvolution_estimates hw hα.le hH hh
  have hq₀ : 0 ≤ (2 : ℝ)^(-α) := Real.rpow_nonneg (by norm_num) _
  have hq : (2 : ℝ)^(-α) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr hα)
  have hsum := (summable_geometric_of_lt_one hq₀ hq).mul_left A
  have hDsum : Summable Dₙ := hsum.of_norm_bounded (fun n => (hsize n).1 0)
  have hU : HasFDerivAt (fun x => ∫ y, biotIntegrand w x y) D 0 := by
    rw [funext (biotIntegrand_integral_eq_far_add_tsum hw hs)]
    exact hF.add (hasFDerivAt_tsum hsum hV (fun n => (hsize n).1)
      (schauderDyadicVelocity_summable hw hs 0) 0)
  refine ⟨D, hU, ?_⟩
  have hpoint (x : Space) : ‖w x‖ ≤ H * ‖x‖^α := by
    simpa only [hzero, sub_zero] using hh x 0
  obtain ⟨d, hd, hlim⟩ := axialBiotSavart_partial_derivatives_tendsto hw hi hzero hα hH hpoint
  have hEq (n : ℕ) : d n = evalAxialDerivative (D₀ + ∑ i ∈ Finset.range n, Dₙ i) :=
    (hd n).unique (hasDerivAt_axial_projection (hF.add (HasFDerivAt.fun_sum fun i _ => hV i 0)))
  have hconverges : Tendsto d atTop (𝓝 (evalAxialDerivative D)) :=
    ((evalAxialDerivative.continuous.tendsto D).comp
      ((tendsto_const_nhds (x := D₀)).add hDsum.hasSum.tendsto_sum_nat)).congr fun n => (hEq n).symm
  exact tendsto_nhds_unique hconverges hlim

/-- The axial strain of the normalized Biot–Savart velocity equals the
three-dimensional strain integral. -/
theorem biotSavart_axial_fderiv_zero {w : Space → Space} {α H : ℝ}
    (hw : Continuous w) (hs : HasCompactSupport w) (hzero : w 0 = 0) (hα : 0 < α)
    (hH : 0 ≤ H) (hh : ∀ x y, ‖w x - w y‖ ≤ H * ‖x-y‖ ^ α) :
    fderiv ℝ (fun x : Space => (4 * Real.pi)⁻¹ • ∫ y, biotIntegrand w x y) 0 axialUnitVector 2 =
      (3 / (4 * Real.pi)) * ∫ y, (y 2) * ‖y‖ ^ (-5 : ℝ) * cartesianCross (w y) (-y) 2 := by
  obtain ⟨D, hD, he⟩ := axialBiotSavart_unnormalized hw hs hzero hα hH hh
  have hd : fderiv ℝ (fun x : Space => (4 * Real.pi)⁻¹ • ∫ y, biotIntegrand w x y) 0 =
      (4 * Real.pi)⁻¹ • D := (hD.const_smul ((4 * Real.pi)⁻¹)).fderiv
  rw [hd, smul_apply, PiLp.smul_apply, he, smul_eq_mul]
  ring

/-- The same strain as a derivative along the axial line. -/
theorem biotSavart_axial_hasDerivAt_zero {w : Space → Space} {α H : ℝ}
    (hw : Continuous w) (hs : HasCompactSupport w) (hzero : w 0 = 0) (hα : 0 < α)
    (hH : 0 ≤ H) (hh : ∀ x y, ‖w x - w y‖ ≤ H * ‖x-y‖ ^ α) :
    HasDerivAt (fun t : ℝ => ((4 * Real.pi)⁻¹ • ∫ y, biotIntegrand w (t • axialUnitVector) y : Space) 2)
      ((3 / (4 * Real.pi)) * ∫ y, (y 2) * ‖y‖ ^ (-5 : ℝ) * cartesianCross (w y) (-y) 2) 0 := by
  obtain ⟨D, hD, he⟩ := axialBiotSavart_unnormalized hw hs hzero hα hH hh
  have h := hasDerivAt_axial_projection (hD.const_smul ((4 * Real.pi)⁻¹))
  rw [smul_apply, PiLp.smul_apply, he, smul_eq_mul] at h
  convert h using 1
  ring

/-- For azimuthal vorticity the three-dimensional strain kernel contains
one power of the cylindrical radius. -/
theorem azimuthalBiotSavart_axial_fderiv_zero {q : ℝ → ℝ → ℝ} {α H : ℝ}
    (hw : Continuous (azimuthalVorticity q)) (hs : HasCompactSupport (azimuthalVorticity q))
    (hα : 0 < α) (hH : 0 ≤ H)
    (hh : ∀ x y, ‖azimuthalVorticity q x - azimuthalVorticity q y‖ ≤ H * ‖x-y‖ ^ α) :
    fderiv ℝ (fun x : Space => (4 * Real.pi)⁻¹ • ∫ y, biotIntegrand (azimuthalVorticity q) x y)
      0 axialUnitVector 2 = (3 / (4 * Real.pi)) * ∫ y, (y 2) * ‖y‖ ^ (-5 : ℝ) *
        (cylindricalRadius y * q (cylindricalRadius y) (y 2)) := by
  have hz : azimuthalVorticity q 0 = 0 := by simp [azimuthalVorticity, cylindricalRadius]
  simpa only [cartesianCross_azimuthalVorticity_neg_apply_two] using
    biotSavart_axial_fderiv_zero hw hs hz hα hH hh

/-- The strain density for azimuthal vorticity in Cartesian volume coordinates. -/
theorem integrable_azimuthalBiotSavart_density {q : ℝ → ℝ → ℝ} {α H : ℝ}
    (hw : Continuous (azimuthalVorticity q)) (hs : HasCompactSupport (azimuthalVorticity q))
    (hα : 0 < α) (hH : 0 ≤ H)
    (hh : ∀ x y, ‖azimuthalVorticity q x - azimuthalVorticity q y‖ ≤ H * ‖x-y‖ ^ α) :
    Integrable (fun y => (y 2) * ‖y‖ ^ (-5 : ℝ) *
      (cylindricalRadius y * q (cylindricalRadius y) (y 2))) := by
  have hz : azimuthalVorticity q 0 = 0 := by simp [azimuthalVorticity, cylindricalRadius]
  have hp (x : Space) : ‖azimuthalVorticity q x‖ ≤ H * ‖x‖^α := by
    simpa only [hz, sub_zero] using hh x 0
  simpa only [cartesianCross_azimuthalVorticity_neg_apply_two] using
    integrable_axialBiotSavart_density hw (hw.integrable_of_hasCompactSupport hs) hz hα hH hp

/-- The Cartesian axial strain of the prescribed initial velocity. -/
theorem initialVelocity_axial_fderiv_zero {α : ℝ} (χ : RingCutoff) (hα₀ : 0 < α) (hα : α < 1/3) :
    fderiv ℝ (initialVelocity α χ) 0 axialUnitVector 2 =
      (3 / (4 * Real.pi)) * ∫ y, (y 2) * ‖y‖ ^ (-5 : ℝ) *
        (cylindricalRadius y * initialVorticity α χ (cylindricalRadius y) (y 2)) := by
  obtain ⟨H, hH, hh⟩ := cartesianInitialVorticity_holder χ hα₀ hα
  exact azimuthalBiotSavart_axial_fderiv_zero (q := initialVorticity α χ)
    (cartesianInitialVorticity_continuous χ hα₀ hα)
    (cartesianInitialVorticity_hasCompactSupport χ hα₀ hα) hα₀ hH hh

end

end EulerBlowup
