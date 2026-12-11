import EulerBlowup.AxialBiotSavartKernel
import EulerBlowup.SchauderAnnulusEstimates
import EulerBlowup.SchauderAnnulusExterior

/-! Differentiation of the smooth truncations and convergence of their
axial derivatives to the singular strain integral. -/

namespace EulerBlowup

open MeasureTheory Set Filter ContinuousLinearMap
open scoped Topology

noncomputable section

private def partialAxialKernel (n : ℕ) (z : Space) : Space :=
  ((2 : ℝ)^n)^2 • schauderFarKernel (((2 : ℝ)^n) • z)

private theorem partialAxialKernel_eq (n : ℕ) (z : Space) : partialAxialKernel n z =
    schauderFarKernel z + ∑ i ∈ Finset.range n, schauderDyadicKernel i z := by
  rw [schauderFar_add_dyadicPartial]
  have hp : 0 < (2 : ℝ)^n := by positivity
  simp only [partialAxialKernel, schauderFarKernel, newtonGradientKernel_homogeneous hp, smul_smul]
  congr 1
  field_simp

private theorem partialAxialKernel_contDiff (n : ℕ) : ContDiff ℝ 1 (partialAxialKernel n) :=
  (((schauderFarKernel_contDiff.of_le (WithTop.coe_le_coe.mpr le_top)).comp
    (contDiff_id.const_smul _)).const_smul _)

private theorem partialAxialKernel_bound {B : ℝ} (hB : ∀ z, ‖schauderFarKernel z‖ ≤ B)
    (n : ℕ) (z : Space) : ‖partialAxialKernel n z‖ ≤ ((2 : ℝ)^n)^2 * B := by
  rw [partialAxialKernel, norm_smul, Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (hB _) (by positivity)

private theorem partialAxialKernel_fderiv_bound {B : ℝ}
    (hB : ∀ z, ‖fderiv ℝ schauderFarKernel z‖ ≤ B) (n : ℕ) (z : Space) :
    ‖fderiv ℝ (partialAxialKernel n) z‖ ≤ ((2 : ℝ)^n)^3 * B := by
  change ‖fderiv ℝ (fun y : Space => ((2 : ℝ)^n)^2 •
    schauderFarKernel (((2 : ℝ)^n) • y)) z‖ ≤ _
  rw [fderiv_dilatedKernel schauderFarKernel, ← pow_succ, norm_smul,
    Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (hB _) (by positivity)

private def partialAxialIntegrand (w : Space → Space) (n : ℕ) (t : ℝ) (y : Space) : ℝ :=
  cartesianCross (w y) (partialAxialKernel n (t • axialUnitVector - y)) 2

private def partialAxialDerivative (w : Space → Space) (n : ℕ) (t : ℝ) (y : Space) : ℝ :=
  cartesianCross (w y) (fderiv ℝ (partialAxialKernel n) (t • axialUnitVector - y) axialUnitVector) 2

private theorem partialAxialIntegrand_hasDerivAt (w : Space → Space) (n : ℕ) (t : ℝ) (y : Space) :
    HasDerivAt (fun s => partialAxialIntegrand w n s y) (partialAxialDerivative w n t y) t := by
  have hline : HasDerivAt (fun s : ℝ => s • axialUnitVector - y) axialUnitVector t := by
    simpa only [one_smul] using ((hasDerivAt_id t).smul_const axialUnitVector).sub_const y
  have hk := ((partialAxialKernel_contDiff n).differentiable one_ne_zero _).hasFDerivAt
    |>.comp_hasDerivAt t hline
  exact ((EuclideanSpace.proj 2).comp (cartesianCrossCLM (w y))).hasFDerivAt.comp_hasDerivAt t hk

private theorem continuous_partialAxialDerivative {w : Space → Space} (hw : Continuous w)
    (n : ℕ) (t : ℝ) : Continuous (partialAxialDerivative w n t) := by
  have hc : Continuous (fun y : Space =>
      fderiv ℝ (partialAxialKernel n) (t • axialUnitVector - y) axialUnitVector) :=
    (((partialAxialKernel_contDiff n).continuous_fderiv one_ne_zero).comp
      (continuous_const.sub continuous_id)).clm_apply continuous_const
  exact (PiLp.continuous_apply 2 _ 2).comp (continuous_cartesianCross.comp (hw.prodMk hc))

private theorem norm_partialAxialDerivative_le {B : ℝ}
    (hB : ∀ z, ‖fderiv ℝ schauderFarKernel z‖ ≤ B) (w : Space → Space) (n : ℕ) (t : ℝ) (y : Space) :
    ‖partialAxialDerivative w n t y‖ ≤ ‖w y‖ * (((2 : ℝ)^n)^3 * B) := by
  let D := fderiv ℝ (partialAxialKernel n) (t • axialUnitVector - y)
  have hd : ‖D axialUnitVector‖ ≤ ‖D‖ := by
    simpa only [norm_axialUnitVector, mul_one] using (D.le_opNorm axialUnitVector)
  exact ((PiLp.norm_apply_le _ _).trans (norm_cartesianCross_le _ _)).trans
    (mul_le_mul_of_nonneg_left (hd.trans (partialAxialKernel_fderiv_bound hB n _)) (norm_nonneg _))

private theorem partialAxialDerivative_eq_of_lt {w : Space → Space} {n : ℕ} {y : Space} (hy : y ≠ 0)
    (hn : 2 < ‖(((2 : ℝ)^n) • (-y))‖) :
    partialAxialDerivative w n 0 y = 3 * ((y 2) * ‖y‖ ^ (-5 : ℝ) * cartesianCross (w y) (-y) 2) := by
  have hp : 0 < (2 : ℝ)^n := by positivity
  have hc : Continuous (fun t : ℝ => ‖((2 : ℝ)^n) • (t • axialUnitVector - y)‖) :=
    ((continuous_id.smul continuous_const).sub continuous_const |>.const_smul _).norm
  have hev : (fun t => partialAxialIntegrand w n t y) =ᶠ[𝓝 0]
      (fun t : ℝ => biotIntegrand w (t • axialUnitVector) y 2) := by
    have h₀ : 2 < ‖((2 : ℝ)^n) • ((0 : ℝ) • axialUnitVector - y)‖ := by simpa only [zero_smul, zero_sub]
    filter_upwards [hc.continuousAt.eventually_const_lt h₀] with t ht
    have hcut := schauderCutoff_eq_zero ht.le
    have hk : partialAxialKernel n (t • axialUnitVector - y) =
        newtonGradientKernel (t • axialUnitVector - y) := by
      simp only [partialAxialKernel, schauderFarKernel, hcut, sub_zero, one_smul,
        newtonGradientKernel_homogeneous hp, smul_smul, one_mul, mul_inv_cancel₀ (pow_ne_zero 2 hp.ne')]
    change cartesianCross (w y) (partialAxialKernel n (t • axialUnitVector - y)) 2 = _
    rw [hk, newtonGradientKernel, biotIntegrand]
    exact congrArg (fun v : Space => v 2) ((cartesianCrossCLM (w y)).map_smul _ _)
  have h := (biotIntegrand_axial_hasDerivAt w hy).congr_of_eventuallyEq hev
  simpa only [mul_assoc] using (partialAxialIntegrand_hasDerivAt w n 0 y).unique h

private theorem norm_partialAxialDerivative_le_inverse_cube {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ z, ‖fderiv ℝ schauderFarKernel z‖ ≤ B) {w : Space → Space} (hzero : w 0 = 0)
    (n : ℕ) (y : Space) :
    ‖partialAxialDerivative w n 0 y‖ ≤ max 3 (8*B) * (‖w y‖ * (‖y‖ ^ 3)⁻¹) := by
  by_cases hy : y = 0
  · subst y
    have hb' := norm_partialAxialDerivative_le hb w n 0 0
    simpa only [hzero, norm_zero, zero_mul, mul_zero] using hb'
  have hpos : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have htn : 0 < (2 : ℝ)^n := by positivity
  by_cases ht : 2 < ‖((2 : ℝ)^n) • (-y)‖
  · rw [partialAxialDerivative_eq_of_lt hy ht, norm_mul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]
    exact mul_le_mul (le_max_left _ _) (norm_axialBiotSavart_density_le w y) (norm_nonneg _)
      ((by norm_num : (0 : ℝ) ≤ 3).trans (le_max_left _ _))
  · have ht' : (2 : ℝ)^n * ‖y‖ ≤ 2 := by
      simpa only [norm_smul, norm_neg, Real.norm_of_nonneg htn.le] using le_of_not_gt ht
    have hscale : ((2 : ℝ)^n)^3 ≤ 8 * (‖y‖ ^ 3)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos hpos 3)]
      simpa only [mul_pow, show (2 : ℝ)^3 = 8 by norm_num] using
        pow_le_pow_left₀ (by positivity : 0 ≤ (2 : ℝ)^n * ‖y‖) ht' 3
    calc
      _ ≤ ‖w y‖ * (((2 : ℝ)^n)^3 * B) := norm_partialAxialDerivative_le hb w n 0 y
      _ ≤ ‖w y‖ * ((8 * (‖y‖ ^ 3)⁻¹) * B) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hscale hB) (norm_nonneg _)
      _ = (8*B) * (‖w y‖ * (‖y‖ ^ 3)⁻¹) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

private theorem integrable_cross_of_uniform_bound {w K : Space → Space} {B : ℝ}
    (hw : Continuous w) (hi : Integrable w) (hK : Continuous K) (hB : ∀ z, ‖K z‖ ≤ B)
    (x : Space) : Integrable (fun y => cartesianCross (w y) (K (x-y))) :=
  (hi.norm.mul_const B).mono'
    (continuous_cartesianCross.comp (hw.prodMk (hK.comp (continuous_const.sub continuous_id)))).aestronglyMeasurable
    (.of_forall fun y => (norm_cartesianCross_le (w y) (K (x-y))).trans
      (mul_le_mul_of_nonneg_left (hB _) (norm_nonneg _)))

private theorem hasDerivAt_integral_partialAxialIntegrand {w : Space → Space} {B : ℝ}
    (hw : Continuous w) (hi : Integrable w) (hb₀ : ∀ z, ‖schauderFarKernel z‖ ≤ B)
    (hb₁ : ∀ z, ‖fderiv ℝ schauderFarKernel z‖ ≤ B) (n : ℕ) :
    HasDerivAt (fun t => ∫ y, partialAxialIntegrand w n t y)
      (∫ y, partialAxialDerivative w n 0 y) 0 := by
  have hint (t : ℝ) : Integrable (partialAxialIntegrand w n t) := by
    change Integrable (fun y => (EuclideanSpace.proj 2)
      (cartesianCross (w y) (partialAxialKernel n (t • axialUnitVector - y))))
    exact (EuclideanSpace.proj (2 : Fin 3) : Space →L[ℝ] ℝ).integrable_comp
      (integrable_cross_of_uniform_bound hw hi
      (partialAxialKernel_contDiff n).continuous (partialAxialKernel_bound hb₀ n) (t • axialUnitVector))
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := univ) (x₀ := (0 : ℝ))
    (F := partialAxialIntegrand w n) (F' := partialAxialDerivative w n)
    (by simp) (.of_forall fun t => (hint t).aestronglyMeasurable) (hint 0)
    (continuous_partialAxialDerivative hw n 0).aestronglyMeasurable
    (.of_forall fun y t _ => norm_partialAxialDerivative_le hb₁ w n t y)
    (hi.norm.mul_const _) (.of_forall fun y t _ => partialAxialIntegrand_hasDerivAt w n t y)).2

private theorem partialAxialIntegrand_integral_eq {w : Space → Space} {B : ℝ}
    (hw : Continuous w) (hi : Integrable w) (hb : ∀ z, ‖schauderFarKernel z‖ ≤ B) (n : ℕ) (t : ℝ) :
    (∫ y, partialAxialIntegrand w n t y) = (biotKernelConvolution w schauderFarKernel (t • axialUnitVector) +
      ∑ i ∈ Finset.range n, biotKernelConvolution w (schauderDyadicKernel i) (t • axialUnitVector)) 2 := by
  let x := t • axialUnitVector
  have hi₀ : Integrable (fun y => cartesianCrossCLM (w y) (schauderFarKernel (x-y))) :=
    integrable_cross_of_uniform_bound hw hi schauderFarKernel_contDiff.continuous hb x
  have hii (i : ℕ) := (schauderDyadicKernel_hasCompactSupport i).convolutionExists_right
    cartesianCrossCLM hi.locallyIntegrable (schauderDyadicKernel_contDiff i).continuous x
  change (∫ y, (EuclideanSpace.proj 2) (cartesianCross (w y) (partialAxialKernel n (x-y)))) = _
  rw [(EuclideanSpace.proj 2).integral_comp_comm (integrable_cross_of_uniform_bound hw hi
    (partialAxialKernel_contDiff n).continuous (partialAxialKernel_bound hb n) x)]
  suffices h : (∫ y, cartesianCross (w y) (partialAxialKernel n (x-y))) =
      biotKernelConvolution w schauderFarKernel x +
        ∑ i ∈ Finset.range n, biotKernelConvolution w (schauderDyadicKernel i) x by
    exact congrArg (fun z : Space => z 2) h
  simp_rw [partialAxialKernel_eq, ← cartesianCrossCLM_apply, map_add, map_sum]
  rw [integral_add hi₀ (integrable_finset_sum _ fun i _ => hii i), integral_finset_sum _ fun i _ => hii i]
  rfl

/-- The vertical derivatives of the smooth finite Biot–Savart sums tend to
the integral of the singular axial strain density. -/
theorem axialBiotSavart_partial_derivatives_tendsto {w : Space → Space} {α H : ℝ}
    (hw : Continuous w) (hi : Integrable w) (hzero : w 0 = 0) (hα : 0 < α) (hH : 0 ≤ H)
    (hh : ∀ x, ‖w x‖ ≤ H * ‖x‖ ^ α) :
    ∃ d : ℕ → ℝ, (∀ n, HasDerivAt (fun t : ℝ =>
      (biotKernelConvolution w schauderFarKernel (t • axialUnitVector) +
        ∑ i ∈ Finset.range n, biotKernelConvolution w (schauderDyadicKernel i) (t • axialUnitVector)) 2)
      (d n) 0) ∧ Tendsto d atTop (𝓝 (3 * ∫ y,
        (y 2) * ‖y‖ ^ (-5 : ℝ) * cartesianCross (w y) (-y) 2)) := by
  obtain ⟨B, hB, hb⟩ := schauderFarKernel_uniform_bounds
  refine ⟨fun n => ∫ y, partialAxialDerivative w n 0 y, fun n => ?_, ?_⟩
  · simpa only [partialAxialIntegrand_integral_eq hw hi (fun z => (hb z).1)] using
      hasDerivAt_integral_partialAxialIntegrand hw hi (fun z => (hb z).1) (fun z => (hb z).2.1) n
  rw [← integral_const_mul]
  have hmajor := (integrable_axialBiotSavart_majorant hw hi hzero hα hH hh).const_mul (max 3 (8*B))
  refine tendsto_integral_of_dominated_convergence _
    (fun n => (continuous_partialAxialDerivative hw n 0).aestronglyMeasurable) hmajor
    (fun n => .of_forall (norm_partialAxialDerivative_le_inverse_cube hB (fun z => (hb z).2.1) hzero n)) ?_
  filter_upwards [volume.ae_ne (0 : Space)] with y hy
  have hpos : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have ht := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).atTop_mul_const hpos
  apply tendsto_const_nhds.congr'
  filter_upwards [ht.eventually_gt_atTop 2] with n hn
  have hs : 2 < ‖((2 : ℝ)^n) • (-y)‖ := by
    simpa only [norm_smul, norm_neg, Real.norm_of_nonneg (by positivity : 0 ≤ (2 : ℝ)^n)] using hn
  exact (partialAxialDerivative_eq_of_lt hy hs).symm

end

end EulerBlowup
