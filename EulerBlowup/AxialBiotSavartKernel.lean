import EulerBlowup.SchauderAnnulusCalculus
import EulerBlowup.InitialMoments

/-! The axial derivative of the three-dimensional Biot–Savart kernel
and its integrability against vorticity vanishing at the origin. -/

namespace EulerBlowup

open MeasureTheory Set ContinuousLinearMap
open scoped RealInnerProductSpace

noncomputable section

/-- The positive vertical unit vector in Cartesian coordinates. -/
abbrev axialUnitVector : Space := EuclideanSpace.single 2 1

theorem norm_axialUnitVector : ‖axialUnitVector‖ = 1 := by simp [axialUnitVector]

private theorem cartesianCross_apply_two (a b : Space) :
    cartesianCross a b 2 = a 0 * b 1 - a 1 * b 0 := rfl

private theorem cartesianCross_axial_sub_apply_two (a y : Space) (t : ℝ) :
    cartesianCross a (t • axialUnitVector - y) 2 = cartesianCross a (-y) 2 := by
  simp only [cartesianCross_apply_two, PiLp.sub_apply, PiLp.smul_apply, PiLp.neg_apply,
    axialUnitVector, PiLp.single_apply, smul_eq_mul, show (1 : Fin 3) ≠ 2 by decide,
    show (0 : Fin 3) ≠ 2 by decide, if_false, mul_zero, zero_sub]

/-- The vertical derivative of the vertical component of the integrand,
at an observation point of zero, for a source point distinct from zero. -/
theorem biotIntegrand_axial_hasDerivAt (w : Space → Space) {y : Space} (hy : y ≠ 0) :
    HasDerivAt (fun t : ℝ => biotIntegrand w (t • axialUnitVector) y 2)
      (3 * (y 2) * ‖y‖ ^ (-5 : ℝ) * cartesianCross (w y) (-y) 2) 0 := by
  let f := fun t : ℝ => t • axialUnitVector - y
  have hline : HasDerivAt f axialUnitVector 0 := by
    simpa only [f, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const axialUnitVector).sub_const y
  have hy' : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
  have hinner : ⟪-y, axialUnitVector⟫ = -(y 2) := by
    simpa only [RCLike.conj_to_real, PiLp.neg_apply, one_mul] using
      (EuclideanSpace.inner_single_right (2 : Fin 3) (1 : ℝ) (-y))
  have hsq : HasDerivAt (fun t => ‖f t‖ ^ 2) (2 * (-(y 2))) 0 := by
    simpa only [f, zero_smul, zero_sub, hinner] using hline.norm_sq
  have hnorm : HasDerivAt (fun t => ‖f t‖) (-(y 2) / ‖y‖) 0 := by
    have hn := hsq.sqrt (by simpa only [f, zero_smul, zero_sub, norm_neg] using pow_ne_zero 2 hy')
    simp only [Real.sqrt_sq (norm_nonneg (f _))] at hn
    simpa only [f, zero_smul, zero_sub, norm_neg, mul_div_mul_left _ _ (two_ne_zero' ℝ)] using hn
  have hk : HasDerivAt (fun t => (‖f t‖ ^ 3)⁻¹) (3 * (y 2) * ‖y‖ ^ (-5 : ℝ)) 0 := by
    have hne : ((fun t : ℝ => ‖f t‖) ^ 3) 0 ≠ 0 := by
      change ‖f 0‖ ^ 3 ≠ 0
      simpa only [f, zero_smul, zero_sub, norm_neg] using pow_ne_zero 3 hy'
    have h := (hnorm.pow 3).inv hne
    convert h using 1
    simp only [Pi.pow_apply, f, zero_smul, zero_sub, norm_neg, Nat.reduceSub, Nat.cast_ofNat]
    rw [Real.rpow_neg (norm_nonneg _), Real.rpow_ofNat]
    field_simp
  convert hk.mul_const (cartesianCross (w y) (-y) 2) using 1
  funext t
  simp only [biotIntegrand, PiLp.smul_apply, smul_eq_mul, f, cartesianCross_axial_sub_apply_two]

/-- The vertical cross product with the source displacement is the radius
times the azimuthal vorticity amplitude. -/
theorem cartesianCross_azimuthalVorticity_neg_apply_two (q : ℝ → ℝ → ℝ) (y : Space) :
    cartesianCross (azimuthalVorticity q y) (-y) 2 =
      cylindricalRadius y * q (cylindricalRadius y) (y 2) := by
  have hsq : cylindricalRadius y ^ 2 = y 0 ^ 2 + y 1 ^ 2 := Real.sq_sqrt (by positivity)
  simp only [cartesianCross_apply_two, azimuthalVorticity, PiLp.smul_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.neg_apply, smul_eq_mul]
  calc
    _ = q (cylindricalRadius y) (y 2) / cylindricalRadius y * (y 0 ^ 2 + y 1 ^ 2) := by ring
    _ = _ := by
      rw [← hsq]
      by_cases h : cylindricalRadius y = 0
      · simp [h]
      · field_simp

theorem norm_axialBiotSavart_density_le (w : Space → Space) (y : Space) :
    ‖(y 2) * ‖y‖ ^ (-5 : ℝ) * cartesianCross (w y) (-y) 2‖ ≤ ‖w y‖ * (‖y‖ ^ 3)⁻¹ := by
  by_cases hy : y = 0
  · subst y
    simp
  have hpos : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hcross : ‖cartesianCross (w y) (-y) 2‖ ≤ ‖w y‖ * ‖y‖ :=
    (PiLp.norm_apply_le _ _).trans (by simpa only [norm_neg] using norm_cartesianCross_le (w y) (-y))
  rw [norm_mul, norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  calc
    _ ≤ (‖y‖ * ‖y‖ ^ (-5 : ℝ)) * (‖w y‖ * ‖y‖) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_right (PiLp.norm_apply_le y 2) (by positivity))
        hcross (norm_nonneg _) (by positivity)
    _ = _ := by
      rw [Real.rpow_neg hpos.le, Real.rpow_ofNat]
      field_simp

private theorem integrable_truncated_axial_power {α : ℝ} (hα : 0 < α) :
    Integrable (fun y : Space => if ‖y‖ ≤ 1 then ‖y‖ ^ (α-3) else 0) := by
  apply (integrable_fun_norm_addHaar (volume : Measure Space)
    (f := fun r : ℝ => if r ≤ 1 then r^(α-3) else 0)).2
  have hi : IntervalIntegrable (fun r : ℝ => r^(α-1)) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hi' := ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hi).integrable_indicator
    measurableSet_Ioc
  apply hi'.integrableOn.congr_fun _ measurableSet_Ioi
  intro r hr
  have hr' : 0 < r := hr
  by_cases ha : r ≤ 1
  · simp only [indicator_of_mem (show r ∈ Ioc 0 1 from ⟨hr', ha⟩), if_pos ha,
      finrank_euclideanSpace_fin, Nat.reduceSub, smul_eq_mul]
    rw [← Real.rpow_natCast, ← Real.rpow_add hr']
    congr 1
    ring
  · simp [ha]

/-- Hölder continuity and zero vorticity at the origin make the inverse cube
integrable against the norm of the vorticity. It need only be integrable in
the far region. -/
theorem integrable_axialBiotSavart_majorant {w : Space → Space} {α H : ℝ}
    (hw : Continuous w) (hi : Integrable w) (hzero : w 0 = 0) (hα : 0 < α) (hH : 0 ≤ H)
    (hh : ∀ x, ‖w x‖ ≤ H * ‖x‖ ^ α) : Integrable (fun y => ‖w y‖ * (‖y‖ ^ 3)⁻¹) := by
  let g := fun y : Space => if ‖y‖ ≤ 1 then ‖y‖ ^ (α-3) else 0
  have hG : Integrable (fun y => H * g y + ‖w y‖) :=
    ((integrable_truncated_axial_power hα).const_mul H).add hi.norm
  apply hG.mono' (hw.norm.measurable.mul (continuous_norm.pow 3).measurable.inv).aestronglyMeasurable
  filter_upwards with y
  rw [Real.norm_of_nonneg (by positivity)]
  by_cases hy : y = 0
  · subst y
    simpa only [hzero, norm_zero, zero_mul, add_zero] using
      (mul_nonneg hH (show 0 ≤ g 0 from by simp only [g, norm_zero, if_pos zero_le_one]; positivity))
  have hr : 0 < ‖y‖ := norm_pos_iff.mpr hy
  by_cases hy' : ‖y‖ ≤ 1
  · simp only [g, if_pos hy']
    calc
      _ ≤ (H * ‖y‖ ^ α) * (‖y‖ ^ 3)⁻¹ := mul_le_mul_of_nonneg_right (hh y) (by positivity)
      _ = H * ‖y‖ ^ (α-3) := by rw [Real.rpow_sub hr, Real.rpow_ofNat, div_eq_mul_inv, mul_assoc]
      _ ≤ _ := le_add_of_nonneg_right (norm_nonneg _)
  · simp only [g, if_neg hy', mul_zero, zero_add]
    exact mul_le_of_le_one_right (norm_nonneg _) (inv_le_one_of_one_le₀ (one_le_pow₀ (le_of_not_ge hy')))

/-- In particular the three-dimensional axial strain density is absolutely integrable. -/
theorem integrable_axialBiotSavart_density {w : Space → Space} {α H : ℝ}
    (hw : Continuous w) (hi : Integrable w) (hzero : w 0 = 0) (hα : 0 < α) (hH : 0 ≤ H)
    (hh : ∀ x, ‖w x‖ ≤ H * ‖x‖ ^ α) :
    Integrable (fun y => (y 2) * ‖y‖ ^ (-5 : ℝ) * cartesianCross (w y) (-y) 2) := by
  have hneg (y : Space) : ‖y‖ ^ (-5 : ℝ) = (‖y‖ ^ 5)⁻¹ := by
    rw [Real.rpow_neg (norm_nonneg _), Real.rpow_ofNat]
  have hm := ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2).measurable.mul
    ((continuous_norm.pow 5).measurable.inv)).mul
    ((PiLp.continuous_apply 2 _ 2).comp
      (continuous_cartesianCross.comp (hw.prodMk continuous_neg))).measurable
  refine (integrable_axialBiotSavart_majorant hw hi hzero hα hH hh).mono' ?_ ?_
  · simpa only [hneg] using hm.aestronglyMeasurable
  · exact Filter.Eventually.of_forall (norm_axialBiotSavart_density_le w)

end

end EulerBlowup
