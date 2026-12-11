import EulerBlowup.SchauderAnnulusCalculus
import EulerBlowup.SchauderAnnulusKernel
import EulerBlowup.SchauderSummation

/-! Reconstruction of the Biot–Savart integral from the compact annular kernels. -/

namespace EulerBlowup
open MeasureTheory Set Filter Finset
open scoped Topology
noncomputable section

private theorem cross_newton (ω : Space → Space) (x y : Space) :
    cartesianCross (ω y) (newtonGradientKernel (x-y)) = biotIntegrand ω x y :=
  (cartesianCrossCLM (ω y)).map_smul _ _

theorem schauderDyadicVelocity_summable {ω : Space → Space} (hc : Continuous ω)
    (hs : HasCompactSupport ω) (x : Space) :
    Summable (fun n => biotKernelConvolution ω (schauderDyadicKernel n) x) := by
  obtain ⟨M,hM⟩ := hs.exists_bound_of_continuous hc
  let F := schauderAnnulusKernel
  let C := M * ∫ z, ‖F z‖
  apply ((summable_geometric_two).mul_left C).of_norm_bounded
  intro n
  let a : ℝ := 2^n
  have ha : 0 < a := by dsimp [a]; positivity
  have hscaled : Integrable (fun z : Space => ‖schauderDyadicKernel n z‖) volume :=
    ((schauderDyadicKernel_contDiff n).continuous.integrable_of_hasCompactSupport
      (schauderDyadicKernel_hasCompactSupport n)).norm
  calc
    ‖biotKernelConvolution ω (schauderDyadicKernel n) x‖ ≤ ∫ y, M * ‖schauderDyadicKernel n (x-y)‖ := by
      apply norm_integral_le_of_norm_le (((integrable_comp_sub_left _ x).2 hscaled).const_mul M)
      filter_upwards with y
      exact (norm_cartesianCross_le _ _).trans (mul_le_mul_of_nonneg_right (hM _) (norm_nonneg _))
    _ = M * (a^2 * (a^3)⁻¹ * ∫ z, ‖F z‖) := by
      rw [integral_const_mul, integral_sub_left_eq_self (fun z => ‖schauderDyadicKernel n z‖) volume x]
      simp_rw [schauderDyadicKernel, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ((2:ℝ)^n))]
      rw [integral_const_mul, volume.integral_comp_smul_of_nonneg (fun z => ‖F z‖) a (hR := ha.le)]
      simp [smul_eq_mul, mul_assoc, F,a]
    _ = C * (1/2:ℝ)^n := by
      rw [one_div, inv_pow]
      change M * (a^2*(a^3)⁻¹ * _) = (M * _) * a⁻¹
      field_simp

/-- Absolute summability and the cutoff identity identify the series at every observation point. -/
theorem biotIntegrand_integral_eq_far_add_tsum {ω : Space → Space} (hc : Continuous ω)
    (hs : HasCompactSupport ω) (x : Space) :
    (∫ y, biotIntegrand ω x y) = biotKernelConvolution ω schauderFarKernel x +
      ∑' n, biotKernelConvolution ω (schauderDyadicKernel n) x := by
  let K := fun y => biotIntegrand ω x y
  let c := fun (n : ℕ) (y : Space) => schauderCutoff (((2 : ℝ)^n) • (x-y))
  let v := fun n => ∫ y, c n y • K y
  have hi : Integrable K volume := biotIntegrand_integrable hc hs x
  have hcm (n : ℕ) : Continuous (c n) :=
    schauderCutoff_contDiff.continuous.comp ((continuous_const.sub continuous_id).const_smul _)
  have hdom (n : ℕ) (y : Space) : ‖c n y • K y‖ ≤ ‖K y‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (schauderCutoff_nonneg _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (schauderCutoff_le_one _)
  have hmeas (n : ℕ) : AEStronglyMeasurable (fun y => c n y • K y) volume :=
    (hcm n).aestronglyMeasurable.smul hi.aestronglyMeasurable
  have hci (n) : Integrable (fun y => c n y • K y) volume :=
    hi.norm.mono' (hmeas n) (.of_forall (hdom n))
  have hpiece (n : ℕ) : biotKernelConvolution ω (schauderDyadicKernel n) x = v n - v (n+1) := by
    rw [show v n - v (n+1) = ∫ y, (c n y • K y - c (n+1) y • K y) from (integral_sub (hci n) (hci _)).symm]
    apply integral_congr_ae
    filter_upwards with y
    rw [schauderDyadicKernel_eq]
    change (cartesianCrossCLM (ω y)) (_ • _) = _
    rw [map_smul, cartesianCrossCLM_apply, cross_newton, sub_smul]
  have hfar : biotKernelConvolution ω schauderFarKernel x = (∫ y, K y) - v 0 := by
    rw [show (∫ y,K y) - v 0 = ∫ y, (K y - c 0 y • K y) from (integral_sub hi (hci 0)).symm]
    apply integral_congr_ae
    filter_upwards with y
    change (cartesianCrossCLM (ω y)) ((1-schauderCutoff (x-y)) • newtonGradientKernel (x-y)) = _
    rw [map_smul, cartesianCrossCLM_apply, cross_newton, sub_smul, one_smul]
    simp [c, K]
  have hv : Tendsto v atTop (𝓝 0) := by
    have hz : ∀ᵐ y ∂volume, Tendsto (fun n => c n y • K y) atTop (𝓝 0) := by
      filter_upwards [volume.ae_ne x] with y hy
      have hxy := norm_pos_iff.mpr (sub_ne_zero.mpr hy.symm)
      have hlarge := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).atTop_mul_const hxy
      apply tendsto_const_nhds.congr'
      filter_upwards [hlarge.eventually_ge_atTop 2] with n hn
      have hcut : c n y = 0 := schauderCutoff_eq_zero (by simpa [norm_smul] using hn)
      rw [hcut, zero_smul]
    simpa only [integral_zero] using
      tendsto_integral_of_dominated_convergence (fun y => ‖K y‖) (hmeas) hi.norm
        (fun n => .of_forall (hdom n)) hz
  have hsum (N : ℕ) : ∑ n ∈ range N, biotKernelConvolution ω (schauderDyadicKernel n) x = v 0 - v N := by
    induction N with
    | zero => simp
    | succ N ih => rw [sum_range_succ, ih, hpiece]; abel
  have hval := tendsto_nhds_unique (schauderDyadicVelocity_summable hc hs x).hasSum.tendsto_sum_nat
    (((tendsto_const_nhds (x := v 0)).sub hv).congr fun n => (hsum n).symm)
  rw [sub_zero] at hval
  rw [hfar, hval, sub_add_cancel]

end
end EulerBlowup
