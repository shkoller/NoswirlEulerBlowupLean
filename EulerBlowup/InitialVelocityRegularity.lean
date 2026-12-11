import EulerBlowup.SchauderVelocity
import EulerBlowup.SchauderAnnulusEstimates
import EulerBlowup.SchauderAnnulusExterior
import EulerBlowup.NewtonCurl
import EulerBlowup.InitialEnergy

/-! Spatial regularity and curl of the explicit initial velocity in Theorem 1.2. -/
namespace EulerBlowup
open MeasureTheory
noncomputable section

theorem IsHolderVelocity.const_smul {α : ℝ} {v : Space → Space}
    (hv : IsHolderVelocity α v) (c : ℝ) : IsHolderVelocity α (fun x => c • v x) := by
  obtain ⟨hc, K, hK, hb, hh⟩ := hv
  have hd (x : Space) : fderiv ℝ (fun y => c • v y) x = c • fderiv ℝ v x :=
    (((hc.differentiable one_ne_zero x).hasFDerivAt).const_smul c).fderiv
  refine ⟨hc.const_smul c, ‖c‖ * K, mul_nonneg (norm_nonneg _) hK, fun x => ?_, fun x y => ?_⟩
  · rw [hd, norm_smul, norm_smul]
    exact ⟨mul_le_mul_of_nonneg_left (hb x).1 (norm_nonneg _),
      mul_le_mul_of_nonneg_left (hb x).2 (norm_nonneg _)⟩
  · have heq : c • fderiv ℝ v x - c • fderiv ℝ v y = c • (fderiv ℝ v x - fderiv ℝ v y) := by
      ext z i
      simp [smul_sub]
    rw [hd, hd, heq, norm_smul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hh x y) (norm_nonneg _)

/-- The Biot–Savart integral gains a derivative in the bounded Hölder norm. -/
theorem biotSavart_holderVelocity {α H : ℝ} {ω : Space → Space}
    (hp : 0 < α) (hα : α < 1) (hc : Continuous ω) (hs : HasCompactSupport ω)
    (hH : 0 ≤ H) (hh : ∀ x y, ‖ω x-ω y‖ ≤ H*‖x-y‖^α) :
    IsHolderVelocity α (fun x => (4*Real.pi)⁻¹ • ∫ y, biotIntegrand ω x y) := by
  obtain ⟨B,hB⟩ := biotIntegrand_integral_bounded hc hs
  obtain ⟨A,hA,ha⟩ := schauderDyadicConvolution_estimates hc hp.le hH hh
  obtain ⟨hf,M,hM,hm,hl⟩ := schauderFarConvolution_estimates hc (hc.integrable_of_hasCompactSupport hs)
  apply IsHolderVelocity.const_smul
  exact holderVelocity_of_annular_bounds hp hα hA hM hB (biotIntegrand_integral_eq_far_add_tsum hc hs)
    (hf.of_le (by norm_num)) hm hl (fun n => (schauderDyadicConvolution_contDiff_two hc n).of_le (by norm_num))
    (schauderDyadicVelocity_summable hc hs 0) (fun n => (ha n).1)
    (fun n x y => by simpa only [mul_right_comm A] using (ha n).2 x y)

theorem initialVelocity_isHolder {α : ℝ} (χ : RingCutoff) (hp : 0 < α) (hα : α < 1/3) :
    IsHolderVelocity α (initialVelocity α χ) := by
  obtain ⟨H,hH,hh⟩ := cartesianInitialVorticity_holder χ hp hα
  exact biotSavart_holderVelocity hp (by linarith) (cartesianInitialVorticity_continuous χ hp hα)
    (cartesianInitialVorticity_hasCompactSupport χ hp hα) hH hh

theorem velocityCurl_initialVelocity {α : ℝ} (χ : RingCutoff) (hp : 0 < α) (hα : α < 1/3) :
    velocityCurl (initialVelocity α χ) = cartesianInitialVorticity α χ :=
  initialVelocity_curl_of_contDiff χ hp hα (initialVelocity_isHolder χ hp hα).1

theorem initialVelocity_divergence_free {α : ℝ} (χ : RingCutoff) (hp : 0 < α) (hα : α < 1/3)
    (x : Space) : LinearMap.trace ℝ Space (fderiv ℝ (initialVelocity α χ) x).toLinearMap = 0 :=
  initialVelocity_divergence_of_contDiff χ hp hα (initialVelocity_isHolder χ hp hα).1 x

/-- The four conclusions about the prescribed datum in the blowup theorem. -/
theorem initialVelocity_main_data {α : ℝ} (χ : RingCutoff) (hp : 0 < α) (hα : α < 1/3) :
    IsHolderVelocity α (initialVelocity α χ) ∧ MemLp (initialVelocity α χ) 2 volume ∧
    velocityCurl (initialVelocity α χ) = cartesianInitialVorticity α χ ∧
    HasCompactSupport (velocityCurl (initialVelocity α χ)) := by
  have hcurl := velocityCurl_initialVelocity χ hp hα
  exact ⟨initialVelocity_isHolder χ hp hα, initialVelocity_memLp_two χ hp hα, hcurl,
    hcurl ▸ cartesianInitialVorticity_hasCompactSupport χ hp hα⟩

end
end EulerBlowup
