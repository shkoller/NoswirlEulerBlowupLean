import EulerBlowup.SchauderAnnulusCalculus
import EulerBlowup.SchauderAnnulusKernel

/-! Quantitative first and second derivative estimates for the dyadic
Biot–Savart pieces. -/

namespace EulerBlowup

open MeasureTheory Set ContinuousLinearMap
open scoped Convolution ContDiff

noncomputable section

local notation "SecondDerivative" => (Space →L[ℝ] Space →L[ℝ] Space)

theorem fderiv_dilatedKernel {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Space → E) (a c : ℝ) (x : Space) :
    fderiv ℝ (fun z : Space => c • f (a • z)) x = (c*a) • fderiv ℝ f (a • x) := by
  change fderiv ℝ (c • (fun z : Space => f (a • z))) x = _
  rw [fderiv_const_smul_field, Pi.smul_apply, fderiv_comp_smul, smul_smul]

private theorem fderiv_schauderDyadicKernel (n : ℕ) :
    fderiv ℝ (schauderDyadicKernel n) = fun z => ((2 : ℝ)^n)^3 •
      fderiv ℝ schauderAnnulusKernel (((2 : ℝ)^n) • z) := by
  funext z
  change fderiv ℝ (fun y : Space => ((2 : ℝ)^n)^2 •
    schauderAnnulusKernel (((2 : ℝ)^n) • y)) z = _
  rw [fderiv_dilatedKernel, ← pow_succ]

private theorem fderiv_fderiv_schauderDyadicKernel (n : ℕ) :
    fderiv ℝ (fderiv ℝ (schauderDyadicKernel n)) = fun z => ((2 : ℝ)^n)^4 •
      fderiv ℝ (fderiv ℝ schauderAnnulusKernel) (((2 : ℝ)^n) • z) := by
  funext z
  rw [fderiv_schauderDyadicKernel, fderiv_dilatedKernel (fderiv ℝ schauderAnnulusKernel), ← pow_succ]

private theorem integral_weighted_dilated {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Space → E) {a c : ℝ} (ha : 0 < a) (hc : 0 ≤ c) (α : ℝ) :
    (∫ z : Space, ‖c • f (a • z)‖ * ‖z‖ ^ α) =
      (c * (a^3)⁻¹ * (a^α)⁻¹) * ∫ z : Space, ‖f z‖ * ‖z‖ ^ α := by
  let W := fun z : Space => ‖f z‖ * ‖z‖ ^ α
  have h (z : Space) : ‖c • f (a • z)‖ * ‖z‖ ^ α = (c * (a^α)⁻¹) * W (a • z) := by
    have hap : a ^ α ≠ 0 := (Real.rpow_pos_of_pos ha _).ne'
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc]
    unfold W
    rw [norm_smul a z, Real.norm_eq_abs, abs_of_pos ha, Real.mul_rpow ha.le (norm_nonneg z)]
    field_simp
  simp_rw [h]
  rw [integral_const_mul, Measure.integral_comp_smul_of_nonneg volume W a (hR := ha.le),
    finrank_euclideanSpace_fin, smul_eq_mul]
  ring

private theorem real_pow_nat_rpow {a : ℝ} (ha : 0 ≤ a) (n : ℕ) (α : ℝ) :
    (a^n)^α = (a^α)^n := by
  rw [← Real.rpow_natCast_mul ha, mul_comm, Real.rpow_mul_natCast ha]

private theorem integral_weighted_first_scale (α : ℝ) (n : ℕ) :
    (∫ z : Space, ‖fderiv ℝ (schauderDyadicKernel n) z‖ * ‖z‖ ^ α) =
      ((2 : ℝ)^(-α))^n * ∫ z : Space, ‖fderiv ℝ schauderAnnulusKernel z‖ * ‖z‖ ^ α := by
  have hp : 0 < (2 : ℝ)^n := by positivity
  rw [fderiv_schauderDyadicKernel, integral_weighted_dilated (fderiv ℝ schauderAnnulusKernel)
    hp (by positivity),
    mul_inv_cancel₀ (pow_ne_zero _ hp.ne'), one_mul, ← Real.rpow_neg hp.le,
    real_pow_nat_rpow (by norm_num)]

private theorem integral_weighted_second_scale (α : ℝ) (n : ℕ) :
    (∫ z : Space, ‖fderiv ℝ (fderiv ℝ (schauderDyadicKernel n)) z‖ * ‖z‖ ^ α) =
      ((2 : ℝ)^(1-α))^n * ∫ z : Space, ‖fderiv ℝ (fderiv ℝ schauderAnnulusKernel) z‖ * ‖z‖ ^ α := by
  let t := (2 : ℝ)^n
  have ht : 0 < t := by positivity
  have he : t^4 * (t^3)⁻¹ * (t^α)⁻¹ = t^(1-α) := by
    rw [Real.rpow_sub ht, Real.rpow_one, div_eq_mul_inv]
    field_simp [ht.ne']
  rw [fderiv_fderiv_schauderDyadicKernel, integral_weighted_dilated
    (fderiv ℝ (fderiv ℝ schauderAnnulusKernel)) ht (by positivity), he]
  exact congrArg (fun c : ℝ => c * ∫ z : Space,
    ‖fderiv ℝ (fderiv ℝ schauderAnnulusKernel) z‖ * ‖z‖ ^ α)
      (real_pow_nat_rpow (by norm_num) n (1-α))

theorem schauderDyadicConvolution_contDiff_two {w : Space → Space} (hw : Continuous w) (n : ℕ) :
    ContDiff ℝ 2 (biotKernelConvolution w (schauderDyadicKernel n)) :=
  biotKernelConvolution_contDiff_two hw.locallyIntegrable
    ((schauderDyadicKernel_contDiff n).of_le (WithTop.coe_le_coe.mpr le_top))
    (schauderDyadicKernel_hasCompactSupport n)

/-- The weighted first and second derivative moments of the fixed unit annulus. -/
def schauderAnnulusDerivativeMoment (α : ℝ) : ℝ :=
  (∫ z : Space, ‖fderiv ℝ schauderAnnulusKernel z‖ * ‖z‖ ^ α) +
    ∫ z : Space, ‖fderiv ℝ (fderiv ℝ schauderAnnulusKernel) z‖ * ‖z‖ ^ α

theorem schauderAnnulusDerivativeMoment_nonneg (α : ℝ) :
    0 ≤ schauderAnnulusDerivativeMoment α :=
  add_nonneg (integral_nonneg fun _ => by positivity) (integral_nonneg fun _ => by positivity)

/-- Bounds at each scale with a coefficient linear in the Hölder seminorm of the source. -/
theorem schauderDyadicConvolution_uniform_estimates {w : Space → Space} {α H : ℝ}
    (hw : Continuous w) (hα : 0 ≤ α) (hH : 0 ≤ H)
    (hh : ∀ x y, ‖w x - w y‖ ≤ H * ‖x-y‖ ^ α) :
    ∀ n : ℕ, (∀ x, ‖fderiv ℝ (biotKernelConvolution w (schauderDyadicKernel n)) x‖ ≤
      (H * schauderAnnulusDerivativeMoment α) * ((2 : ℝ)^(-α))^n) ∧
      ∀ x y, ‖fderiv ℝ (biotKernelConvolution w (schauderDyadicKernel n)) x -
        fderiv ℝ (biotKernelConvolution w (schauderDyadicKernel n)) y‖ ≤
          (H * schauderAnnulusDerivativeMoment α) * ((2 : ℝ)^(1-α))^n * ‖x-y‖ := by
  letI : NormedAddCommGroup SecondDerivative := inferInstance
  letI : NormedSpace ℝ SecondDerivative := inferInstance
  letI : CompleteSpace SecondDerivative := inferInstance
  letI : NormedAddCommGroup (SecondDerivative →L[ℝ] SecondDerivative) := inferInstance
  letI : NormedSpace ℝ (SecondDerivative →L[ℝ] SecondDerivative) := inferInstance
  letI : CompleteSpace (SecondDerivative →L[ℝ] SecondDerivative) := inferInstance
  let W₁ := ∫ z : Space, ‖fderiv ℝ schauderAnnulusKernel z‖ * ‖z‖ ^ α
  let W₂ := ∫ z : Space, ‖fderiv ℝ (fderiv ℝ schauderAnnulusKernel) z‖ * ‖z‖ ^ α
  let A := H * (W₁ + W₂)
  have hw₁ : 0 ≤ W₁ := integral_nonneg fun _ => by positivity
  have hw₂ : 0 ≤ W₂ := integral_nonneg fun _ => by positivity
  have hA₁ : H * W₁ ≤ A := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hw₂) hH
  have hA₂ : H * W₂ ≤ A := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hw₁) hH
  have hcoef {l W : ℝ} (hl : l ≤ 1) (hW : 0 ≤ W) (hWA : H * W ≤ A) : l * H * W ≤ A := by
    have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hl hH) hW
    rw [one_mul] at h
    exact h.trans hWA
  intro n
  let K := schauderDyadicKernel n
  let u := biotKernelConvolution w K
  let L₁ := cartesianCrossCLM.precompR Space
  let L₂ := L₁.precompR Space
  have hL₁ : ‖L₁‖ ≤ 1 := (norm_precompR_le _ _).trans norm_cartesianCrossCLM_le
  have hL₂ : ‖L₂‖ ≤ 1 := (norm_precompR_le _ _).trans hL₁
  have hK2 : ContDiff ℝ 2 K := (schauderDyadicKernel_contDiff n).of_le (WithTop.coe_le_coe.mpr le_top)
  have hK1 : ContDiff ℝ 1 K := hK2.of_le (by norm_num)
  have hDK : ContDiff ℝ 1 (fderiv ℝ K) := hK2.fderiv_right (by norm_num)
  have hs := schauderDyadicKernel_hasCompactSupport n
  have hD : fderiv ℝ u = w ⋆[L₁, volume] fderiv ℝ K :=
    funext fun x => (biotKernelConvolution_hasFDerivAt hw.locallyIntegrable hK1 hs x).fderiv
  have hDD (x : Space) : fderiv ℝ (fderiv ℝ u) x = (w ⋆[L₂, volume] fderiv ℝ (fderiv ℝ K)) x := by
    rw [hD]
    exact ((hs.fderiv ℝ).hasFDerivAt_convolution_right L₁ hw.locallyIntegrable hDK x).fderiv
  constructor
  · intro x
    change ‖fderiv ℝ u x‖ ≤ A * ((2 : ℝ)^(-α))^n
    rw [hD]
    have h := norm_convolution_le_weighted_moment L₁ hw.locallyIntegrable hα hh
      (hK1.continuous_fderiv one_ne_zero) (hs.fderiv ℝ)
      (integral_fderiv_eq_zero_of_hasCompactSupport hK1 hs) x
    rw [show K = schauderDyadicKernel n from rfl, integral_weighted_first_scale α n] at h
    calc
      _ ≤ ‖L₁‖ * H * (((2 : ℝ)^(-α))^n * W₁) := h
      _ = (‖L₁‖ * H * W₁) * ((2 : ℝ)^(-α))^n := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (hcoef hL₁ hw₁ hA₁) (by positivity)
  · have hbound (x : Space) : ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ A * ((2 : ℝ)^(1-α))^n := by
      rw [hDD]
      have h := norm_convolution_le_weighted_moment L₂ hw.locallyIntegrable hα hh
        (hDK.continuous_fderiv one_ne_zero) ((hs.fderiv ℝ).fderiv ℝ)
        (integral_fderiv_eq_zero_of_hasCompactSupport hDK (hs.fderiv ℝ)) x
      rw [show K = schauderDyadicKernel n from rfl, integral_weighted_second_scale α n] at h
      calc
        _ ≤ ‖L₂‖ * H * (((2 : ℝ)^(1-α))^n * W₂) := h
        _ = (‖L₂‖ * H * W₂) * ((2 : ℝ)^(1-α))^n := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (hcoef hL₂ hw₂ hA₂) (by positivity)
    have hu : ContDiff ℝ 2 u := schauderDyadicConvolution_contDiff_two hw n
    have hdu : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
    intro x y
    exact convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hdu.differentiable one_ne_zero z) (fun z _ => hbound z) (mem_univ y) (mem_univ x)

/-- The derivative size and Lipschitz estimates for all annuli with one
nonnegative coefficient. -/
theorem schauderDyadicConvolution_estimates {w : Space → Space} {α H : ℝ}
    (hw : Continuous w) (hα : 0 ≤ α) (hH : 0 ≤ H)
    (hh : ∀ x y, ‖w x - w y‖ ≤ H * ‖x-y‖ ^ α) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ n : ℕ,
      (∀ x, ‖fderiv ℝ (biotKernelConvolution w (schauderDyadicKernel n)) x‖ ≤ A * ((2 : ℝ)^(-α))^n) ∧
      ∀ x y, ‖fderiv ℝ (biotKernelConvolution w (schauderDyadicKernel n)) x -
        fderiv ℝ (biotKernelConvolution w (schauderDyadicKernel n)) y‖ ≤
          A * ((2 : ℝ)^(1-α))^n * ‖x-y‖ :=
  ⟨H * schauderAnnulusDerivativeMoment α, mul_nonneg hH (schauderAnnulusDerivativeMoment_nonneg α),
    schauderDyadicConvolution_uniform_estimates hw hα hH hh⟩

end

end EulerBlowup
