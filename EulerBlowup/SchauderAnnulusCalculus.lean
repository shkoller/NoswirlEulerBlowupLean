import EulerBlowup.BiotSavartVelocity
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! Differentiation and cancellation for the cross-product convolution with
a smooth compactly supported kernel. -/

namespace EulerBlowup

open MeasureTheory Set ContinuousLinearMap
open scoped Convolution

noncomputable section

private def cartesianCrossLinear : Space →ₗ[ℝ] Space →ₗ[ℝ] Space :=
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).toLinearEquiv
  LinearMap.mk₂ ℝ cartesianCross
    (fun a a' b => by
      change e.symm (crossProduct (e (a + a')) (e b)) = _
      simp only [map_add, LinearMap.add_apply]
      rfl)
    (fun c a b => by
      change e.symm (crossProduct (e (c • a)) (e b)) = _
      simp only [map_smul, LinearMap.smul_apply]
      rfl)
    (fun a b b' => by
      change e.symm (crossProduct (e a) (e (b + b'))) = _
      simp only [map_add]
      rfl)
    (fun c a b => by
      change e.symm (crossProduct (e a) (e (c • b))) = _
      simp only [map_smul]
      rfl)

/-- The Euclidean cross product as a continuous bilinear map. -/
def cartesianCrossCLM : Space →L[ℝ] Space →L[ℝ] Space :=
  cartesianCrossLinear.mkContinuous₂ 1 fun a b => by
    change ‖cartesianCross a b‖ ≤ 1 * ‖a‖ * ‖b‖
    simpa only [one_mul] using norm_cartesianCross_le a b

@[simp] theorem cartesianCrossCLM_apply (a b : Space) :
    cartesianCrossCLM a b = cartesianCross a b := rfl

theorem norm_cartesianCrossCLM_le : ‖cartesianCrossCLM‖ ≤ 1 :=
  LinearMap.mkContinuous₂_norm_le _ zero_le_one _

/-- The cross-product convolution, before the Biot–Savart normalization. -/
def biotKernelConvolution (ω K : Space → Space) (x : Space) : Space :=
  ∫ y, cartesianCross (ω y) (K (x-y))

theorem biotKernelConvolution_eq (ω K : Space → Space) :
    biotKernelConvolution ω K = ω ⋆[cartesianCrossCLM, volume] K := rfl

theorem biotKernelConvolution_hasFDerivAt {ω K : Space → Space} (hω : LocallyIntegrable ω volume)
    (hK : ContDiff ℝ 1 K) (hs : HasCompactSupport K) (x : Space) :
    HasFDerivAt (biotKernelConvolution ω K)
      ((ω ⋆[cartesianCrossCLM.precompR Space, volume] fderiv ℝ K) x) x :=
  hs.hasFDerivAt_convolution_right cartesianCrossCLM hω hK x

theorem biotKernelConvolution_contDiff_two {ω K : Space → Space}
    (hω : LocallyIntegrable ω volume) (hK : ContDiff ℝ 2 K) (hs : HasCompactSupport K) :
    ContDiff ℝ 2 (biotKernelConvolution ω K) :=
  hs.contDiff_convolution_right cartesianCrossCLM hω hK

/-- The integral of the full derivative of a compactly supported smooth function vanishes. -/
theorem integral_fderiv_eq_zero_of_hasCompactSupport {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : Space → E} (hf : ContDiff ℝ 1 f) (hs : HasCompactSupport f) :
    (∫ x, fderiv ℝ f x) = 0 := by
  have hD := hf.continuous_fderiv one_ne_zero
  have hi := hD.integrable_of_hasCompactSupport (μ := volume) (hs.fderiv ℝ)
  ext v
  rw [ContinuousLinearMap.integral_apply hi, zero_apply]
  have hv : Integrable (fun x => fderiv ℝ f x v) := (apply ℝ E v).integrable_comp hi
  have hp := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable (f := fun _ : Space => (1 : ℝ))
    (g := f) (v := v) (by simp) (by simpa only [one_smul] using hv)
    (by simpa only [one_smul] using hf.continuous.integrable_of_hasCompactSupport (μ := volume) hs)
    (fun _ _ => differentiableAt_const _) (fun x _ => hf.differentiable one_ne_zero x)
  simpa using hp

/-- The Hölder seminorm controls convolution against a mean-zero kernel by its
absolute moment of order `α`. The map is allowed to take operator values. -/
theorem norm_convolution_le_weighted_moment {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (L : Space →L[ℝ] E →L[ℝ] F) {ω : Space → Space} {g : Space → E} {α H : ℝ}
    (hω : LocallyIntegrable ω volume) (hα : 0 ≤ α)
    (hh : ∀ x y, ‖ω x - ω y‖ ≤ H * ‖x-y‖ ^ α)
    (hg : Continuous g) (hs : HasCompactSupport g) (hz : (∫ z, g z) = 0) (x : Space) :
    ‖(ω ⋆[L, volume] g) x‖ ≤ ‖L‖ * H * ∫ z, ‖g z‖ * ‖z‖ ^ α := by
  let W := fun z : Space => ‖g z‖ * ‖z‖ ^ α
  have hwc : Continuous W := hg.norm.mul (continuous_norm.rpow_const (fun _ => Or.inr hα))
  have hW : Integrable W := hwc.integrable_of_hasCompactSupport hs.norm.mul_right
  have hgint := hg.integrable_of_hasCompactSupport (μ := volume) hs
  have hginx := (integrable_comp_sub_left g x).2 hgint
  have hconst := (L (ω x)).integrable_comp hginx
  have hconv := hs.convolutionExists_right L hω hg x
  have hzero : (∫ y, L (ω x) (g (x-y))) = 0 := by
    rw [(L (ω x)).integral_comp_comm hginx, integral_sub_left_eq_self, hz, map_zero]
  have hsub : (ω ⋆[L, volume] g) x = ∫ y, L (ω y - ω x) (g (x-y)) := by
    simp_rw [map_sub, sub_apply]
    rw [integral_sub hconv hconst, hzero, sub_zero]
    rfl
  rw [hsub]
  calc
    _ ≤ ∫ y, (‖L‖ * H) * W (x-y) := by
      apply norm_integral_le_of_norm_le (((integrable_comp_sub_left W x).2 hW).const_mul _)
      filter_upwards with y
      refine (L.le_opNorm₂ _ _).trans ?_
      have hh' := hh y x
      rw [norm_sub_rev y x] at hh'
      dsimp only [W]
      calc
        _ ≤ ‖L‖ * (H * ‖x-y‖ ^ α) * ‖g (x-y)‖ := by gcongr
        _ = _ := by ring
    _ = _ := by rw [integral_const_mul, integral_sub_left_eq_self]

end

end EulerBlowup
