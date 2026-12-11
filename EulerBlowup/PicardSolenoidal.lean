import EulerBlowup.CurlRegularity
import Mathlib.Analysis.Calculus.BumpFunction.Convolution

/-! A compact curl pairs to zero against the gradient of any C¹ scalar test. -/
namespace EulerBlowup
open MeasureTheory Set Metric Filter ContinuousLinearMap
open scoped Topology Convolution ContDiff
noncomputable section

private theorem curl_gradient_compact_test {v : Space → Space} (hv : ContDiff ℝ 1 v)
    (hs : HasCompactSupport (velocityCurl v)) {ψ : Space → ℝ} (hψ : ContDiff ℝ 1 ψ) (ht : HasCompactSupport ψ) :
    (∫ x, fderiv ℝ ψ x (velocityCurl v x))=0 := by
  let W := velocityCurl v
  have hc : Continuous W := curlOfGradient.continuous.comp (hv.continuous_fderiv one_ne_zero)
  let δ := fun n : ℕ => 1/(n+1:ℝ)
  have hδ (n : ℕ) : 0<δ n := by dsimp [δ]; positivity
  let φ : ℕ → ContDiffBump (0:Space) := fun n => ⟨δ n/2,δ n,half_pos (hδ n),half_lt_self (hδ n)⟩
  have shrink : Tendsto (fun n => (φ n).rOut) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let g := fun n => (φ n).normed volume ⋆[lsmul ℝ ℝ,volume] ψ
  have smooth (n) : ContDiff ℝ ∞ (g n) := (φ n).hasCompactSupport_normed.contDiff_convolution_left
    (lsmul ℝ ℝ) (φ n).contDiff_normed hψ.continuous.locallyIntegrable
  have comp (n) : HasCompactSupport (g n) := (φ n).hasCompactSupport_normed.convolution (lsmul ℝ ℝ) ht
  let D := fderiv ℝ ψ
  have dC : Continuous D := hψ.continuous_fderiv one_ne_zero
  have grad (n) (x) : fderiv ℝ (g n) x = ((φ n).normed volume ⋆[lsmul ℝ ℝ,volume] D) x := by
    have eq := (ht.hasFDerivAt_convolution_right (μ := volume) (lsmul ℝ ℝ) (((φ n).continuous_normed (μ := volume)).locallyIntegrable)
      hψ x).fderiv
    exact eq
  obtain ⟨M,hm⟩ := (ht.fderiv ℝ).exists_bound_of_continuous dC
  have dBound (n) (x) : ‖fderiv ℝ (g n) x‖≤3*M := by
    rw [grad]
    have b := (φ n).dist_normed_convolution_le (μ := volume) (x₀ := x) dC.aestronglyMeasurable
      (fun y _ => by rw [dist_eq_norm]; exact (norm_sub_le ..).trans (add_le_add (hm y) (hm x)))
    rw [dist_eq_norm] at b
    exact (norm_le_norm_sub_add ..).trans ((add_le_add b (hm x)).trans_eq (by ring))
  have conv (x) : Tendsto (fun n => fderiv ℝ (g n) x) atTop (𝓝 (D x)) := by
    simpa only [grad] using ContDiffBump.convolution_tendsto_right_of_continuous (μ := volume) shrink dC x
  have lim := tendsto_integral_of_dominated_convergence (μ := volume) (fun x => (3*M)*‖W x‖)
    (F := fun n x => fderiv ℝ (g n) x (W x)) (f := fun x => D x (W x))
    (fun n => (((smooth n).continuous_fderiv (by norm_num)).clm_apply hc).aestronglyMeasurable)
    ((hc.integrable_of_hasCompactSupport hs).norm.const_mul (3*M))
    (fun n => Eventually.of_forall (fun x => ((fderiv ℝ (g n) x).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (dBound n x) (norm_nonneg _))))
    (Eventually.of_forall (fun x => ((ContinuousLinearMap.apply ℝ ℝ (W x)).continuous.tendsto _).comp (conv x)))
  have z (n) : (∫ x, fderiv ℝ (g n) x (W x))=0 := velocityCurl_gradient_test_smooth hv (smooth n) (comp n)
  simp_rw [z] at lim
  exact (tendsto_nhds_unique tendsto_const_nhds lim).symm

theorem velocityCurl_gradient_test {v : Space → Space} (hv : ContDiff ℝ 1 v)
    (hs : HasCompactSupport (velocityCurl v)) {ψ : Space → ℝ} (hψ : ContDiff ℝ 1 ψ) :
    (∫ x, fderiv ℝ ψ x (velocityCurl v x))=0 := by
  obtain ⟨S,bound⟩ := hs.isBounded.exists_norm_le
  let χ : ContDiffBump (0:Space) := ⟨|S|+1,|S|+2,by positivity,by linarith⟩
  let q := fun x => χ x*ψ x
  have eq : (∫ x, fderiv ℝ ψ x (velocityCurl v x))=∫ x, fderiv ℝ q x (velocityCurl v x) := by
    apply integral_congr_ae
    filter_upwards with x
    by_cases h : velocityCurl v x=0
    · simp [h]
    · have b := bound x (subset_tsupport _ h)
      have inner : x ∈ ball 0 χ.rIn := by rw [mem_ball,dist_zero_right]; change ‖x‖ < abs S + 1; linarith [le_abs_self S]
      have agree : q =ᶠ[𝓝 x] ψ := by
        filter_upwards [χ.eventuallyEq_one_of_mem_ball inner] with y hy
        change χ y*ψ y=ψ y
        rw [show χ y=1 from hy,one_mul]
      rw [agree.fderiv_eq]
  rw [eq]
  exact curl_gradient_compact_test hv hs (χ.contDiff.mul hψ) χ.hasCompactSupport.mul_right

end
end EulerBlowup
