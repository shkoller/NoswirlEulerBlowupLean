import EulerBlowup.ConvolutionLimit
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Differentiating the Newtonian potential of a compact, continuous vorticity
by regularizing the inverse distance at the diagonal. -/

namespace EulerBlowup
open MeasureTheory Set Filter Metric ContinuousLinearMap
open scoped Topology Convolution RealInnerProductSpace
noncomputable section

def regularizedRadius (e : ℝ) (z : Space) := Real.sqrt (‖z‖^2 + e)
def regularizedInverseDistance (e : ℝ) (z : Space) := (regularizedRadius e z)⁻¹
def regularizedInverseDistanceD (e : ℝ) (z : Space) : Space →L[ℝ] ℝ :=
  (-(regularizedRadius e z ^ 3)⁻¹) • innerSL ℝ z

private theorem radius_pos {e : ℝ} (he : 0 < e) (z : Space) :
    0 < regularizedRadius e z := Real.sqrt_pos.2 (by positivity)

private theorem radius_ge {e : ℝ} (he : 0 ≤ e) (z : Space) :
    ‖z‖ ≤ regularizedRadius e z := by
  simpa only [regularizedRadius, Real.sqrt_sq (norm_nonneg z)] using
    Real.sqrt_le_sqrt (show ‖z‖^2 ≤ ‖z‖^2 + e by linarith)

theorem regularizedInverseDistance_hasFDerivAt {e : ℝ} (he : 0 < e) (z : Space) :
    HasFDerivAt (regularizedInverseDistance e) (regularizedInverseDistanceD e z) z := by
  have h := ((hasStrictFDerivAt_norm_sq z).hasFDerivAt.add_const e).sqrt (by positivity)
  have hp := radius_pos he z
  have h' := (hasDerivAt_inv (ne_of_gt hp)).comp_hasFDerivAt z h
  rw [← Nat.cast_smul_eq_nsmul ℝ (2 : ℕ)] at h'
  change HasFDerivAt (regularizedInverseDistance e)
    (-(regularizedRadius e z ^ 2)⁻¹ • (1 / (2 * regularizedRadius e z)) •
      (2 : ℝ) • innerSL ℝ z) z at h'
  rw [smul_smul, smul_smul] at h'
  unfold regularizedInverseDistanceD
  have hcoef : -(regularizedRadius e z ^ 2)⁻¹ * (1 / (2 * regularizedRadius e z)) * 2 =
      -(regularizedRadius e z ^ 3)⁻¹ := by field_simp
  rwa [hcoef] at h'

private theorem regularizedInverseDistanceD_continuous {e : ℝ} (he : 0 < e) :
    Continuous (regularizedInverseDistanceD e) := by
  unfold regularizedInverseDistanceD regularizedRadius
  exact ((((continuous_norm.pow 2).add continuous_const).sqrt.pow 3).inv₀
    (fun z => pow_ne_zero _ (radius_pos he z).ne')).neg.smul (innerSL ℝ).continuous

private theorem regularizedInverseDistanceD_norm {e : ℝ} (he : 0 < e) (z : Space) :
    ‖regularizedInverseDistanceD e z‖ ≤ (regularizedRadius e z ^ 2)⁻¹ := by
  have hp := radius_pos he z
  rw [regularizedInverseDistanceD, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity),
    innerSL_apply_norm]
  calc
    _ ≤ (regularizedRadius e z ^ 3)⁻¹ * regularizedRadius e z := by
      gcongr
      exact radius_ge he.le z
    _ = _ := by field_simp

private theorem regularizedInverseDistanceD_global_bound {e : ℝ} (he : 0 < e) (z : Space) :
    ‖regularizedInverseDistanceD e z‖ ≤ e⁻¹ := by
  apply (regularizedInverseDistanceD_norm he z).trans
  unfold regularizedRadius
  rw [Real.sq_sqrt (by positivity)]
  exact inv_anti₀ he (by nlinarith [sq_nonneg ‖z‖])

private theorem regularizedInverseDistanceD_singular_bound {e : ℝ} (he : 0 < e) {z : Space} (hz : z ≠ 0) :
    ‖regularizedInverseDistanceD e z‖ ≤ (‖z‖^2)⁻¹ := by
  apply (regularizedInverseDistanceD_norm he z).trans
  apply inv_anti₀ (by positivity)
  exact pow_le_pow_left₀ (norm_nonneg _) (radius_ge he.le z) _

private theorem regularized_convolution_hasFDerivAt {ω : Space → Space} (hc : Continuous ω)
    (hs : HasCompactSupport ω) {e : ℝ} (he : 0 < e) (x : Space) :
    HasFDerivAt (fun x => ∫ y, regularizedInverseDistance e (x-y) • ω y)
      (∫ y, (regularizedInverseDistanceD e (x-y)).smulRight (ω y)) x := by
  have hk : Continuous (regularizedInverseDistance e) := continuous_iff_continuousAt.2
    fun z => (regularizedInverseDistance_hasFDerivAt he z).continuousAt
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ) (F := fun x y : Space => regularizedInverseDistance e (x-y) • ω y)
    (F' := fun x y : Space => (regularizedInverseDistanceD e (x-y)).smulRight (ω y)) (μ := volume) (s := univ) (by simp)
    (.of_forall fun x => ((hk.comp (continuous_const.sub continuous_id)).smul hc).aestronglyMeasurable)
    (hs.convolutionExists_left (lsmul ℝ ℝ).flip hc hk.locallyIntegrable x) ?_ ?_
    ((hc.integrable_of_hasCompactSupport (μ := volume) hs).norm.const_mul e⁻¹) ?_
  · exact (((smulRightL ℝ Space Space).continuous.comp
      ((regularizedInverseDistanceD_continuous he).comp (continuous_const.sub continuous_id))).clm_apply hc).aestronglyMeasurable
  · filter_upwards with y x _
    rw [norm_smulRight_apply]
    exact (mul_le_mul_of_nonneg_right (regularizedInverseDistanceD_global_bound he _) (norm_nonneg _))
  · filter_upwards with y x _
    have hsub := (hasFDerivAt_id (𝕜 := ℝ) x).sub (hasFDerivAt_const y x)
    simpa using (((regularizedInverseDistance_hasFDerivAt he (x-y)).comp x hsub).smul_const (ω y))

private theorem regularizedInverseDistance_zero (z : Space) : regularizedInverseDistance 0 z = ‖z‖⁻¹ := by
  simp [regularizedInverseDistance, regularizedRadius]

private theorem regularizedInverseDistanceD_zero (z : Space) :
    regularizedInverseDistanceD 0 z = -(innerSL ℝ (newtonGradientKernel z)) := by
  simp [regularizedInverseDistanceD, newtonGradientKernel, regularizedRadius, map_smul]

private theorem norm_regularizedInverseDistanceD_zero (z : Space) :
    ‖regularizedInverseDistanceD 0 z‖ = (‖z‖^2)⁻¹ := by
  rw [regularizedInverseDistanceD_zero, norm_neg, innerSL_apply_norm, newtonGradientKernel, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  by_cases hz : z = 0
  · simp [hz]
  have hn := norm_pos_iff.mpr hz
  field_simp

private def newtonParameter (n : ℕ) : ℝ := 1 / (n+1 : ℝ)
private theorem newtonParameter_pos (n : ℕ) : 0 < newtonParameter n := by
  unfold newtonParameter
  positivity

private theorem regularizedInverseDistanceD_locallyIntegrable :
    LocallyIntegrable (regularizedInverseDistanceD 0) volume := by
  apply locallyIntegrable_inverse_square.mono
  · exact (by unfold regularizedInverseDistanceD regularizedRadius; fun_prop : Measurable (regularizedInverseDistanceD 0)).aestronglyMeasurable
  · filter_upwards with z
    rw [norm_regularizedInverseDistanceD_zero, Real.norm_eq_abs, abs_of_nonneg (by positivity)]

private theorem radius_tendsto (z : Space) :
    Tendsto (fun n => regularizedRadius (newtonParameter n) z) atTop (𝓝 (regularizedRadius 0 z)) :=
  (tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))).sqrt

private theorem regularizedInverseDistanceD_tendsto_L1 (A : ℝ) :
    Tendsto (fun n => ∫ z in closedBall (0 : Space) A,
      ‖regularizedInverseDistanceD (newtonParameter n) z - regularizedInverseDistanceD 0 z‖) atTop (𝓝 0) := by
  apply kernel_integral_norm_tendsto_zero
    (fun n => (regularizedInverseDistanceD_continuous (newtonParameter_pos n)).locallyIntegrable)
    regularizedInverseDistanceD_locallyIntegrable locallyIntegrable_inverse_square
  · intro n
    filter_upwards [volume.ae_ne (0 : Space)] with z hz
    exact ⟨regularizedInverseDistanceD_singular_bound (newtonParameter_pos n) hz, (norm_regularizedInverseDistanceD_zero z).le⟩
  · filter_upwards [volume.ae_ne (0 : Space)] with z hz
    have hp : regularizedRadius 0 z ≠ 0 := by simpa [regularizedRadius] using hz
    exact (((radius_tendsto z).pow 3).inv₀ (pow_ne_zero _ hp)).neg.smul tendsto_const_nhds

private theorem regularizedInverseDistance_tendsto_L1 (A : ℝ) :
    Tendsto (fun n => ∫ z in closedBall (0 : Space) A,
      ‖regularizedInverseDistance (newtonParameter n) z - regularizedInverseDistance 0 z‖) atTop (𝓝 0) := by
  apply kernel_integral_norm_tendsto_zero (fun n =>
    (continuous_iff_continuousAt.mpr fun z =>
      (regularizedInverseDistance_hasFDerivAt (newtonParameter_pos n) z).continuousAt).locallyIntegrable)
    (by simpa only [funext regularizedInverseDistance_zero] using locallyIntegrable_inverse_norm)
    locallyIntegrable_inverse_norm
  · intro n
    filter_upwards [volume.ae_ne (0 : Space)] with z hz
    simp only [regularizedInverseDistance, Real.norm_eq_abs, abs_inv, abs_of_nonneg (Real.sqrt_nonneg _),
      regularizedRadius, add_zero, Real.sqrt_sq (norm_nonneg _), abs_norm, le_refl, and_true]
    exact inv_anti₀ (norm_pos_iff.mpr hz) (radius_ge (newtonParameter_pos n).le z)
  · filter_upwards [volume.ae_ne (0 : Space)] with z hz
    exact (radius_tendsto z).inv₀ (by simpa [regularizedRadius] using hz)

/-- The spatial derivative of the Newtonian potential of a compact continuous vector field. -/
theorem newtonPotential_hasFDerivAt {ω : Space → Space} (hc : Continuous ω)
    (hs : HasCompactSupport ω) (x : Space) :
    HasFDerivAt (newtonPotential ω)
      ((4 * Real.pi)⁻¹ • ∫ y, (-(innerSL ℝ (newtonGradientKernel (x-y)))).smulRight (ω y)) x := by
  let L : ℝ →L[ℝ] Space →L[ℝ] Space := lsmul ℝ ℝ
  let D := smulRightL ℝ Space Space
  have hd := convolution_tendstoUniformlyOn_ball D hc hs
    (fun n => (regularizedInverseDistanceD_continuous (newtonParameter_pos n)).locallyIntegrable)
    regularizedInverseDistanceD_locallyIntegrable regularizedInverseDistanceD_tendsto_L1 x
  have hf := convolution_tendstoUniformlyOn_ball L hc hs
    (fun n => (continuous_iff_continuousAt.mpr fun z =>
      (regularizedInverseDistance_hasFDerivAt (newtonParameter_pos n) z).continuousAt).locallyIntegrable)
    (by simpa only [funext regularizedInverseDistance_zero] using locallyIntegrable_inverse_norm)
    regularizedInverseDistance_tendsto_L1 x
  have hd' (n : ℕ) (a : Space) : HasFDerivAt (regularizedInverseDistance (newtonParameter n) ⋆[L, volume] ω)
      ((regularizedInverseDistanceD (newtonParameter n) ⋆[D, volume] ω) a) a := by
    rw [← convolution_flip L, ← convolution_flip D]
    exact regularized_convolution_hasFDerivAt hc hs (newtonParameter_pos n) a
  have h := hasFDerivAt_of_tendstoUniformlyOn isOpen_ball hd (fun n a _ => hd' n a)
    (fun a ha => hf.tendsto_at ha) (mem_ball_self (by norm_num : (0:ℝ) < 1) : x ∈ ball x 1)
  rw [← convolution_flip L, ← convolution_flip D] at h
  rw [funext regularizedInverseDistance_zero] at h
  simp only [convolution_def, regularizedInverseDistanceD_zero] at h
  exact h.const_smul ((4 * Real.pi)⁻¹)

theorem newtonPotential_contDiff_one {ω : Space → Space} (hc : Continuous ω)
    (hs : HasCompactSupport ω) : ContDiff ℝ 1 (newtonPotential ω) := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun x => (newtonPotential_hasFDerivAt hc hs x).differentiableAt, ?_⟩
  have h := (hs.continuous_convolution_left (smulRightL ℝ Space Space).flip hc
    regularizedInverseDistanceD_locallyIntegrable).const_smul ((4 * Real.pi)⁻¹)
  exact h.congr (fun x => by simp only [convolution_def, regularizedInverseDistanceD_zero,
    (newtonPotential_hasFDerivAt hc hs x).fderiv]; rfl)

private def curlOfDifferential : (Space →L[ℝ] Space) →L[ℝ] Space :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toContinuousLinearMap.comp
    (pi (fun i : Fin 3 =>
      (EuclideanSpace.proj (i+2)).comp (apply ℝ Space (EuclideanSpace.single (i+1) 1)) -
      (EuclideanSpace.proj (i+1)).comp (apply ℝ Space (EuclideanSpace.single (i+2) 1))))

private theorem curl_newton_integrand (z v : Space) :
    curlOfDifferential ((-(innerSL ℝ (newtonGradientKernel z))).smulRight v) =
      (‖z‖^3)⁻¹ • cartesianCross v z := by
  ext i
  change (-((innerSL ℝ (newtonGradientKernel z)) (EuclideanSpace.single (i+1) 1))) * v (i+2) -
    (-((innerSL ℝ (newtonGradientKernel z)) (EuclideanSpace.single (i+2) 1))) * v (i+1) = _
  have hsingle (w : Space) (j : Fin 3) : (innerSL ℝ w) (EuclideanSpace.single j 1) = w j := by
    change inner ℝ w (EuclideanSpace.single j (1 : ℝ)) = w j
    simpa using (EuclideanSpace.inner_single_right (𝕜 := ℝ) j 1 w)
  rw [hsingle, hsingle]
  fin_cases i <;> simp [newtonGradientKernel, cartesianCross, PiLp.smul_apply, crossProduct] <;> ring

/-- Curl of the Newtonian potential with the sign and normalization of the stated datum. -/
theorem velocityCurl_newtonPotential {ω : Space → Space} (hc : Continuous ω)
    (hs : HasCompactSupport ω) (x : Space) :
    velocityCurl (newtonPotential ω) x = (4 * Real.pi)⁻¹ • ∫ y, biotIntegrand ω x y := by
  change curlOfDifferential (fderiv ℝ (newtonPotential ω) x) = _
  have hi := hs.convolutionExists_left (smulRightL ℝ Space Space).flip hc regularizedInverseDistanceD_locallyIntegrable x
  change Integrable (fun y => (regularizedInverseDistanceD 0 (x-y)).smulRight (ω y)) volume at hi
  simp only [regularizedInverseDistanceD_zero] at hi
  rw [(newtonPotential_hasFDerivAt hc hs x).fderiv, map_smul, ← curlOfDifferential.integral_comp_comm hi]
  simp only [curl_newton_integrand, biotIntegrand]

theorem initialVelocity_eq_curl_newtonPotential {α : ℝ} (χ : RingCutoff) (hα₀ : 0 < α)
    (hα : α < 1/3) :
    initialVelocity α χ = velocityCurl (newtonPotential (cartesianInitialVorticity α χ)) := by
  funext x
  exact (velocityCurl_newtonPotential (cartesianInitialVorticity_continuous χ hα₀ hα)
    (cartesianInitialVorticity_hasCompactSupport χ hα₀ hα) x).symm

theorem initialVelocity_continuous {α : ℝ} (χ : RingCutoff) (hα₀ : 0 < α) (hα : α < 1/3) :
    Continuous (initialVelocity α χ) := by
  rw [initialVelocity_eq_curl_newtonPotential χ hα₀ hα]
  exact curlOfDifferential.continuous.comp ((newtonPotential_contDiff_one
    (cartesianInitialVorticity_continuous χ hα₀ hα)
    (cartesianInitialVorticity_hasCompactSupport χ hα₀ hα)).continuous_fderiv one_ne_zero)

private def differentialTrace : (Space →L[ℝ] Space) →L[ℝ] ℝ :=
  ((LinearMap.trace ℝ Space).comp (coeLM ℝ)).toContinuousLinearMap

/-- A compact source that annihilates gradients has a divergence-free Newtonian potential. -/
theorem newtonPotential_divergence_free {ω : Space → Space} (hc : Continuous ω)
    (hs : HasCompactSupport ω)
    (hsol : ∀ ψ : Space → ℝ, ContDiff ℝ 1 ψ → (∫ y, fderiv ℝ ψ y (ω y)) = 0) (x : Space) :
    LinearMap.trace ℝ Space (fderiv ℝ (newtonPotential ω) x).toLinearMap = 0 := by
  let D := smulRightL ℝ Space Space
  have htrace (c : Space →L[ℝ] ℝ) (v : Space) : differentialTrace (c.smulRight v) = c v :=
    LinearMap.trace_smulRight c.toLinearMap v
  have hz (e : ℝ) (he : 0 < e) :
      differentialTrace ((regularizedInverseDistanceD e ⋆[D, volume] ω) x) = 0 := by
    let ψ := fun y => regularizedInverseDistance e (x-y)
    have hdψ (y : Space) : HasFDerivAt ψ (-regularizedInverseDistanceD e (x-y)) y := by
      simpa [ψ] using (regularizedInverseDistance_hasFDerivAt he (x-y)).comp y
        ((hasFDerivAt_const x y).sub (hasFDerivAt_id (𝕜 := ℝ) y))
    have hψ : ContDiff ℝ 1 ψ := by
      rw [contDiff_one_iff_fderiv]
      exact ⟨fun y => (hdψ y).differentiableAt, ((regularizedInverseDistanceD_continuous he).comp
        (continuous_const.sub continuous_id)).neg.congr (fun y => (hdψ y).fderiv.symm)⟩
    have h := hsol ψ hψ
    simp only [(fun y => (hdψ y).fderiv), neg_apply, integral_neg, neg_eq_zero] at h
    have hi := hs.convolutionExists_left (μ := volume) D.flip hc (regularizedInverseDistanceD_continuous he).locallyIntegrable x
    rw [← convolution_flip D, convolution_def, ← differentialTrace.integral_comp_comm hi]
    convert h using 1
    apply integral_congr_ae
    filter_upwards with y
    exact htrace _ _
  have hd := convolution_tendstoUniformlyOn_ball D hc hs
    (fun n => (regularizedInverseDistanceD_continuous (newtonParameter_pos n)).locallyIntegrable)
    regularizedInverseDistanceD_locallyIntegrable regularizedInverseDistanceD_tendsto_L1 x
  have hlim := differentialTrace.continuous.continuousAt.tendsto.comp
    (hd.tendsto_at (mem_ball_self (by norm_num : (0:ℝ)<1) : x ∈ ball x 1))
  have hzlim : differentialTrace ((regularizedInverseDistanceD 0 ⋆[D, volume] ω) x) = 0 :=
    tendsto_nhds_unique hlim ((tendsto_const_nhds (x := (0:ℝ))).congr
      (fun n => (hz (newtonParameter n) (newtonParameter_pos n)).symm))
  rw [← convolution_flip D, convolution_def] at hzlim
  simp only [regularizedInverseDistanceD_zero] at hzlim
  change differentialTrace (fderiv ℝ (newtonPotential ω) x) = 0
  rw [(newtonPotential_hasFDerivAt hc hs x).fderiv, map_smul]
  exact (congrArg (fun a : ℝ => (4 * Real.pi)⁻¹ • a) hzlim).trans (smul_zero _)

end
end EulerBlowup
