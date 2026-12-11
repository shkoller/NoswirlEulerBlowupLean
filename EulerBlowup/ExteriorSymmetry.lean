import EulerBlowup.ExteriorMeridional
import EulerBlowup.SchauderAnnulusExteriorKernel
import Mathlib.Analysis.Calculus.ContDiff.Convolution

/-! Smoothness and reflection symmetries of the actual exterior cut. -/
namespace EulerBlowup
open Set Filter MeasureTheory ContinuousLinearMap
open scoped Topology ContDiff Convolution
noncomputable section
local notation "Plane" => ℝ × ℝ

def exteriorOrthogonal (c s δ t : ℝ) (x : Space) : Space :=
  WithLp.toLp 2 ![c*x 0-δ*s*x 1,s*x 0+δ*c*x 1,t*x 2]

private theorem exterior_sign_cases (v : ℝ) (h : v^2 = 1) : v = 1 ∨ v = -1 := by
  exact sq_eq_one_iff.mp h

theorem exteriorOrthogonal_inverse (c s δ t : ℝ)
    (hc : c^2+s^2 = 1) (hδ : δ^2 = 1) (ht : t^2 = 1) (x : Space) :
    exteriorOrthogonal c (-δ*s) δ t (exteriorOrthogonal c s δ t x) = x := by
  rcases exterior_sign_cases δ hδ with rfl | rfl <;>
    rcases exterior_sign_cases t ht with rfl | rfl <;>
    ext i <;> fin_cases i <;> simp [exteriorOrthogonal] <;>
    first | linear_combination x 0*hc | linear_combination x 1*hc

private theorem exteriorOrthogonal_horizontal_sq (c s δ t : ℝ)
    (hc : c^2+s^2 = 1) (hδ : δ^2 = 1) (x : Space) :
    exteriorOrthogonal c s δ t x 0^2+exteriorOrthogonal c s δ t x 1^2 = x 0^2+x 1^2 := by
  rcases exterior_sign_cases δ hδ with rfl | rfl <;>
    simp [exteriorOrthogonal] <;> linear_combination (x 0^2+x 1^2)*hc

def exteriorOrthogonalEquiv (c s δ t : ℝ) (hc : c^2+s^2 = 1) (hδ : δ^2 = 1) (ht : t^2 = 1) :
    Space ≃ₗᵢ[ℝ] Space where
  toFun := exteriorOrthogonal c s δ t
  invFun := exteriorOrthogonal c (-δ*s) δ t
  left_inv := exteriorOrthogonal_inverse c s δ t hc hδ ht
  right_inv x := by
    have hS : c^2+(-δ*s)^2=1 := by rw [mul_pow,neg_pow,hδ]; simpa using hc
    have hE : -δ*(-δ*s)=s := by
      have hd : δ*δ=1 := by simpa only [pow_two] using hδ
      rw [show -δ*(-δ*s)=δ*δ*s by ring,hd,one_mul]
    simpa only [hE] using exteriorOrthogonal_inverse c (-δ*s) δ t hS hδ ht x
  map_add' x y := by ext i; fin_cases i <;> simp [exteriorOrthogonal,PiLp.add_apply] <;> ring
  map_smul' a x := by ext i; fin_cases i <;> simp [exteriorOrthogonal,PiLp.smul_apply] <;> ring
  norm_map' x := by
    have h := EuclideanSpace.real_norm_sq_eq (exteriorOrthogonal c s δ t x)
    have hx := EuclideanSpace.real_norm_sq_eq x
    rw [Fin.sum_univ_three, exteriorOrthogonal_horizontal_sq c s δ t hc hδ] at h
    rw [Fin.sum_univ_three] at hx
    rw [show exteriorOrthogonal c s δ t x 2 = t*x 2 from rfl,mul_pow,ht,one_mul,← hx] at h
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

theorem exteriorOrthogonal_radius (c s δ t : ℝ) (hc : c^2+s^2 = 1) (hδ : δ^2 = 1) (x : Space) :
    cylindricalRadius (exteriorOrthogonal c s δ t x) = cylindricalRadius x := by
  simp only [cylindricalRadius,exteriorOrthogonal_horizontal_sq c s δ t hc hδ]

private theorem exteriorOrthogonal_vorticity {q : ℝ → ℝ → ℝ} (ho : ∀ r z, q r (-z) = -q r z)
    (c s δ t : ℝ) (hc : c^2+s^2 = 1) (hδ : δ^2 = 1) (ht : t^2 = 1) (x : Space) :
    azimuthalVorticity q (exteriorOrthogonal c s δ t x) =
      (δ*t) • exteriorOrthogonal c s δ t (azimuthalVorticity q x) := by
  unfold azimuthalVorticity
  rw [exteriorOrthogonal_radius c s δ t hc hδ]
  rcases exterior_sign_cases δ hδ with rfl | rfl <;>
    rcases exterior_sign_cases t ht with rfl | rfl <;>
    ext i <;> fin_cases i <;> simp [exteriorOrthogonal,PiLp.smul_apply,ho,neg_div] <;> ring

private theorem exteriorOrthogonal_cross (c s δ t : ℝ)
    (hc : c^2+s^2 = 1) (hδ : δ^2 = 1) (ht : t^2 = 1) (x y : Space) :
    cartesianCross (exteriorOrthogonal c s δ t x) (exteriorOrthogonal c s δ t y) =
      (δ*t) • exteriorOrthogonal c s δ t (cartesianCross x y) := by
  rcases exterior_sign_cases δ hδ with rfl | rfl <;>
    rcases exterior_sign_cases t ht with rfl | rfl <;>
    ext i <;> fin_cases i <;> simp [exteriorOrthogonal,cartesianCross,crossProduct] <;>
    first | solve | ring | linear_combination (x 0*y 1-x 1*y 0)*hc | linear_combination (x 1*y 0-x 0*y 1)*hc

/-- Orthogonal horizontal transformations and equatorial reflection commute
with the reflected Biot–Savart cut. -/
theorem exterior_reflectedCut_orthogonal {q : ℝ → ℝ → ℝ} {B : Set Plane} (hB : MeasurableSet B)
    (hq : Continuous (azimuthalVorticity q)) (hsp : HasCompactSupport (azimuthalVorticity q))
    (ho : ∀ r z, q r (-z) = -q r z) (c s δ t : ℝ)
    (hc : c^2+s^2 = 1) (hδ : δ^2 = 1) (ht : t^2 = 1) (x : Space) :
    reflectedCutVelocity q B (exteriorOrthogonal c s δ t x) =
      exteriorOrthogonal c s δ t (reflectedCutVelocity q B x) := by
  let R := exteriorOrthogonalEquiv c s δ t hc hδ ht
  let L := R.toContinuousLinearEquiv.toContinuousLinearMap
  let S := reflectedCylindricalRing B
  let f := fun u => S.indicator (biotIntegrand (azimuthalVorticity q) u)
  have hm := exterior_reflectedCut_measurable hB
  have hS (y : Space) : R y ∈ S ↔ y ∈ S := by
    change (cylindricalRadius (exteriorOrthogonal c s δ t y),|t*y 2|) ∈ B ↔ (cylindricalRadius y,|y 2|) ∈ B
    rw [exteriorOrthogonal_radius c s δ t hc hδ,abs_mul,
      show |t| = 1 from (exterior_sign_cases t ht).elim (fun h => by simp [h]) (fun h => by simp [h]),one_mul]
  have hbi (y : Space) : biotIntegrand (azimuthalVorticity q) (R x) (R y) =
      R (biotIntegrand (azimuthalVorticity q) x y) := by
    have hqR : azimuthalVorticity q (R y) = (δ*t) • R (azimuthalVorticity q y) :=
      exteriorOrthogonal_vorticity ho c s δ t hc hδ ht y
    have hcr (a v : Space) : cartesianCross (R a) (R v) = (δ*t) • R (cartesianCross a v) :=
      exteriorOrthogonal_cross c s δ t hc hδ ht a v
    have hs : (δ*t)*(δ*t) = 1 := by
      rw [← pow_two,mul_pow,hδ,ht,mul_one]
    unfold biotIntegrand
    rw [← map_sub,R.norm_map,hqR,map_smul,← cartesianCrossCLM_apply,map_smul,ContinuousLinearMap.smul_apply,
      cartesianCrossCLM_apply,hcr,smul_smul]
    rw [smul_smul ((‖x-y‖^3)⁻¹*(δ*t)) (δ*t),mul_assoc,hs,mul_one]
  have he (y : Space) : f (R x) (R y) = L (f x y) := by
    by_cases hy : y ∈ S
    · simp only [f,indicator_of_mem hy,indicator_of_mem ((hS y).2 hy)]
      exact hbi y
    · simp only [f,indicator_of_notMem hy,indicator_of_notMem (fun h => hy ((hS y).1 h)),map_zero]
  have hh := R.measurePreserving.integral_comp R.toMeasurableEquiv.measurableEmbedding (f (R x))
  have hi := (biotIntegrand_integrable hq hsp x).indicator hm
  change (∫ y, f (R x) (R y)) = ∫ y, f (R x) y at hh
  have heq : (∫ y, f (R x) y) = L (∫ y, f x y) := by
    rw [← hh,← L.integral_comp_comm hi]
    exact integral_congr_ae (Eventually.of_forall he)
  change reflectedCutVelocity q B (R x) = L (reflectedCutVelocity q B x)
  unfold reflectedCutVelocity
  rw [← integral_indicator hm,← integral_indicator hm,map_smul]
  exact congrArg ((4*Real.pi)⁻¹ • ·) heq

private theorem reflected_meridionalRadius_eq (x : Space) :
    meridionalRadius (cylindricalRadius x,|x 2|) = ‖x‖ := by
  apply (sq_eq_sq₀ (show 0 ≤ meridionalRadius _ from norm_nonneg _) (norm_nonneg _)).mp
  rw [meridionalRadius_sq,sq_abs]
  simp [cylindricalRadius,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three,
    Real.sq_sqrt (by positivity : 0 ≤ x 0^2+x 1^2)]

set_option maxHeartbeats 350000 in
/-- The actual cut velocity is smooth throughout the ball separated from
the compact inducing region. -/
theorem exterior_reflectedCut_contDiffOn {q : ℝ → ℝ → ℝ} {B : Set Plane}
    (hB : IsCompact B) (hq : Continuous (azimuthalVorticity q)) (hsp : HasCompactSupport (azimuthalVorticity q))
    {ρ : ℝ} (hrad : ∀ y ∈ B, ρ ≤ meridionalRadius y) :
    ContDiffOn ℝ ∞ (reflectedCutVelocity q B) (Metric.ball 0 ρ) := by
  let S := reflectedCylindricalRing B
  let w := S.indicator (azimuthalVorticity q)
  have hS := isCompact_reflectedCylindricalRing hB
  have hwi : Integrable w volume := (hq.integrable_of_hasCompactSupport hsp).indicator hS.measurableSet
  have hradS (y : Space) (hy : y ∈ S) : ρ ≤ ‖y‖ :=
    (hrad (cylindricalRadius y,|y 2|) hy).trans_eq (reflected_meridionalRadius_eq y)
  obtain ⟨M,hM⟩ := hS.exists_bound_of_continuousOn continuous_id.continuousOn
  intro x hx
  have hx' : ‖x‖ < ρ := by simpa only [Metric.mem_ball,dist_zero_right] using hx
  let A := (‖x‖+ρ)/2
  let t := (ρ-A)/4
  have hA : 0 < A := by dsimp [A]; linarith [norm_nonneg x]
  have hAx : ‖x‖ < A := by dsimp [A]; linarith
  have ht : 0 < t := by dsimp [t,A]; linarith
  let χ : ContDiffBump (0:Space) := ⟨max (A+M) 0+1,max (A+M) 0+2,
    by positivity,by linarith⟩
  let g := fun z : Space => (χ z*(t^2)⁻¹) • schauderFarKernel (t⁻¹ • z)
  have hscl : ContDiff ℝ ∞ (fun z : Space => t⁻¹ • z) :=
    contDiff_id.const_smul _
  have hgc : ContDiff ℝ ∞ g :=
    (χ.contDiff.mul contDiff_const).smul (schauderFarKernel_contDiff.comp hscl)
  have hgs : HasCompactSupport g := by
    rw [hasCompactSupport_iff_eventuallyEq]
    filter_upwards [hasCompactSupport_iff_eventuallyEq.mp χ.hasCompactSupport] with z hz
    change (χ z*(t^2)⁻¹) • schauderFarKernel (t⁻¹ • z) = 0
    rw [show χ z = 0 from hz,zero_mul,zero_smul]
  have hconv : ContDiff ℝ ∞ (((4*Real.pi)⁻¹:ℝ) • (w ⋆[cartesianCrossCLM,volume] g)) := by
    change ContDiff ℝ ∞ (fun z => ((4*Real.pi)⁻¹:ℝ) • (w ⋆[cartesianCrossCLM,volume] g) z)
    exact (hgs.contDiff_convolution_right cartesianCrossCLM hwi.locallyIntegrable hgc).const_smul _
  have hEq : reflectedCutVelocity q B =ᶠ[𝓝 x] (((4*Real.pi)⁻¹:ℝ) • (w ⋆[cartesianCrossCLM,volume] g)) := by
    have hxA : x ∈ Metric.ball (0:Space) A := by simpa only [Metric.mem_ball,dist_zero_right] using hAx
    filter_upwards [Metric.isOpen_ball.mem_nhds hxA] with z hz
    have hzA : ‖z‖ < A := by simpa only [Metric.mem_ball,dist_zero_right] using hz
    unfold reflectedCutVelocity
    rw [← integral_indicator hS.measurableSet,Pi.smul_apply,convolution_def]
    apply congrArg ((4*Real.pi)⁻¹ • ·)
    apply integral_congr_ae
    exact Eventually.of_forall fun y => by
      by_cases hy : y ∈ S
      · have hb : ‖z-y‖ ≤ A+M := (norm_sub_le ..).trans (add_le_add hzA.le (hM y hy))
        have hl : ρ-A ≤ ‖z-y‖ := by nlinarith only [hradS y hy,hzA.le,norm_sub_norm_le y z,norm_sub_rev y z]
        have hfar : 2 < ‖t⁻¹ • (z-y)‖ := by
          rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ht),← div_eq_inv_mul]
          apply (lt_div_iff₀ ht).mpr
          dsimp [t] at *
          linarith
        have hg : g (z-y) = newtonGradientKernel (z-y) := by
          unfold g
          have hχ : χ (z-y) = 1 := χ.one_of_mem_closedBall (by
            rw [Metric.mem_closedBall,dist_zero_right]
            exact hb.trans ((le_max_left ..).trans (le_add_of_nonneg_right zero_le_one)))
          rw [hχ,one_mul,(schauderFarKernel_eventuallyEq hfar).eq_of_nhds,
            newtonGradientKernel_homogeneous (inv_pos.mpr ht),smul_smul,inv_pow,inv_inv,
            inv_mul_cancel₀ (pow_ne_zero 2 ht.ne'),one_smul]
        change S.indicator _ y = cartesianCrossCLM (w y) (g (z-y))
        rw [indicator_of_mem hy,hg,show w y = azimuthalVorticity q y from indicator_of_mem hy _]
        exact ((cartesianCrossCLM (azimuthalVorticity q y)).map_smul _ _).symm
      · change S.indicator _ y = cartesianCrossCLM (w y) (g (z-y))
        rw [indicator_of_notMem hy,show w y = 0 from indicator_of_notMem hy _,map_zero,zero_apply]
  exact (hconv.contDiffAt.congr_of_eventuallyEq hEq).contDiffWithinAt

end
end EulerBlowup
