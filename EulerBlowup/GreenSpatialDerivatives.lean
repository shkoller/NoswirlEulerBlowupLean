import EulerBlowup.GreenPairFlux
import EulerBlowup.RingAxialComponent
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! The spatial derivative of the meridional Green function and its velocity kernels. -/
namespace EulerBlowup
open Set Filter MeasureTheory MeasureTheory.Measure
open scoped Topology NNReal ENNReal
noncomputable section
local notation "Plane" => ℝ × ℝ

/-- The radial velocity kernel for the nonnegative upper vorticity density. -/
def radialPairKernel (b : Bool) (x y : Plane) (θ : ℝ) : ℝ :=
  let D := verticalPairDenominator b x y θ
  y.1 * Real.cos θ * ((if b then -y.2 else y.2)-x.2) * (D*Real.sqrt D)⁻¹

/-- The reflected velocity produced by one unit of upper label measure. -/
def greenVelocityPair (x y : Plane) : Plane :=
  ((4*Real.pi)⁻¹ * ∫ θ, radialPairKernel false x y θ-radialPairKernel true x y θ ∂verticalPairAngleMeasure,
   (4*Real.pi)⁻¹ * ∫ θ, verticalPairKernel false x y θ-verticalPairKernel true x y θ ∂verticalPairAngleMeasure)

/-- The derivative in the observing meridional coordinates. -/
def greenSpatialD (x y : Plane) : Plane →L[ℝ] ℝ :=
  (-(x.1*(greenVelocityPair x y).2)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
    (x.1*(greenVelocityPair x y).1) • ContinuousLinearMap.snd ℝ ℝ ℝ

@[simp] theorem greenSpatialD_apply (x y v : Plane) :
    greenSpatialD x y v =
      -(x.1*(greenVelocityPair x y).2)*v.1 + (x.1*(greenVelocityPair x y).1)*v.2 := by
  simp [greenSpatialD,smul_eq_mul]

private theorem greenSpatial_denominator_pos (b : Bool) {x y : Plane}
    (hx : 0 < x.1 ∧ 0 < x.2) (hy : 0 < y.1 ∧ 0 < y.2) (hne : x ≠ y) (θ : ℝ) :
    0 < verticalPairDenominator b x y θ := by
  have h := (sq_pos_of_pos (meridionalRadius_pos (sub_ne_zero.mpr hne))).trans_le
    (greenDenominator_ge_distance_sq hx.1.le hx.2.le hy.1.le hy.2.le θ (τ := 0) le_rfl)
  simp only [greenDenominator,mul_zero,zero_mul,add_zero] at h
  cases b
  · exact h
  · rw [verticalPairDenominator_reflected]
    exact h.trans_le (le_add_of_nonneg_right (by positivity [hx.2,hy.2]))

private def greenDenomHalfD (b : Bool) (x y : Plane) (θ : ℝ) : Plane →L[ℝ] ℝ :=
  (x.1-y.1*Real.cos θ) • ContinuousLinearMap.fst ℝ ℝ ℝ +
    (x.2-(if b then -y.2 else y.2)) • ContinuousLinearMap.snd ℝ ℝ ℝ

private theorem greenDenom_hasFDerivAt (b : Bool) (x y : Plane) (θ : ℝ) :
    HasFDerivAt (fun w => verticalPairDenominator b w y θ) ((2:ℝ) • greenDenomHalfD b x y θ) x := by
  let R := (ContinuousLinearMap.fst ℝ ℝ ℝ)
  let Z := (ContinuousLinearMap.snd ℝ ℝ ℝ)
  let q := if b then -y.2 else y.2
  have hf := (((R.hasFDerivAt (x := x)).sub_const y.1).pow 2).add
    ((R.hasFDerivAt (x := x)).const_mul (2*y.1*(1-Real.cos θ)))
  have hz := (((Z.hasFDerivAt (x := x)).sub_const q).pow 2)
  convert hf.add hz using 1
  · ext w
    simp [R,Z,q,verticalPairDenominator,verticalPairHorizontal]
    ring
  · apply ContinuousLinearMap.ext
    intro v
    simp [R,Z,q,greenDenomHalfD,smul_eq_mul]
    ring

private theorem greenAngularDensity_hasFDerivAt {x y : Plane} (b : Bool) (θ : ℝ)
    (hpos : 0 < verticalPairDenominator b x y θ) :
    HasFDerivAt
      (fun w : Plane => w.1*(Real.cos θ*(verticalPairDenominator b w y θ)^(-(1/2:ℝ))))
      ((Real.cos θ * (verticalPairDenominator b x y θ)^(-(1/2:ℝ))) • ContinuousLinearMap.fst ℝ ℝ ℝ -
        (x.1 * Real.cos θ * (verticalPairDenominator b x y θ)^(-(3/2:ℝ))) • greenDenomHalfD b x y θ) x := by
  have hd := (greenDenom_hasFDerivAt b x y θ).rpow_const (p := -(1/2:ℝ)) (Or.inl hpos.ne')
  convert ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := x)).mul (hd.const_mul (Real.cos θ)) using 1
  apply ContinuousLinearMap.ext
  intro v
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.coe_fst',smul_eq_mul, show (-(1/2:ℝ))-1 = -(3/2) by norm_num]
  ring

private theorem greenAngularIntegral_hasFDerivAt (b : Bool) {x y : Plane}
    (hx : 0 < x.1 ∧ 0 < x.2) (hy : 0 < y.1 ∧ 0 < y.2) (hne : x ≠ y) :
    HasFDerivAt
      (fun w : Plane => ∫ θ in (0:ℝ)..Real.pi, w.1*(Real.cos θ*(verticalPairDenominator b w y θ)^(-(1/2:ℝ))))
      (∫ θ in (0:ℝ)..Real.pi,
        (Real.cos θ * (verticalPairDenominator b x y θ)^(-(1/2:ℝ))) • ContinuousLinearMap.fst ℝ ℝ ℝ -
         (x.1 * Real.cos θ * (verticalPairDenominator b x y θ)^(-(3/2:ℝ))) • greenDenomHalfD b x y θ) x := by
  let O : Set Plane := (Ioi (0:ℝ) ×ˢ Ioi (0:ℝ)) ∩ ({y}ᶜ)
  have hO : IsOpen O := (isOpen_Ioi.prod isOpen_Ioi).inter isClosed_singleton.isOpen_compl
  have hOx : O ∈ 𝓝 x := hO.mem_nhds ⟨hx,hne⟩
  obtain ⟨ε,hε,hs⟩ := Metric.mem_nhds_iff.mp hOx
  let K := Metric.closedBall x (ε/2)
  let U := Metric.ball x (ε/2)
  let S := Icc (0:ℝ) Real.pi
  let μ := (volume : Measure ℝ).restrict S
  let D (w : Plane) (θ : ℝ) := verticalPairDenominator b w y θ
  let F (w : Plane) (θ : ℝ) := w.1*(Real.cos θ*(D w θ)^(-(1/2:ℝ)))
  let F' (w : Plane) (θ : ℝ) :=
    (Real.cos θ*(D w θ)^(-(1/2:ℝ))) • ContinuousLinearMap.fst ℝ ℝ ℝ -
      (w.1*Real.cos θ*(D w θ)^(-(3/2:ℝ))) • greenDenomHalfD b w y θ
  have hK : IsCompact K := isCompact_closedBall _ _
  have hS : IsCompact S := isCompact_Icc
  have hxK : x ∈ K := Metric.mem_closedBall_self (by positivity)
  have hU : U ∈ 𝓝 x := Metric.ball_mem_nhds _ (by positivity)
  have hUK : U ⊆ K := Metric.ball_subset_closedBall
  have hKO : K ⊆ O := (Metric.closedBall_subset_ball (half_lt_self hε)).trans hs
  have hDp (w : Plane) (hw : w ∈ K) (θ : ℝ) : 0 < D w θ :=
    greenSpatial_denominator_pos b (hKO hw).1 hy (hKO hw).2 θ
  have hDc : Continuous (fun p : Plane × ℝ => D p.1 p.2) := by
    unfold D verticalPairDenominator verticalPairHorizontal
    fun_prop
  have hpow (a : ℝ) : ContinuousOn (fun p : Plane × ℝ => (D p.1 p.2)^a) (K ×ˢ S) :=
    hDc.continuousOn.rpow_const (fun p hp => Or.inl (hDp p.1 hp.1 p.2).ne')
  have hcos : Continuous (fun p : Plane × ℝ => Real.cos p.2) := Real.continuous_cos.comp continuous_snd
  have hLc : Continuous (fun p : Plane × ℝ => greenDenomHalfD b p.1 y p.2) := by
    unfold greenDenomHalfD
    fun_prop
  have hFc : ContinuousOn (fun p : Plane × ℝ => F p.1 p.2) (K ×ˢ S) :=
    continuous_fst.fst.continuousOn.mul (hcos.continuousOn.mul (hpow _))
  have hF'c : ContinuousOn (fun p : Plane × ℝ => F' p.1 p.2) (K ×ˢ S) :=
    ((hcos.continuousOn.mul (hpow _)).smul continuousOn_const).sub
      (((continuous_fst.fst.mul hcos).continuousOn.mul (hpow _)).smul hLc.continuousOn)
  have hsec (w : Plane) (hw : w ∈ K) : ContinuousOn (F w) S := by
    apply hFc.comp (f := fun θ => (w,θ)) (continuous_const.prodMk continuous_id).continuousOn
    exact fun _ hθ => ⟨hw,hθ⟩
  obtain ⟨M,hM⟩ := (hK.prod hS).exists_bound_of_continuousOn hF'c
  letI : IsFiniteMeasure μ := ⟨by rw [Measure.restrict_apply_univ]; exact hS.measure_lt_top⟩
  have hae : ∀ᵐ θ ∂μ, θ ∈ S := ae_restrict_mem hS.measurableSet
  have hFx : ContinuousOn (F' x) S := by
    apply hF'c.comp (f := fun θ => (x,θ)) (continuous_const.prodMk continuous_id).continuousOn
    exact fun _ hθ => ⟨hxK,hθ⟩
  have hm : AEStronglyMeasurable (F' x) μ := hFx.aestronglyMeasurable hS.measurableSet
  have h := hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := μ) (s := U)
    (F := F) (F' := F') (bound := fun _ => M) hU
    (Filter.Eventually.mono hU (fun _ hw => (hsec _ (hUK hw)).aestronglyMeasurable hS.measurableSet))
    ((hsec x hxK).integrableOn_compact hS) hm
    (hae.mono (fun θ hθ w hw => hM (w,θ) ⟨hUK hw,hθ⟩)) (integrable_const M)
    (.of_forall (fun θ w hw => greenAngularDensity_hasFDerivAt b θ (hDp w (hUK hw) θ)))
  simpa only [F,F',D,μ,S,intervalIntegral.integral_of_le Real.pi_pos.le,integral_Icc_eq_integral_Ioc] using h

private theorem continuous_greenSpatial_denominator (b : Bool) (x y : Plane) :
    Continuous (verticalPairDenominator b x y) := by
  unfold verticalPairDenominator verticalPairHorizontal
  fun_prop

private theorem continuous_spatial_kernels (b : Bool) {x y : Plane}
    (hx : 0 < x.1 ∧ 0 < x.2) (hy : 0 < y.1 ∧ 0 < y.2) (hne : x ≠ y) :
    Continuous (radialPairKernel b x y) ∧ Continuous (verticalPairKernel b x y) := by
  have hD := continuous_greenSpatial_denominator b x y
  have hweight : Continuous (fun θ => (verticalPairDenominator b x y θ *
      Real.sqrt (verticalPairDenominator b x y θ))⁻¹) :=
    (hD.mul hD.sqrt).inv₀ (fun θ => (mul_pos (greenSpatial_denominator_pos b hx hy hne θ)
      (Real.sqrt_pos.mpr (greenSpatial_denominator_pos b hx hy hne θ))).ne')
  constructor
  · unfold radialPairKernel
    apply Continuous.mul _ hweight
    fun_prop
  · unfold verticalPairKernel verticalPairNumerator
    apply Continuous.mul _ hweight
    fun_prop

private theorem greenSpatial_half_to_full {f : ℝ → ℝ} (hf : Continuous f)
    (hreflect : ∀ θ, f (2*Real.pi-θ) = f θ) :
    (∫ θ in (0:ℝ)..(2*Real.pi), f θ) = 2 * ∫ θ in (0:ℝ)..Real.pi, f θ := by
  have h := intervalIntegral.integral_comp_sub_left (a := Real.pi) (b := 2*Real.pi) f (2*Real.pi)
  simp_rw [hreflect,sub_self,show 2*Real.pi-Real.pi = Real.pi by ring] at h
  rw [← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable 0 Real.pi)
    (hf.intervalIntegrable Real.pi (2*Real.pi)),h]
  ring

private theorem greenSpatial_kernel_integral_full (b : Bool) {x y : Plane}
    (hx : 0 < x.1 ∧ 0 < x.2) (hy : 0 < y.1 ∧ 0 < y.2) (hne : x ≠ y) :
    ((∫ θ, radialPairKernel b x y θ ∂verticalPairAngleMeasure) =
      2*(∫ θ in (0:ℝ)..Real.pi, radialPairKernel b x y θ)) ∧
    ((∫ θ, verticalPairKernel b x y θ ∂verticalPairAngleMeasure) =
      2*(∫ θ in (0:ℝ)..Real.pi, verticalPairKernel b x y θ)) := by
  obtain ⟨hr,hz⟩ := continuous_spatial_kernels b hx hy hne
  simp only [verticalPairAngleMeasure, ← intervalIntegral.integral_of_le (show 0 ≤ 2*Real.pi by positivity)]
  constructor
  · exact greenSpatial_half_to_full hr (fun θ => by
      simp [radialPairKernel,verticalPairDenominator,verticalPairHorizontal,
        Real.cos_sub,Real.cos_two_pi,Real.sin_two_pi])
  · exact greenSpatial_half_to_full hz (fun θ => by
      simp [verticalPairKernel,verticalPairNumerator,verticalPairDenominator,verticalPairHorizontal,
        Real.cos_sub,Real.cos_two_pi,Real.sin_two_pi])

private theorem greenAngularIntegral_derivative_eval (b : Bool) {x y : Plane}
    (hx : 0 < x.1 ∧ 0 < x.2) (hy : 0 < y.1 ∧ 0 < y.2) (hne : x ≠ y) (v : Plane) :
    let D := verticalPairDenominator b x y
    y.1*((∫ θ in (0:ℝ)..Real.pi,
      (Real.cos θ * (D θ)^(-(1/2:ℝ))) • ContinuousLinearMap.fst ℝ ℝ ℝ -
        (x.1 * Real.cos θ * (D θ)^(-(3/2:ℝ))) • greenDenomHalfD b x y θ) v) =
      -(x.1*(∫ θ in (0:ℝ)..Real.pi, verticalPairKernel b x y θ))*v.1 +
        (x.1*(∫ θ in (0:ℝ)..Real.pi, radialPairKernel b x y θ))*v.2 := by
  let D := verticalPairDenominator b x y
  let q := if b then -y.2 else y.2
  let J := fun θ => Real.sin θ*(D θ)^(-(1/2:ℝ))
  let J' := fun θ => (Real.cos θ*D θ-x.1*y.1*Real.sin θ^2)*(D θ)^(-(3/2:ℝ))
  let F' := fun θ => (Real.cos θ*(D θ)^(-(1/2:ℝ))) • ContinuousLinearMap.fst ℝ ℝ ℝ -
    (x.1*Real.cos θ*(D θ)^(-(3/2:ℝ))) • greenDenomHalfD b x y θ
  have hD (θ : ℝ) : 0 < D θ := greenSpatial_denominator_pos b hx hy hne θ
  have hDc : Continuous D := continuous_greenSpatial_denominator b x y
  have hpow (p : ℝ) : Continuous (fun θ => (D θ)^p) :=
    hDc.rpow_const (fun θ => Or.inl (hD θ).ne')
  have hpowEq (θ : ℝ) : (D θ)^(-(1/2:ℝ)) = D θ*(D θ)^(-(3/2:ℝ)) := by
    nth_rw 2 [← Real.rpow_one (D θ)]
    rw [← Real.rpow_add (hD θ)]
    norm_num
  have hDθ (θ : ℝ) : HasDerivAt D (2*x.1*y.1*Real.sin θ) θ := by
    have h := ((((Real.hasDerivAt_cos θ).const_sub 1).const_mul (2*x.1*y.1)).const_add
      ((x.1-y.1)^2)).add_const ((x.2-q)^2)
    convert h using 1
    ring
  have hdj (θ : ℝ) : HasDerivAt J (J' θ) θ := by
    have hp := (hDθ θ).rpow_const (p := -(1/2:ℝ)) (Or.inl (hD θ).ne')
    convert (Real.hasDerivAt_sin θ).mul hp using 1
    simp only [J',show (-(1/2:ℝ))-1 = -(3/2) by norm_num,hpowEq θ]
    ring
  have hJ' : Continuous J' :=
    ((Real.continuous_cos.mul hDc).sub (continuous_const.mul (Real.continuous_sin.pow 2))).mul (hpow _)
  have hJint : (∫ θ in (0:ℝ)..Real.pi, J' θ) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hdj θ) (hJ'.intervalIntegrable _ _)]
    simp [J]
  have hclm : Continuous (fun θ => greenDenomHalfD b x y θ) := by unfold greenDenomHalfD; fun_prop
  have hFc : Continuous F' :=
    ((Real.continuous_cos.mul (hpow _)).smul continuous_const).sub
      (((continuous_const.mul Real.continuous_cos).mul (hpow _)).smul hclm)
  obtain ⟨hr,hz⟩ := continuous_spatial_kernels b hx hy hne
  have hpoint (θ : ℝ) : y.1 * F' θ v =
      (-(x.1*verticalPairKernel b x y θ))*v.1 + (x.1*radialPairKernel b x y θ)*v.2 +
        y.1 * J' θ * v.1 := by
    simp only [F',greenDenomHalfD,ContinuousLinearMap.sub_apply,ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      smul_eq_mul,radialPairKernel,verticalPairKernel,verticalPairNumerator,J']
    rw [verticalPair_weight_eq_rpow (hD θ).le, hpowEq θ]
    let W := (D θ)^(-(3/2:ℝ))
    change y.1 * (Real.cos θ*(D θ*W)*v.1 -
      (x.1*Real.cos θ*W)*((x.1-y.1*Real.cos θ)*v.1+(x.2-q)*v.2)) =
      -(x.1*(y.1*(x.1*Real.cos θ-y.1)*W))*v.1 +
        (x.1*(y.1*Real.cos θ*(q-x.2)*W))*v.2 +
        y.1*((Real.cos θ*D θ-x.1*y.1*Real.sin θ^2)*W)*v.1
    linear_combination x.1*y.1^2*W*v.1*Real.sin_sq_add_cos_sq θ
  let L := (ContinuousLinearMap.apply ℝ ℝ v)
  have hI := (hFc.intervalIntegrable (μ := volume) 0 Real.pi)
  have hint : (∫ θ in (0:ℝ)..Real.pi, F' θ) v = ∫ θ in (0:ℝ)..Real.pi, F' θ v := by
    change L (∫ θ in (0:ℝ)..Real.pi, F' θ) = _
    exact (L.intervalIntegral_comp_comm hI).symm
  change y.1*((∫ θ in (0:ℝ)..Real.pi, F' θ) v) = _
  rw [hint,← intervalIntegral.integral_const_mul]
  simp_rw [hpoint]
  have hi₁ : IntervalIntegrable (fun θ => -(x.1*verticalPairKernel b x y θ)*v.1) volume 0 Real.pi :=
    ((continuous_const.mul hz).neg.mul continuous_const).intervalIntegrable _ _
  have hi₂ : IntervalIntegrable (fun θ => (x.1*radialPairKernel b x y θ)*v.2) volume 0 Real.pi :=
    ((continuous_const.mul hr).mul continuous_const).intervalIntegrable _ _
  have hi₃ : IntervalIntegrable (fun θ => y.1*J' θ*v.1) volume 0 Real.pi :=
    ((continuous_const.mul hJ').mul continuous_const).intervalIntegrable _ _
  rw [intervalIntegral.integral_add (hi₁.add hi₂) hi₃, intervalIntegral.integral_add hi₁ hi₂]
  simp [intervalIntegral.integral_mul_const,intervalIntegral.integral_const_mul,intervalIntegral.integral_neg,hJint]

/-- Off the diagonal, the Green derivative is the rotated reflected
Biot–Savart velocity kernel multiplied by the observing radius. -/
theorem meridionalGreen_hasFDerivAt_spatial {x y : Plane}
    (hx : 0 < x.1 ∧ 0 < x.2) (hy : 0 < y.1 ∧ 0 < y.2) (hne : x ≠ y) :
    HasFDerivAt (fun w : Plane => meridionalGreen w y) (greenSpatialD x y) x := by
  have h := ((greenAngularIntegral_hasFDerivAt false hx hy hne).sub
    (greenAngularIntegral_hasFDerivAt true hx hy hne)).const_mul (y.1/(2*Real.pi))
  convert h using 1
  · funext w
    simp only [meridionalGreen,intervalIntegral.integral_const_mul,Pi.sub_apply]
    ring
  · apply ContinuousLinearMap.ext
    intro v
    have h₀ := greenAngularIntegral_derivative_eval false hx hy hne v
    have h₁ := greenAngularIntegral_derivative_eval true hx hy hne v
    have k₀ := greenSpatial_kernel_integral_full false hx hy hne
    have k₁ := greenSpatial_kernel_integral_full true hx hy hne
    obtain ⟨hr₀,hz₀⟩ := continuous_spatial_kernels false hx hy hne
    obtain ⟨hr₁,hz₁⟩ := continuous_spatial_kernels true hx hy hne
    simp only [greenSpatialD_apply,greenVelocityPair,ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.sub_apply,smul_eq_mul]
    rw [integral_sub (μ := verticalPairAngleMeasure) (hr₀.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      (hr₁.integrableOn_Icc.mono_set Ioc_subset_Icc_self),
      integral_sub (μ := verticalPairAngleMeasure) (hz₀.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
        (hz₁.integrableOn_Icc.mono_set Ioc_subset_Icc_self)]
    rw [k₀.1,k₀.2,k₁.1,k₁.2]
    dsimp only at h₀ h₁
    rw [show y.1/(2*Real.pi) = (2*Real.pi)⁻¹*y.1 by ring,
      mul_assoc ((2*Real.pi)⁻¹) y.1, mul_sub y.1, h₀,h₁]
    field_simp
    ring

/-- Along any meridional direction the derivative is the scalar product
with the spatial Green gradient. -/
theorem meridionalGreen_hasDerivAt_spatial {x y : Plane}
    (hx : 0 < x.1 ∧ 0 < x.2) (hy : 0 < y.1 ∧ 0 < y.2) (hne : x ≠ y) (v : Plane) :
    HasDerivAt (fun t : ℝ => meridionalGreen (x+t • v) y)
      (-(x.1*(greenVelocityPair x y).2)*v.1 + (x.1*(greenVelocityPair x y).1)*v.2) 0 := by
  have h := ((hasDerivAt_id (0:ℝ)).smul_const v).const_add x
  have h₁ : HasDerivAt (fun t : ℝ => x+t • v) v 0 := by simpa using h
  have hx0 : x + (0:ℝ) • v = x := by simp
  have hF : HasFDerivAt (fun w : Plane => meridionalGreen w y) (greenSpatialD x y)
      (x + (0:ℝ) • v) := hx0.symm ▸ meridionalGreen_hasFDerivAt_spatial hx hy hne
  simpa only [Function.comp_apply, greenSpatialD_apply] using hF.comp_hasDerivAt 0 h₁

private theorem norm_radialPairKernel_le (b : Bool) {x y : Plane} (hy : 0 ≤ y.1)
    (hzx : 0 ≤ x.2) (hzy : 0 ≤ y.2) (θ : ℝ)
    (hd : 0 < verticalPairDenominator false x y θ) (hx : 0 ≤ x.1) :
    ‖radialPairKernel b x y θ‖ ≤ y.1*(verticalPairDenominator false x y θ)⁻¹ := by
  let D := verticalPairDenominator b x y θ
  let d := verticalPairDenominator false x y θ
  let q := if b then -y.2 else y.2
  have hle : d ≤ D := by
    cases b
    · exact le_rfl
    · change d ≤ verticalPairDenominator true x y θ
      rw [verticalPairDenominator_reflected]
      exact le_add_of_nonneg_right (by positivity)
  have hD : 0 < D := hd.trans_le hle
  have hroot : |q-x.2| ≤ Real.sqrt D := by
    rw [← Real.sqrt_sq_eq_abs]
    apply Real.sqrt_le_sqrt
    have hh := verticalPairHorizontal_nonneg hx hy θ
    change (q-x.2)^2 ≤ verticalPairHorizontal x y θ + (x.2-q)^2
    nlinarith only [hh]
  have hi : 0 ≤ (D*Real.sqrt D)⁻¹ := by positivity
  change ‖y.1*Real.cos θ*(q-x.2)*(D*Real.sqrt D)⁻¹‖ ≤ y.1*d⁻¹
  simp only [Real.norm_eq_abs,abs_mul,abs_of_nonneg hy,abs_of_nonneg hi]
  calc
    _ ≤ (y.1*1*Real.sqrt D)*(D*Real.sqrt D)⁻¹ :=
      mul_le_mul_of_nonneg_right (mul_le_mul
        (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one θ) hy) hroot
        (abs_nonneg _) (mul_nonneg hy zero_le_one)) hi
    _ = y.1*D⁻¹ := by field_simp [(Real.sqrt_pos.mpr hD).ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left (inv_anti₀ hd hle) hy

/-- A uniform positive radial floor and off-diagonal separation bound the
spatial differential in operator norm. -/
theorem norm_greenSpatialD_le {x y : Plane} {a e : ℝ} (he : 0 < e) (ha : 0 < a)
    (hr : e ≤ x.1) (hr' : e ≤ y.1) (hz : 0 < x.2) (hz' : 0 < y.2)
    (hne : x ≠ y) (hd : a^2 ≤ (x.1-y.1)^2+(x.2-y.2)^2) :
    ‖greenSpatialD x y‖ ≤ Real.pi*x.1*y.1/(e*a) := by
  have hx := (he.trans_le hr)
  have hy := (he.trans_le hr')
  obtain ⟨hi,hbound⟩ := verticalPair_inverseDenominator_angle_bound ha he hr hr' hd
  let d := fun θ => (verticalPairDenominator false x y θ)⁻¹
  have hpoint (θ : ℝ) :
      ‖radialPairKernel false x y θ-radialPairKernel true x y θ‖ ≤ 2*y.1*‖d θ‖ ∧
      ‖verticalPairKernel false x y θ-verticalPairKernel true x y θ‖ ≤ 2*y.1*‖d θ‖ := by
    have hD := greenSpatial_denominator_pos false ⟨hx,hz⟩ ⟨hy,hz'⟩ hne θ
    have hdn : 0 ≤ d θ := inv_nonneg.mpr hD.le
    rw [Real.norm_of_nonneg hdn]
    refine ⟨(norm_sub_le ..).trans ?_,(norm_sub_le ..).trans ?_⟩
    · have h := add_le_add (norm_radialPairKernel_le false hy.le hz.le hz'.le θ hD hx.le)
        (norm_radialPairKernel_le true hy.le hz.le hz'.le θ hD hx.le)
      convert h using 1
      ring
    · have h := add_le_add (norm_verticalPairKernel_le false hy.le hz.le hz'.le θ hD)
        (norm_verticalPairKernel_le true hy.le hz.le hz'.le θ hD)
      convert h using 1
      ring
  obtain ⟨hr₀,hz₀⟩ := continuous_spatial_kernels false ⟨hx,hz⟩ ⟨hy,hz'⟩ hne
  obtain ⟨hr₁,hz₁⟩ := continuous_spatial_kernels true ⟨hx,hz⟩ ⟨hy,hz'⟩ hne
  have hcomp {f : ℝ → ℝ} (hf : Continuous f) (h : ∀ θ, ‖f θ‖ ≤ 2*y.1*‖d θ‖) :
      ‖(4*Real.pi)⁻¹*(∫ θ, f θ ∂verticalPairAngleMeasure)‖ ≤ y.1/(a*(2*e/Real.pi)) := by
    have hiF : Integrable f verticalPairAngleMeasure := hf.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have h := (norm_integral_le_integral_norm f).trans
      (integral_mono_ae hiF.norm (hi.norm.const_mul (2*y.1)) (Eventually.of_forall h))
    rw [integral_const_mul] at h
    have hh := h.trans (mul_le_mul_of_nonneg_left hbound (show 0 ≤ 2*y.1 by positivity))
    rw [norm_mul,Real.norm_of_nonneg (show 0 ≤ (4*Real.pi)⁻¹ by positivity)]
    exact (mul_le_mul_of_nonneg_left hh (by positivity)).trans_eq (by field_simp; ring)
  have hyR := hcomp (hr₀.sub hr₁) (fun θ => (hpoint θ).1)
  have hyZ := hcomp (hz₀.sub hz₁) (fun θ => (hpoint θ).2)
  have hnorm (v : Plane) : ‖greenSpatialD x y v‖ ≤ (Real.pi*x.1*y.1/(e*a))*‖v‖ := by
    have h1 : |v.1| ≤ ‖v‖ := by rw [Prod.norm_def,← Real.norm_eq_abs]; exact le_max_left _ _
    have h2 : |v.2| ≤ ‖v‖ := by rw [Prod.norm_def,← Real.norm_eq_abs]; exact le_max_right _ _
    have hR : ‖(greenVelocityPair x y).1‖ ≤ y.1/(a*(2*e/Real.pi)) := hyR
    have hZ : ‖(greenVelocityPair x y).2‖ ≤ y.1/(a*(2*e/Real.pi)) := hyZ
    rw [greenSpatialD_apply]
    calc
      _ ≤ ‖-(x.1*(greenVelocityPair x y).2)*v.1‖ + ‖(x.1*(greenVelocityPair x y).1)*v.2‖ :=
        norm_add_le _ _
      _ ≤ (x.1*(y.1/(a*(2*e/Real.pi))))*‖v‖ + (x.1*(y.1/(a*(2*e/Real.pi))))*‖v‖ := by
        simp only [norm_mul,norm_neg,Real.norm_of_nonneg hx.le]
        exact add_le_add
          (mul_le_mul (mul_le_mul_of_nonneg_left hZ hx.le) h1 (norm_nonneg _) (by positivity))
          (mul_le_mul (mul_le_mul_of_nonneg_left hR hx.le) h2 (norm_nonneg _) (by positivity))
      _ = _ := by field_simp; ring
  exact ContinuousLinearMap.opNorm_le_bound _ (by positivity) hnorm

private theorem measurable_greenVelocityPair :
    Measurable (fun p : Plane × Plane => greenVelocityPair p.1 p.2) := by
  have hr (b : Bool) : Measurable (fun p : (Plane × Plane) × ℝ =>
      radialPairKernel b p.1.1 p.1.2 p.2) := by
    cases b <;> simp [radialPairKernel,verticalPairDenominator,verticalPairHorizontal] <;> fun_prop
  have hv (b : Bool) : Measurable (fun p : (Plane × Plane) × ℝ =>
      verticalPairKernel b p.1.1 p.1.2 p.2) := by
    cases b <;> simp [verticalPairKernel,verticalPairNumerator,verticalPairDenominator,verticalPairHorizontal] <;> fun_prop
  exact (((hr false).sub (hr true)).stronglyMeasurable.integral_prod_right'.measurable.const_mul _).prodMk
    (((hv false).sub (hv true)).stronglyMeasurable.integral_prod_right'.measurable.const_mul _)

theorem measurable_greenSpatialD : Measurable (fun p : Plane × Plane => greenSpatialD p.1 p.2) := by
  exact ((measurable_fst.fst.mul measurable_greenVelocityPair.snd).neg.smul measurable_const).add
    ((measurable_fst.fst.mul measurable_greenVelocityPair.fst).smul measurable_const)

/-- Bounded planar label density and inverse Lipschitz separation make the
two-label spatial differential absolutely integrable. -/
theorem integrable_greenSpatialD_transport {μ : Measure Plane} [IsFiniteMeasure μ]
    {M : ℝ≥0} (hμ : μ ≤ (M : ℝ≥0∞) • volume) {A : Set Plane}
    (hA : ∀ᵐ Y ∂μ, Y ∈ A) {φ : Plane → Plane} (hφ : Measurable φ) {c e R : ℝ}
    (hc : 0 < c) (he : 0 < e) (hpos : ∀ Y ∈ A, e ≤ (φ Y).1 ∧ 0 < (φ Y).2)
    (hR : ∀ Y ∈ A, (φ Y).1 ≤ R)
    (hsep : ∀ Y ∈ A, ∀ Y' ∈ A, c*‖Y-Y'‖ ≤ ‖φ Y-φ Y'‖) :
    Integrable (fun p : Plane × Plane => greenSpatialD (φ p.1) (φ p.2)) (μ.prod μ) := by
  apply ((integrable_inverseLabelDistance hμ).const_mul (Real.pi*R^2/(e*c))).mono'
    (measurable_greenSpatialD.comp ((hφ.comp measurable_fst).prodMk (hφ.comp measurable_snd))).aestronglyMeasurable
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hA,Measure.quasiMeasurePreserving_snd.ae hA,ae_label_pair_ne hμ]
    with p hp hq hneq
  let x := φ p.1
  let y := φ p.2
  let a := c*‖p.1-p.2‖
  have ha : 0 < a := mul_pos hc (norm_pos_iff.mpr (sub_ne_zero.mpr hneq))
  have hs := hsep p.1 hp p.2 hq
  have hxy : x ≠ y := by
    intro hn
    have hn' : φ p.1 = φ p.2 := hn
    rw [hn',sub_self,norm_zero] at hs
    exact ha.not_ge hs
  obtain ⟨hr,hz⟩ := hpos p.1 hp
  obtain ⟨hr',hz'⟩ := hpos p.2 hq
  have hsq : a^2 ≤ (x.1-y.1)^2+(x.2-y.2)^2 :=
    (pow_le_pow_left₀ ha.le hs 2).trans (norm_plane_sq_le (x-y))
  have hprod : x.1*y.1 ≤ R^2 := by
    rw [pow_two]
    exact mul_le_mul (hR p.1 hp) (hR p.2 hq) (he.le.trans hr') ((he.le.trans hr).trans (hR p.1 hp))
  calc
    _ ≤ Real.pi*x.1*y.1/(e*a) := norm_greenSpatialD_le he ha hr hr' hz hz' hxy hsq
    _ ≤ Real.pi*R^2/(e*a) := div_le_div_of_nonneg_right
      (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hprod Real.pi_pos.le) (by positivity)
    _ = _ := by dsimp [a]; field_simp [he.ne', hc.ne', (norm_pos_iff.mpr (sub_ne_zero.mpr hneq)).ne']

private theorem deriv_dilate_eq_greenSpatialD {x y : Plane}
    (hx : 0 < x.1 ∧ 0 < x.2) (hy : 0 < y.1 ∧ 0 < y.2) (hne : x ≠ y) :
    deriv (fun t : ℝ => meridionalGreen (t • x) y) 1 = greenSpatialD x y x := by
  have hF : HasFDerivAt (fun w : Plane => meridionalGreen w y) (greenSpatialD x y) ((1:ℝ) • x) :=
    by simpa using meridionalGreen_hasFDerivAt_spatial hx hy hne
  have h := hF.comp_hasDerivAt 1 ((hasDerivAt_id (1:ℝ)).smul_const x)
  simpa using h.deriv

/-- The integral of the spatial differential evaluates against the actual
velocity of the transported ring, at almost every observing label. -/
theorem transportedRingVelocity_greenSpatialD_eq {α : ℝ} (χ : RingCutoff) (hp : 0 < α) (hα : α < 1/3)
    (n : ℕ) {φ : Plane → Plane} {q : ℝ → ℝ → ℝ} (hc : Continuous (azimuthalVorticity q))
    (hsp : HasCompactSupport (azimuthalVorticity q)) (ho : ∀ r z, q r (-z) = -q r z)
    (hφ : Continuous φ)
    (hd : ∀ Y ∈ upperRing α χ n, DifferentiableAt ℝ φ Y)
    (hpos : ∀ Y ∈ upperRing α χ n, 0 < (φ Y).1 ∧ 0 < (φ Y).2)
    (hj : ∀ Y ∈ upperRing α χ n, (φ Y).1*LinearMap.det (fderiv ℝ φ Y).toLinearMap = Y.1)
    (ht : ∀ Y ∈ upperRing α χ n, q (φ Y).1 (φ Y).2 = (φ Y).1/Y.1*initialVorticity α χ Y.1 Y.2)
    {c : ℝ} (hc₀ : 0 < c)
    (hsep : ∀ Y ∈ upperRing α χ n, ∀ Z ∈ upperRing α χ n, c*‖Y-Z‖ ≤ ‖φ Y-φ Z‖) :
    let μ := ringMeasure α χ n
    ∀ᵐ Y ∂μ,
      let x := φ Y
      let u := transportedRingVelocity α χ φ q n (meridionalEmbedding x)
      Integrable (fun Z => greenSpatialD x (φ Z)) μ ∧
        ∀ v : Plane, (∫ Z, greenSpatialD x (φ Z) v ∂μ) = x.1*(-u 2*v.1+u 0*v.2) := by
  let μ := ringMeasure α χ n
  let A := upperRing α χ n
  letI := ringMeasure_isFiniteMeasure α χ n hp hα
  have hA := ringMeasure_ae_mem_upperRing α χ n
  by_cases hnon : A.Nonempty
  · have hK := isCompact_upperRing χ n hp hα
    obtain ⟨Y₀,hY₀,hmin⟩ := hK.exists_isMinOn hnon (continuous_fst.comp hφ).continuousOn
    obtain ⟨R,hR⟩ := hK.exists_bound_of_continuousOn (continuous_fst.comp hφ).continuousOn
    obtain ⟨C,hC⟩ := ringMeasure_le_smul_volume χ n hp hα
    have hI : Integrable (fun p : Plane × Plane => greenSpatialD (φ p.1) (φ p.2)) (μ.prod μ) :=
      integrable_greenSpatialD_transport hC hA hφ.measurable hc₀ (hpos Y₀ hY₀).1
        (fun Y hY => ⟨hmin hY,(hpos Y hY).2⟩)
        (fun Y hY => (le_abs_self _).trans (hR Y hY)) hsep
    have hinj : InjOn φ A := by
      intro Y hY Z hZ h
      have hs := hsep Y hY Z hZ
      rw [h,sub_self,norm_zero] at hs
      exact sub_eq_zero.mp (norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right hs hc₀))
    have hne : ∀ᵐ p ∂μ.prod μ, φ p.1 ≠ φ p.2 := by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae hA,Measure.quasiMeasurePreserving_snd.ae hA,
        ae_label_pair_ne hC] with p h₁ h₂ h₃
      exact fun hp' => h₃ (hinj h₁ h₂ hp')
    filter_upwards [hA,hI.prod_right_ae,ae_ae_of_ae_prod hne] with Y hY hIY hneY
    let x := φ Y
    let u := transportedRingVelocity α χ φ q n (meridionalEmbedding x)
    let D := fun Z => greenSpatialD x (φ Z)
    let L := ∫ Z, D Z ∂μ
    have hIx : Integrable D μ := hIY
    have hcomm (v : Plane) : (∫ Z, D Z v ∂μ) = L v :=
      (ContinuousLinearMap.apply ℝ ℝ v).integral_comp_comm hIx
    have h1 : L (1,0) = -x.1*u 2 := by
      rw [← hcomm]
      simp only [D,greenSpatialD_apply,mul_one,mul_zero,add_zero]
      have hv := transportedRingVelocity_vertical_eq χ hp hα n hc hsp ho hd hinj hpos hj ht hY
      change u 2 = _ at hv
      rw [hv,verticalPairVelocity]
      simp only [greenVelocityPair, ← neg_mul, integral_const_mul]
      ring
    have h2 : L x = x.1*(x.2*u 0-x.1*u 2) := by
      rw [← hcomm, transportedRingVelocity_greenFlux_eq χ hp hα n hc hsp ho hd hinj hpos hj ht hY]
      apply integral_congr_ae
      filter_upwards [hA,hneY] with Z hZ hneq
      exact (deriv_dilate_eq_greenSpatialD (hpos Y hY) (hpos Z hZ) hneq).symm
    change Integrable D μ ∧ ∀ v : Plane, (∫ Z, D Z v ∂μ) = _
    refine ⟨hIx,fun v => ?_⟩
    rw [hcomm]
    have hx : 0 < x.2 := (hpos Y hY).2
    have hv : v = (v.2/x.2) • x + (v.1-(v.2/x.2)*x.1) • ((1,0) : Plane) := by
      apply Prod.ext <;> simp [smul_eq_mul,hx.ne']
    calc
      L v = (v.2/x.2)*L x + (v.1-(v.2/x.2)*x.1)*L (1,0) := by
        nth_rewrite 1 [hv]
        simp only [map_add,map_smul,smul_eq_mul]
      _ = _ := by
        change _ = x.1*(-u 2*v.1+u 0*v.2)
        rw [h1,h2]
        field_simp [hx.ne']
        ring
  · have hzero : ∀ᵐ Y ∂μ, False := hA.mono fun Y hY => hnon ⟨Y,hY⟩
    exact hzero.mono fun _ h => h.elim

/-- The self-induced velocity contribution to the spatial variation vanishes
after integration over the inducing label. -/
theorem transportedRingVelocity_greenSpatialD_self_cancel {α : ℝ} (χ : RingCutoff)
    (hp : 0 < α) (hα : α < 1/3) (n : ℕ)
    {φ : Plane → Plane} {q : ℝ → ℝ → ℝ} (hc : Continuous (azimuthalVorticity q))
    (hsp : HasCompactSupport (azimuthalVorticity q)) (ho : ∀ r z, q r (-z) = -q r z)
    (hφ : Continuous φ)
    (hd : ∀ Y ∈ upperRing α χ n, DifferentiableAt ℝ φ Y)
    (hpos : ∀ Y ∈ upperRing α χ n, 0 < (φ Y).1 ∧ 0 < (φ Y).2)
    (hj : ∀ Y ∈ upperRing α χ n, (φ Y).1*LinearMap.det (fderiv ℝ φ Y).toLinearMap = Y.1)
    (ht : ∀ Y ∈ upperRing α χ n, q (φ Y).1 (φ Y).2 = (φ Y).1/Y.1*initialVorticity α χ Y.1 Y.2)
    {c : ℝ} (hc₀ : 0 < c)
    (hsep : ∀ Y ∈ upperRing α χ n, ∀ Z ∈ upperRing α χ n, c*‖Y-Z‖ ≤ ‖φ Y-φ Z‖) :
    let μ := ringMeasure α χ n
    ∀ᵐ Y ∂μ,
      let u := transportedRingVelocity α χ φ q n (meridionalEmbedding (φ Y))
      (∫ Z, greenSpatialD (φ Y) (φ Z) (u 0,u 2) ∂μ) = 0 := by
  filter_upwards [transportedRingVelocity_greenSpatialD_eq χ hp hα n hc hsp ho hφ hd hpos hj ht hc₀ hsep] with Y hy
  let u := transportedRingVelocity α χ φ q n (meridionalEmbedding (φ Y))
  change (∫ Z, greenSpatialD (φ Y) (φ Z) (u 0,u 2) ∂ringMeasure α χ n) = 0
  rw [hy.2 (u 0,u 2)]
  dsimp
  ring

end
end EulerBlowup
