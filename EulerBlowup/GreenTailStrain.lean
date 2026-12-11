import EulerBlowup.GreenDilation
import EulerBlowup.TransportedVolume
import EulerBlowup.QuadrantPreservation
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! The axial compression from the exterior part of a transported vortex ring. -/
namespace EulerBlowup
open Set Filter MeasureTheory MeasureTheory.Measure
open scoped ENNReal NNReal
noncomputable section
local notation "Plane" => ℝ × ℝ

theorem continuous_meridionalRadius : Continuous meridionalRadius := by
  have he : Continuous (fun x : Plane => (![x.1, x.2] : Fin 2 → ℝ)) := by
    refine continuous_pi fun i => ?_
    fin_cases i <;> simp [continuous_fst, continuous_snd]
  exact ((PiLp.continuous_toLp _ _).comp he).norm

private theorem greenDenominator_le_sum_radius_sq {x y : Plane}
    (hr : 0 ≤ x.1) (hz : 0 ≤ x.2) (hr' : 0 ≤ y.1) (hz' : 0 ≤ y.2)
    (θ : ℝ) {τ : ℝ} (hτ : τ ≤ 1) :
    greenDenominator x y θ τ ≤ (meridionalRadius x + meridionalRadius y)^2 := by
  have hdot : x.1*y.1+x.2*y.2 ≤ meridionalRadius x * meridionalRadius y := by
    have h1 : 0 ≤ x.1*y.1+x.2*y.2 := by positivity
    have h2 : 0 ≤ meridionalRadius x * meridionalRadius y := mul_nonneg (norm_nonneg _) (norm_nonneg _)
    apply (sq_le_sq₀ h1 h2).mp
    rw [mul_pow, meridionalRadius_sq x, meridionalRadius_sq y]
    nlinarith only [sq_nonneg (x.1*y.2-x.2*y.1)]
  rw [greenDenominator_eq_height_interpolation, add_sq (meridionalRadius x) (meridionalRadius y),
    meridionalRadius_sq x, meridionalRadius_sq y]
  nlinarith only [hdot, mul_le_mul_of_nonneg_left (Real.neg_one_le_cos θ) (mul_nonneg hr hr'),
    mul_le_mul_of_nonneg_right (show 2*τ-1 ≤ 1 by linarith) (mul_nonneg hz hz')]

/-- Half of the axial compression kernel at an upper meridional point. -/
def halfAxialKernel (x : Plane) : ℝ := (3/2:ℝ)*x.1^2*x.2/(meridionalRadius x)^5

theorem halfAxialKernel_eq_axialKernel (x : Plane) :
    halfAxialKernel x = axialKernel x.1 x.2 / 2 := by
  have hpow : (x.1^2+x.2^2)^(5/2:ℝ) = meridionalRadius x^5 := by
    have hb : 0 ≤ meridionalRadius x := norm_nonneg _
    rw [← meridionalRadius_sq, ← Real.rpow_natCast_mul hb]
    norm_num
  rw [halfAxialKernel, axialKernel, hpow]
  ring

private theorem intervalIntegrable_greenPower_outer {x y : Plane}
    (hr : 0 ≤ x.1) (hz : 0 ≤ x.2) (hr' : 0 ≤ y.1) (hz' : 0 ≤ y.2) (hxy : x ≠ y) :
    IntervalIntegrable (fun θ => ∫ τ in (0:ℝ)..1,
      Real.sin θ^2 * greenDenominator x y θ τ ^ (-(5/2:ℝ))) volume 0 Real.pi := by
  let K : Set Plane := Icc 0 Real.pi ×ˢ Icc 0 1
  let F := fun a : Plane => Real.sin a.1^2 * greenDenominator x y a.1 a.2 ^ (-(5/2:ℝ))
  have hDc : Continuous (fun a : Plane => greenDenominator x y a.1 a.2) := by
    unfold greenDenominator verticalPairDenominator verticalPairHorizontal
    fun_prop
  have hFc : ContinuousOn F K := by
    apply ((Real.continuous_sin.comp continuous_fst).pow 2).continuousOn.mul
    apply hDc.continuousOn.rpow_const
    intro a ha
    exact Or.inl ((sq_pos_of_pos (meridionalRadius_pos (sub_ne_zero.mpr hxy))).trans_le
      (greenDenominator_ge_distance_sq hr hz hr' hz' a.1 ha.2.1)).ne'
  have hI : IntegrableOn F K := hFc.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hI' : IntegrableOn F (Ioc 0 Real.pi ×ˢ Ioc (0:ℝ) 1) :=
    hI.mono_set (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hI'
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le Real.pi_pos.le]
  simpa only [intervalIntegral.integral_of_le zero_le_one] using hI'.integral_prod_left

/-- A product lower bound for the Green function when both endpoints are exterior. -/
theorem green_tail_strain_pointwise {ρ : ℝ} (hρ : 0 < ρ) {x y : Plane}
    (hr : 0 < x.1) (hz : 0 < x.2) (hr' : 0 < y.1) (hz' : 0 < y.2) (hxy : x ≠ y)
    (hx : ρ ≤ meridionalRadius x) (hy : ρ ≤ meridionalRadius y) :
    ρ^5/8 * (halfAxialKernel x * halfAxialKernel y) ≤ 2*Real.pi*meridionalGreen x y := by
  let b := meridionalRadius x
  let b' := meridionalRadius y
  let t := 2*b*b'/ρ
  have hb : 0 < b := hρ.trans_le hx
  have hb' : 0 < b' := hρ.trans_le hy
  have ht : 0 < t := by dsimp [t]; positivity
  have hsum : b+b' ≤ t := by
    apply (le_div_iff₀ hρ).mpr
    nlinarith only [mul_le_mul_of_nonneg_left hy hb.le, mul_le_mul_of_nonneg_left hx hb'.le]
  have hD (θ : ℝ) (τ : ℝ) (hτ : τ ∈ Icc (0:ℝ) 1) :
      0 < greenDenominator x y θ τ ∧ greenDenominator x y θ τ ≤ t^2 := by
    refine ⟨(sq_pos_of_pos (meridionalRadius_pos (sub_ne_zero.mpr hxy))).trans_le
      (greenDenominator_ge_distance_sq hr.le hz.le hr'.le hz'.le θ hτ.1), ?_⟩
    exact (greenDenominator_le_sum_radius_sq hr.le hz.le hr'.le hz'.le θ hτ.2).trans
      (pow_le_pow_left₀ (add_nonneg hb.le hb'.le) hsum 2)
  have htPow : (t^2)^(-(5/2:ℝ)) = (t^5)⁻¹ := by
    rw [← Real.rpow_natCast_mul ht.le]
    norm_num
    rfl
  have hinner (θ : ℝ) : Real.sin θ^2*(t^5)⁻¹ ≤ ∫ τ in (0:ℝ)..1,
      Real.sin θ^2 * greenDenominator x y θ τ ^ (-(5/2:ℝ)) := by
    have hc : Continuous (greenDenominator x y θ) := by unfold greenDenominator; fun_prop
    have hcont : ContinuousOn (fun τ : ℝ =>
        Real.sin θ^2 * greenDenominator x y θ τ ^ (-(5/2:ℝ))) (Icc 0 1) :=
      continuousOn_const.mul (hc.continuousOn.rpow_const fun τ hτ => Or.inl (hD θ τ hτ).1.ne')
    have hInt : IntervalIntegrable (fun τ : ℝ =>
        Real.sin θ^2 * greenDenominator x y θ τ ^ (-(5/2:ℝ))) volume 0 1 := by
      apply ContinuousOn.intervalIntegrable
      simpa only [uIcc_of_le zero_le_one] using hcont
    have hpt (τ : ℝ) (hτ : τ ∈ Icc (0:ℝ) 1) :
        Real.sin θ^2*(t^5)⁻¹ ≤ Real.sin θ^2 * greenDenominator x y θ τ ^ (-(5/2:ℝ)) := by
      rw [← htPow]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos (hD θ τ hτ).1 (hD θ τ hτ).2 (by norm_num))
        (sq_nonneg (Real.sin θ))
    simpa using intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const hInt hpt
  have hl : (Real.pi/2)*(t^5)⁻¹ ≤ greenPowerIntegral (-(5/2:ℝ)) x y := by
    have h := intervalIntegral.integral_mono_on Real.pi_pos.le
      ((Real.continuous_sin.pow 2 |>.mul continuous_const).intervalIntegrable _ _)
      (intervalIntegrable_greenPower_outer hr.le hz.le hr'.le hz'.le hxy)
      (fun θ _ => hinner θ)
    change (∫ θ in (0:ℝ)..Real.pi, Real.sin θ^2*(t^5)⁻¹) ≤
      greenPowerIntegral (-(5/2:ℝ)) x y at h
    rw [intervalIntegral.integral_mul_const, integral_sin_sq] at h
    simpa [greenPowerIntegral] using h
  have hG := mul_le_mul_of_nonneg_left hl
    (show 0 ≤ (3/Real.pi)*x.1^2*y.1^2*x.2*y.2 by positivity)
  rw [greenPowerIntegral, ← meridionalGreen_eq_positive_integral hr hz hr' hz' hxy] at hG
  have hscaled := mul_le_mul_of_nonneg_left hG (show 0 ≤ 2*Real.pi by positivity)
  refine le_trans ?_ hscaled
  change ρ^5/8 * (halfAxialKernel x * halfAxialKernel y) ≤
    2*Real.pi*((3/Real.pi)*x.1^2*y.1^2*x.2*y.2*((Real.pi/2)*(t^5)⁻¹))
  have hcoef : (9/32:ℝ) ≤ 3*Real.pi/32 := by linarith [Real.pi_gt_three]
  have hF : 0 ≤ ρ^5*x.1^2*y.1^2*x.2*y.2/(b^5*b'^5) := by positivity
  have hcompare := mul_le_mul_of_nonneg_right hcoef hF
  convert hcompare using 1
  · change ρ^5/8 * (((3/2:ℝ)*x.1^2*x.2/b^5) * ((3/2:ℝ)*y.1^2*y.2/b'^5)) = _
    rw [div_eq_mul_inv _ (b^5*b'^5), mul_inv]
    ring
  · dsimp [t]
    field_simp [hρ.ne',hb.ne',hb'.ne',Real.pi_ne_zero]
    ring

theorem measurable_meridionalGreen :
    Measurable (fun p : Plane × Plane => meridionalGreen p.1 p.2) := by
  have hf (b : Bool) : Measurable (fun p : (Plane × Plane) × ℝ =>
      Real.cos p.2 * verticalPairDenominator b p.1.1 p.1.2 p.2 ^ (-(1/2:ℝ))) := by
    cases b <;> simp [verticalPairDenominator, verticalPairHorizontal] <;> fun_prop
  have hi (b : Bool) : Measurable (fun p : Plane × Plane =>
      ∫ θ in (0:ℝ)..Real.pi, Real.cos θ * verticalPairDenominator b p.1 p.2 θ ^ (-(1/2:ℝ))) := by
    simp_rw [intervalIntegral.integral_of_le Real.pi_pos.le]
    exact ((hf b).stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (Ioc (0:ℝ) Real.pi))).measurable
  exact ((measurable_fst.fst.mul measurable_snd.fst).div_const _).mul ((hi false).sub (hi true))

theorem abs_green_le_inverse_dist {x y : Plane}
    (hr : 0 < x.1) (hz : 0 < x.2) (hr' : 0 < y.1) (hz' : 0 < y.2) (hxy : x ≠ y) :
    |meridionalGreen x y| ≤ x.1*y.1*(meridionalRadius (x-y))⁻¹ := by
  let d := meridionalRadius (x-y)
  let f := fun b : Bool => ∫ θ in (0:ℝ)..Real.pi,
    Real.cos θ * verticalPairDenominator b x y θ ^ (-(1/2:ℝ))
  have hd : 0 < d := meridionalRadius_pos (sub_ne_zero.mpr hxy)
  have hf (b : Bool) : |f b| ≤ d⁻¹*Real.pi := by
    have hpt (θ : ℝ) (_ : θ ∈ uIoc 0 Real.pi) :
        ‖Real.cos θ * verticalPairDenominator b x y θ ^ (-(1/2:ℝ))‖ ≤ d⁻¹ := by
      have hbase : d^2 ≤ verticalPairDenominator false x y θ := by
        simpa only [greenDenominator, mul_zero, zero_mul, add_zero] using
          greenDenominator_ge_distance_sq hr.le hz.le hr'.le hz'.le θ (τ := 0) le_rfl
      have hden : d^2 ≤ verticalPairDenominator b x y θ := by
        cases b
        · exact hbase
        · rw [verticalPairDenominator_reflected]
          exact hbase.trans (le_add_of_nonneg_right (by positivity))
      have hp := Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hd) hden (by norm_num : (-(1/2:ℝ)) ≤ 0)
      have he : (d^2)^(-(1/2:ℝ)) = d⁻¹ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hd.le]
        norm_num [Real.rpow_neg_one]
      rw [he] at hp
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (Real.rpow_nonneg ((sq_nonneg d).trans hden) _)]
      exact (mul_le_of_le_one_left (Real.rpow_nonneg ((sq_nonneg d).trans hden) _)
        (Real.abs_cos_le_one _)).trans hp
    simpa [f, Real.norm_eq_abs, abs_of_nonneg Real.pi_pos.le] using
      intervalIntegral.norm_integral_le_of_norm_le_const hpt
  have hcoef : 0 ≤ x.1*y.1/(2*Real.pi) := by positivity
  change |x.1*y.1/(2*Real.pi)*(f false-f true)| ≤ _
  rw [abs_mul, abs_of_nonneg hcoef]
  calc
    _ ≤ x.1*y.1/(2*Real.pi)*(|f false|+|f true|) :=
      mul_le_mul_of_nonneg_left (abs_sub _ _) hcoef
    _ ≤ x.1*y.1/(2*Real.pi)*(d⁻¹*Real.pi+d⁻¹*Real.pi) :=
      mul_le_mul_of_nonneg_left (add_le_add (hf false) (hf true)) hcoef
    _ = _ := by change _ = x.1*y.1*d⁻¹; field_simp; ring

/-- The Green kernel is absolutely integrable against two copies of the label measure. -/
theorem integrable_meridionalGreen_of_label_separation {μ : Measure Plane} [IsFiniteMeasure μ]
    {C : ℝ≥0} (hμ : μ ≤ (C : ℝ≥0∞) • volume) {A : Set Plane} (hA : ∀ᵐ Y ∂μ, Y ∈ A)
    {φ : Plane → Plane} (hφ : Measurable φ) {c R : ℝ} (hc : 0 < c)
    (hpos : ∀ Y ∈ A, 0 < (φ Y).1 ∧ 0 < (φ Y).2) (hR : ∀ Y ∈ A, (φ Y).1 ≤ R)
    (hsep : ∀ Y ∈ A, ∀ Y' ∈ A, c*‖Y-Y'‖ ≤ ‖φ Y-φ Y'‖) :
    Integrable (fun p : Plane × Plane => meridionalGreen (φ p.1) (φ p.2)) (μ.prod μ) := by
  have hm : Measurable (fun p : Plane × Plane => meridionalGreen (φ p.1) (φ p.2)) :=
    measurable_meridionalGreen.comp ((hφ.comp measurable_fst).prodMk (hφ.comp measurable_snd))
  apply ((integrable_inverseLabelDistance hμ).const_mul (R^2/c)).mono' hm.aestronglyMeasurable
  filter_upwards [quasiMeasurePreserving_fst.ae hA, quasiMeasurePreserving_snd.ae hA, ae_label_pair_ne hμ]
    with p ha hb hab
  let x := φ p.1
  let y := φ p.2
  have hl := mul_pos hc (norm_pos_iff.mpr (sub_ne_zero.mpr hab))
  have hs := hsep p.1 ha p.2 hb
  have hxy : x ≠ y := by
    intro h
    simp [show φ p.1 = φ p.2 from h] at hs
    linarith
  have hd : c*‖p.1-p.2‖ ≤ meridionalRadius (x-y) := by
    apply hs.trans
    apply (sq_le_sq₀ (norm_nonneg (x-y)) (show 0 ≤ meridionalRadius (x-y) from norm_nonneg _)).mp
    rw [meridionalRadius_sq]
    exact norm_plane_sq_le _
  have hx := hpos p.1 ha
  have hy := hpos p.2 hb
  have hprod : x.1*y.1 ≤ R^2 := by
    rw [pow_two]
    exact mul_le_mul (hR p.1 ha) (hR p.2 hb) hy.1.le (hx.1.le.trans (hR p.1 ha))
  change ‖meridionalGreen x y‖ ≤ (R^2/c)*‖p.1-p.2‖⁻¹
  rw [Real.norm_eq_abs]
  calc
    _ ≤ x.1*y.1*(meridionalRadius (x-y))⁻¹ := abs_green_le_inverse_dist hx.1 hx.2 hy.1 hy.2 hxy
    _ ≤ R^2*(c*‖p.1-p.2‖)⁻¹ :=
      mul_le_mul hprod ((inv_le_inv₀ (hl.trans_le hd) hl).mpr hd)
        (inv_nonneg.mpr (norm_nonneg _)) (sq_nonneg _)
    _ = _ := by rw [mul_inv, div_eq_mul_inv, mul_assoc]

/-- The exterior strain bound for one transported ring in its initial label measure. -/
theorem ring_tail_strain_le {α : ℝ} (χ : RingCutoff) (hp : 0 < α) (hα : α < 1/3) (n : ℕ)
    {φ : Plane → Plane} (hφ : Continuous φ) {c : ℝ} (hc : 0 < c)
    (hpos : ∀ Y ∈ upperRing α χ n, 0 < (φ Y).1 ∧ 0 < (φ Y).2)
    (hsep : ∀ Y ∈ upperRing α χ n, ∀ Y' ∈ upperRing α χ n, c*‖Y-Y'‖ ≤ ‖φ Y-φ Y'‖)
    {ρ : ℝ} (hρ : 0 < ρ) :
    let μ := ringMeasure α χ n
    (∫ Y in {Y | ρ ≤ meridionalRadius (φ Y)}, halfAxialKernel (φ Y) ∂μ) ≤
      7*ρ^(-(5/2:ℝ))*Real.sqrt (2*Real.pi*(∫ Y, ∫ Y', meridionalGreen (φ Y) (φ Y') ∂μ ∂μ)) := by
  let μ := ringMeasure α χ n
  letI := ringMeasure_isFiniteMeasure α χ n hp hα
  let S := {Y : Plane | ρ ≤ meridionalRadius (φ Y)}
  let f := S.indicator (fun Y => halfAxialKernel (φ Y))
  let g := fun p : Plane × Plane => meridionalGreen (φ p.1) (φ p.2)
  let E := 2*Real.pi*(∫ p, g p ∂μ.prod μ)
  have hS : MeasurableSet S :=
    measurableSet_le measurable_const (continuous_meridionalRadius.comp hφ).measurable
  have hi := transportedRing_label_kernel_integrable χ hp hα n hφ.continuousOn (fun Y hY => (hpos Y hY).2)
  have hf : Integrable f μ := by
    apply Integrable.indicator _ hS
    simpa only [halfAxialKernel_eq_axialKernel, div_eq_mul_inv] using hi.mul_const ((2:ℝ)⁻¹)
  obtain ⟨C,hC⟩ := ringMeasure_le_smul_volume χ n hp hα
  obtain ⟨R,hR⟩ := (isCompact_upperRing χ n hp hα).exists_bound_of_continuousOn (continuous_fst.comp hφ).continuousOn
  have hmem := ringMeasure_ae_mem_upperRing α χ n
  have hg : Integrable g (μ.prod μ) := integrable_meridionalGreen_of_label_separation hC hmem hφ.measurable
    hc hpos (fun Y hY => (le_abs_self _).trans (hR Y hY)) hsep
  have hpair : ∀ᵐ p ∂μ.prod μ,
      p.1 ∈ upperRing α χ n ∧ p.2 ∈ upperRing α χ n ∧ φ p.1 ≠ φ p.2 := by
    filter_upwards [quasiMeasurePreserving_fst.ae hmem,quasiMeasurePreserving_snd.ae hmem,ae_label_pair_ne hC]
      with p ha hb hab
    refine ⟨ha,hb,?_⟩
    intro he
    have hs := hsep p.1 ha p.2 hb
    have hl := mul_pos hc (norm_pos_iff.mpr (sub_ne_zero.mpr hab))
    simp [he] at hs
    linarith
  have hnonneg : 0 ≤ E := by
    apply mul_nonneg (by positivity)
    apply integral_nonneg_of_ae
    filter_upwards [hpair] with p hp
    exact (meridionalGreen_pos (hpos _ hp.1).1 (hpos _ hp.1).2
      (hpos _ hp.2.1).1 (hpos _ hp.2.1).2 hp.2.2).le
  have hpoint : ∀ᵐ p ∂μ.prod μ, ρ^5/8 * (f p.1 * f p.2) ≤ 2*Real.pi*g p := by
    filter_upwards [hpair] with p hp
    obtain ⟨hr,hz⟩ := hpos p.1 hp.1
    obtain ⟨hr',hz'⟩ := hpos p.2 hp.2.1
    have hn : 0 ≤ 2*Real.pi*g p :=
      mul_nonneg (by positivity) (meridionalGreen_pos hr hz hr' hz' hp.2.2).le
    by_cases ha : p.1 ∈ S
    · by_cases hb : p.2 ∈ S
      · simpa only [f, indicator_of_mem ha, indicator_of_mem hb, g] using
          green_tail_strain_pointwise hρ hr hz hr' hz' hp.2.2 ha hb
      · simpa only [f, indicator_of_notMem hb, mul_zero] using hn
    · simpa only [f, indicator_of_notMem ha, zero_mul, mul_zero] using hn
  have henergy := integral_mono_ae ((hf.mul_prod hf).const_mul (ρ^5/8)) (hg.const_mul (2*Real.pi)) hpoint
  rw [integral_const_mul, integral_prod_mul, integral_const_mul, ← pow_two] at henergy
  change ρ^5/8*(∫ Y, f Y ∂μ)^2 ≤ E at henergy
  have hρpow : (ρ^(-(5/2:ℝ)))^2 = (ρ^5)⁻¹ := by
    rw [← Real.rpow_mul_natCast hρ.le]
    norm_num
    rfl
  have hbound : (∫ Y, f Y ∂μ)^2 ≤ 8*E/ρ^5 :=
    (le_div_iff₀ (pow_pos hρ _)).mpr (by nlinarith only [henergy])
  have hfinal : (∫ Y, f Y ∂μ) ≤ 7*ρ^(-(5/2:ℝ))*Real.sqrt E := by
    apply nonneg_le_nonneg_of_sq_le_sq (by positivity)
    rw [← pow_two (∫ Y, f Y ∂μ), ← pow_two (7*ρ^(-(5/2:ℝ))*Real.sqrt E)]
    rw [mul_pow, mul_pow, hρpow, Real.sq_sqrt hnonneg]
    apply hbound.trans
    rw [div_eq_mul_inv]
    nlinarith only [mul_nonneg hnonneg (inv_nonneg.mpr (pow_nonneg hρ.le 5))]
  rw [show E = 2*Real.pi*(∫ Y, ∫ Y', meridionalGreen (φ Y) (φ Y') ∂μ ∂μ) from by
    unfold E
    rw [integral_prod _ hg], show (∫ Y, f Y ∂μ) = ∫ Y in S, halfAxialKernel (φ Y) ∂μ from integral_indicator hS] at hfinal
  exact hfinal

/-- The exterior strain bound along a classical Euler flow on a closed time interval. -/
theorem euler_ring_tail_strain_le {α b s : ℝ} (χ : RingCutoff) (hp : 0 < α) (hα : α < 1/3) (n : ℕ)
    {I : Set ℝ} {u₀ : Space → Space} {u : Space → ℝ → Space} {p : Space → ℝ → ℝ}
    {φ : Plane → ℝ → Plane} (he : ClassicalEulerOn α I u₀ u p) (hn : NoSwirlOn I u)
    (hf : IsMeridionalFlowOn I u φ) (hI : Icc 0 b ⊆ I) (hs : s ∈ Icc 0 b)
    (hplane : ∀ t ∈ Icc 0 b, ∀ r : ℝ, u (meridionalEmbedding (r,0)) t 2 = 0)
    {ρ : ℝ} (hρ : 0 < ρ) :
    let μ := ringMeasure α χ n
    (∫ Y in {Y | ρ ≤ meridionalRadius (φ Y s)}, halfAxialKernel (φ Y s) ∂μ) ≤
      7*ρ^(-(5/2:ℝ))*Real.sqrt (2*Real.pi*(∫ Y, ∫ Y', meridionalGreen (φ Y s) (φ Y' s) ∂μ ∂μ)) := by
  obtain ⟨c,hc,hsep⟩ := meridionalFlow_uniform_separation he hf hI
  exact ring_tail_strain_le χ hp hα n (hf.2.1 s (hI hs)).continuous hc
    (fun _ hY => meridionalFlow_positive_quadrant he hn hf hI hplane hs hY.1 hY.2.1)
    (fun Y _ Y' _ => hsep s hs Y Y') hρ

end
end EulerBlowup
