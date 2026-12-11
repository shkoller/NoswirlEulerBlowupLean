import EulerBlowup.ExteriorAverage
import EulerBlowup.GreenTailStrain

/-! The exterior profile in angular and reflected height coordinates. -/
namespace EulerBlowup
open Set Filter MeasureTheory MeasureTheory.Measure ContinuousLinearMap
open scoped RealInnerProductSpace ENNReal Topology
noncomputable section
local notation "Plane" => ℝ × ℝ
local notation "Upper" => SProd.sprod (Ioi (0:ℝ)) (Ioi (0:ℝ))
local notation "Parameter" => Plane × (ℝ × ℝ)

def exteriorProfileMeasure (B : Set Plane) : Measure Parameter :=
  (volume.restrict B).prod ((volume.restrict (Ioc (0:ℝ) Real.pi)).prod (volume.restrict (Ioc 0 1)))

def exteriorProfileRadius (p : Parameter) : ℝ := meridionalRadius p.1

def exteriorProfileVector (p : Parameter) : Space :=
  meridionalEmbedding (p.1.1*Real.cos p.2.1/(exteriorProfileRadius p),
    p.1.2*(1-2*p.2.2)/(exteriorProfileRadius p))

def exteriorProfileAmplitude (q : ℝ → ℝ → ℝ) (y : Plane) : ℝ :=
  -(azimuthalVorticity q (meridionalEmbedding y) 1)

def exteriorProfileDensity (q : ℝ → ℝ → ℝ) (y : Plane) : ℝ :=
  3*y.1^2*y.2*(meridionalRadius y^5)⁻¹*exteriorProfileAmplitude q y

def exteriorProfileWeight (q : ℝ → ℝ → ℝ) (p : Parameter) : ℝ :=
  exteriorProfileDensity q p.1*((2/Real.pi)*(Real.sin p.2.1)^2)

def exteriorStrain (q : ℝ → ℝ → ℝ) (B : Set Plane) : ℝ :=
  -3 * ∫ y in B, y.1^2*y.2*(meridionalRadius y^5)⁻¹*(-q y.1 y.2)

def exteriorProfile (q : ℝ → ℝ → ℝ) (B : Set Plane) : Space → ℝ :=
  exteriorAverage (exteriorProfileMeasure B) exteriorProfileRadius exteriorProfileVector (exteriorProfileWeight q)

def exteriorProfileD (q : ℝ → ℝ → ℝ) (B : Set Plane) (x : Space) : Space →L[ℝ] ℝ :=
  exteriorAverageD (exteriorProfileMeasure B) exteriorProfileRadius exteriorProfileVector (exteriorProfileWeight q) x

theorem exterior_embedding_norm (x : Plane) : ‖meridionalEmbedding x‖ = meridionalRadius x := by
  apply (sq_eq_sq₀ (norm_nonneg _) (show 0 ≤ meridionalRadius x from norm_nonneg _)).mp
  rw [meridionalRadius_sq]
  simp [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three,meridionalEmbedding_coords]

theorem exteriorProfileAmplitude_eq {q : ℝ → ℝ → ℝ} {y : Plane} (hy : 0 < y.1) :
    exteriorProfileAmplitude q y = -q y.1 y.2 := by
  have hr : cylindricalRadius (meridionalEmbedding y) = y.1 := by
    simp [cylindricalRadius,meridionalEmbedding_coords,Real.sqrt_sq hy.le]
  unfold exteriorProfileAmplitude azimuthalVorticity
  rw [hr]
  simp [meridionalEmbedding_coords,PiLp.smul_apply]
  field_simp

theorem measurable_exteriorProfileRadius : Measurable exteriorProfileRadius :=
  continuous_meridionalRadius.measurable.comp measurable_fst

theorem measurable_exteriorProfileVector : Measurable exteriorProfileVector := by
  unfold exteriorProfileVector
  exact meridionalEmbedding.continuous.measurable.comp
    (((measurable_fst.fst.mul (Real.measurable_cos.comp measurable_snd.fst)).div measurable_exteriorProfileRadius).prodMk
      ((measurable_fst.snd.mul ((measurable_snd.snd.const_mul (2:ℝ)).const_sub 1)).div measurable_exteriorProfileRadius))

theorem measurable_exteriorProfileWeight {q : ℝ → ℝ → ℝ} (hq : Continuous (azimuthalVorticity q)) :
    Measurable (exteriorProfileWeight q) := by
  have hq' : Continuous (exteriorProfileAmplitude q) :=
    ((PiLp.continuous_apply 2 _ (1:Fin 3)).comp (hq.comp meridionalEmbedding.continuous)).neg
  have hD : Measurable (exteriorProfileDensity q) := by
    unfold exteriorProfileDensity
    exact (((((measurable_fst.pow_const 2).const_mul (3:ℝ)).mul measurable_snd).mul
      (continuous_meridionalRadius.measurable.pow_const 5).inv).mul hq'.measurable)
  exact (hD.comp measurable_fst).mul
    (((Real.measurable_sin.comp measurable_snd.fst).pow_const 2).const_mul _)

theorem integrable_exteriorProfileWeight {q : ℝ → ℝ → ℝ} {B : Set Plane} (hB : IsCompact B)
    (hq : Continuous (azimuthalVorticity q)) {ρ : ℝ} (hρ : 0<ρ)
    (hrad : ∀ y ∈ B, ρ ≤ meridionalRadius y) : Integrable (exteriorProfileWeight q) (exteriorProfileMeasure B) := by
  have hq' : Continuous (exteriorProfileAmplitude q) :=
    ((PiLp.continuous_apply 2 _ (1:Fin 3)).comp (hq.comp meridionalEmbedding.continuous)).neg
  have hD : ContinuousOn (exteriorProfileDensity q) B := by
    unfold exteriorProfileDensity
    exact (((((continuous_fst.pow 2).const_mul (3:ℝ)).mul continuous_snd).continuousOn.mul
      ((continuous_meridionalRadius.pow 5).continuousOn.inv₀
        (fun y hy => pow_ne_zero _ (hρ.trans_le (hrad y hy)).ne'))).mul hq'.continuousOn)
  have hiD := hD.integrableOn_compact (μ := volume) hB
  have hiθ : IntegrableOn (fun θ : ℝ => (2/Real.pi)*Real.sin θ^2) (Ioc 0 Real.pi) :=
    (((continuous_const.mul (Real.continuous_sin.pow 2)).continuousOn.integrableOn_compact
      (μ := volume) isCompact_Icc).mono_set Ioc_subset_Icc_self)
  have hiT : Integrable (fun _ : ℝ => (1:ℝ)) ((volume : Measure ℝ).restrict (Ioc 0 1)) :=
    integrableOn_const measure_Ioc_lt_top.ne
  simpa only [exteriorProfileWeight,mul_one] using hiD.mul_prod (hiθ.mul_prod hiT)

private theorem exteriorProfile_ae_domain {B : Set Plane} (hB : MeasurableSet B) :
    ∀ᵐ p ∂exteriorProfileMeasure B, p.1 ∈ B ∧ p.2.1 ∈ Ioc 0 Real.pi ∧ p.2.2 ∈ Ioc (0:ℝ) 1 := by
  unfold exteriorProfileMeasure
  have hsub : ∀ᵐ p ∂((volume : Measure ℝ).restrict (Ioc 0 Real.pi)).prod (volume.restrict (Ioc 0 1)),
      p.1 ∈ Ioc 0 Real.pi ∧ p.2 ∈ Ioc (0:ℝ) 1 :=
    (quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)).and
      (quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc))
  exact (quasiMeasurePreserving_fst.ae (ae_restrict_mem hB)).and (quasiMeasurePreserving_snd.ae hsub)

theorem exteriorProfile_ae_parameters {B : Set Plane} (hB : MeasurableSet B) {ρ : ℝ} (hρ : 0 < ρ)
    (hrad : ∀ y ∈ B, ρ ≤ meridionalRadius y) :
    ∀ᵐ p ∂exteriorProfileMeasure B, ρ ≤ exteriorProfileRadius p ∧ ‖exteriorProfileVector p‖ ≤ 1 := by
  refine (exteriorProfile_ae_domain hB).mono fun p hp => ⟨hrad p.1 hp.1,?_⟩
  have hR : 0 < exteriorProfileRadius p := hρ.trans_le (hrad p.1 hp.1)
  have hc : Real.cos p.2.1^2 ≤ 1 := by
    simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) (Real.abs_cos_le_one p.2.1) 2
  have hτ : (1-2*p.2.2)^2 ≤ 1 := by
    have hu : |1-2*p.2.2| ≤ 1 := abs_le.mpr ⟨by linarith [hp.2.2.2],by linarith [hp.2.2.1]⟩
    simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) hu 2
  apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [exteriorProfileVector,exterior_embedding_norm,meridionalRadius_sq]
  change (p.1.1*Real.cos p.2.1/exteriorProfileRadius p)^2 +
    (p.1.2*(1-2*p.2.2)/exteriorProfileRadius p)^2 ≤ (1:ℝ)^2
  rw [div_pow,div_pow,← add_div]
  apply (div_le_iff₀ (sq_pos_of_pos hR)).mpr
  simp only [one_pow,one_mul,exteriorProfileRadius,meridionalRadius_sq,mul_pow]
  nlinarith only [mul_le_of_le_one_right (sq_nonneg p.1.1) hc,
    mul_le_of_le_one_right (sq_nonneg p.1.2) hτ]

theorem exteriorProfile_ae_weight_nonneg {q : ℝ → ℝ → ℝ} {B : Set Plane} (hB : MeasurableSet B)
    (hU : B ⊆ Upper) (hq₀ : ∀ y ∈ B, 0 ≤ -q y.1 y.2) :
    ∀ᵐ p ∂exteriorProfileMeasure B, 0 ≤ exteriorProfileWeight q p := by
  refine (exteriorProfile_ae_domain hB).mono fun p hp => ?_
  unfold exteriorProfileWeight exteriorProfileDensity
  rw [exteriorProfileAmplitude_eq (hU hp.1).1]
  have hz : 0 < p.1.2 := (hU hp.1).2
  have hq := hq₀ p.1 hp.1
  have hr : 0 ≤ meridionalRadius p.1 := norm_nonneg _
  positivity

private theorem exteriorProfile_integral_triple_mul (B : Set Plane) (f : Plane → ℝ) (g h : ℝ → ℝ) :
    (∫ p, f p.1*(g p.2.1*h p.2.2) ∂exteriorProfileMeasure B) =
      (∫ y in B, f y)*((∫ t in Ioc 0 Real.pi, g t)*(∫ t in Ioc 0 1, h t)) := by
  unfold exteriorProfileMeasure
  have hh : (∫ p : ℝ × ℝ, g p.1*h p.2 ∂
      ((volume : Measure ℝ).restrict (Ioc 0 Real.pi)).prod (volume.restrict (Ioc 0 1))) =
      (∫ t in Ioc 0 Real.pi, g t)*(∫ t in Ioc 0 1, h t) := integral_prod_mul g h
  calc
    _ = (∫ y in B, f y)*(∫ p : ℝ × ℝ, g p.1*h p.2 ∂
      ((volume : Measure ℝ).restrict (Ioc 0 Real.pi)).prod (volume.restrict (Ioc 0 1))) :=
      integral_prod_mul f (fun p : ℝ × ℝ => g p.1*h p.2)
    _ = _ := congrArg _ hh

theorem exteriorProfile_mass {q : ℝ → ℝ → ℝ} {B : Set Plane} (hB : MeasurableSet B) (hU : B ⊆ Upper) :
    (∫ p, exteriorProfileWeight q p ∂exteriorProfileMeasure B) = -exteriorStrain q B := by
  have hs : (∫ θ in Ioc (0:ℝ) Real.pi, (2/Real.pi)*Real.sin θ^2) = 1 := by
    rw [← intervalIntegral.integral_of_le Real.pi_pos.le,intervalIntegral.integral_const_mul,integral_sin_sq]
    simp only [Real.sin_zero,Real.sin_pi,zero_mul,sub_self,zero_add,sub_zero]
    field_simp
  have hτ : (∫ t in Ioc (0:ℝ) 1, (1:ℝ)) = 1 := by simp [measureReal_restrict_apply]
  have hprod (p : Parameter) : exteriorProfileWeight q p =
      exteriorProfileDensity q p.1*(((2/Real.pi)*Real.sin p.2.1^2)*(fun _ : ℝ => (1:ℝ)) p.2.2) := by
    simp [exteriorProfileWeight]
  have he := exteriorProfile_integral_triple_mul B (exteriorProfileDensity q)
    (fun θ => (2/Real.pi)*Real.sin θ^2) (fun _ => 1)
  rw [show exteriorProfileWeight q = _ from funext hprod,he,hs,hτ,mul_one,mul_one]
  unfold exteriorStrain
  rw [neg_mul,neg_neg,← integral_const_mul]
  apply setIntegral_congr_fun hB
  intro x hx
  rw [exteriorProfileDensity,exteriorProfileAmplitude_eq (hU hx).1]
  ring

theorem exteriorProfile_first_moment {q : ℝ → ℝ → ℝ} {B : Set Plane} (hB : IsCompact B)
    (hq : Continuous (azimuthalVorticity q)) {ρ : ℝ} (hρ : 0<ρ)
    (hrad : ∀ y ∈ B, ρ ≤ meridionalRadius y) :
    (∫ p, (exteriorProfileWeight q p*(exteriorProfileRadius p)⁻¹) • exteriorProfileVector p
      ∂exteriorProfileMeasure B) = 0 := by
  let f := fun p : Parameter => (exteriorProfileWeight q p*(exteriorProfileRadius p)⁻¹) • exteriorProfileVector p
  have hi : Integrable f (exteriorProfileMeasure B) := by
    apply ((integrable_exteriorProfileWeight hB hq hρ hrad).norm.mul_const ρ⁻¹).mono'
      ((((measurable_exteriorProfileWeight hq).mul measurable_exteriorProfileRadius.inv).smul
        measurable_exteriorProfileVector).aestronglyMeasurable)
    refine (exteriorProfile_ae_parameters hB.measurableSet hρ hrad).mono fun p hp => ?_
    have hR := hρ.trans_le hp.1
    rw [norm_smul,norm_mul,Real.norm_eq_abs ((exteriorProfileRadius p)⁻¹),abs_of_pos (inv_pos.mpr hR)]
    exact (mul_le_of_le_one_right (by positivity) hp.2).trans
      (mul_le_mul_of_nonneg_left ((inv_le_inv₀ hR hρ).mpr hp.1) (norm_nonneg _))
  have hθ : (∫ θ in Ioc (0:ℝ) Real.pi, (2/Real.pi)*(Real.sin θ)^2*Real.cos θ) = 0 := by
    rw [← intervalIntegral.integral_of_le Real.pi_pos.le]
    simp_rw [mul_assoc]
    rw [intervalIntegral.integral_const_mul,integral_sin_sq_mul_cos]
    simp
  have hτ : (∫ t in Ioc (0:ℝ) 1, (1-2*t)) = 0 := by
    rw [← intervalIntegral.integral_of_le zero_le_one]
    let F := fun t : ℝ => t-t^2
    have hd (t : ℝ) : HasDerivAt F (1-2*t) t := by
      simpa [F] using (hasDerivAt_id t).sub ((hasDerivAt_id t).pow 2)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
      ((continuous_const.sub (continuous_const.mul continuous_id)).intervalIntegrable 0 1)]
    norm_num [F]
  ext i
  have hh := (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm hi
  change (∫ p, f p i ∂exteriorProfileMeasure B) = (∫ p, f p ∂exteriorProfileMeasure B) i at hh
  change (∫ p, f p ∂exteriorProfileMeasure B) i = 0
  rw [← hh]
  fin_cases i
  · have hpoint (p : Parameter) : f p 0 =
        (exteriorProfileDensity q p.1*p.1.1*((meridionalRadius p.1)⁻¹)^2) *
          (((2/Real.pi)*(Real.sin p.2.1)^2*Real.cos p.2.1)*(fun _ : ℝ => (1:ℝ)) p.2.2) := by
      simp [f,exteriorProfileWeight,exteriorProfileVector,exteriorProfileRadius,meridionalEmbedding_coords,PiLp.smul_apply,
        div_eq_mul_inv]
      ring
    change (∫ p, f p 0 ∂exteriorProfileMeasure B) = 0
    have he := exteriorProfile_integral_triple_mul B
      (fun y => exteriorProfileDensity q y*y.1*((meridionalRadius y)⁻¹)^2)
      (fun θ => (2/Real.pi)*(Real.sin θ)^2*Real.cos θ) (fun _ => 1)
    rw [show (fun p => f p 0) = _ from funext hpoint,he,hθ,zero_mul,mul_zero]
  · simp [f,exteriorProfileVector,meridionalEmbedding_coords,PiLp.smul_apply]
  · have hpoint (p : Parameter) : f p 2 =
        (exteriorProfileDensity q p.1*p.1.2*((meridionalRadius p.1)⁻¹)^2) *
          (((2/Real.pi)*(Real.sin p.2.1)^2)*(1-2*p.2.2)) := by
      simp [f,exteriorProfileWeight,exteriorProfileVector,exteriorProfileRadius,meridionalEmbedding_coords,PiLp.smul_apply,
        div_eq_mul_inv]
      ring
    change (∫ p, f p 2 ∂exteriorProfileMeasure B) = 0
    have he := exteriorProfile_integral_triple_mul B
      (fun y => exteriorProfileDensity q y*y.2*((meridionalRadius y)⁻¹)^2)
      (fun θ => (2/Real.pi)*(Real.sin θ)^2) (fun τ => 1-2*τ)
    rw [show (fun p => f p 2) = _ from funext hpoint,he,hτ,mul_zero,mul_zero]

private theorem exteriorProfile_normalized_denominator {x y : Plane} (hy : 0 < meridionalRadius y)
    (θ τ : ℝ) :
    meridionalRadius y^2 * exteriorUnitDenominator (exteriorProfileVector (y,θ,τ))
      ((meridionalRadius y)⁻¹ • meridionalEmbedding x) = greenDenominator x y θ τ := by
  let b := meridionalRadius y
  have hb : b^2 = y.1^2+y.2^2 := meridionalRadius_sq y
  have hr : ‖meridionalEmbedding x‖^2 = x.1^2+x.2^2 := by
    rw [exterior_embedding_norm,meridionalRadius_sq]
  have hin (w : Plane) :
      ⟪meridionalEmbedding x,meridionalEmbedding w⟫ = x.1*w.1+x.2*w.2 := by
    simp [PiLp.inner_apply,Fin.sum_univ_three,meridionalEmbedding_coords]
    change w.1*x.1+w.2*x.2 = _
    ring
  rw [exteriorUnitDenominator_eq,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hy),
    mul_pow,hr,real_inner_smul_left,exteriorProfileVector,hin]
  change b^2*(1+b⁻¹^2*(x.1^2+x.2^2)-2*(b⁻¹*(x.1*(y.1*Real.cos θ/b)+x.2*(y.2*(1-2*τ)/b)))) = _
  unfold greenDenominator verticalPairDenominator verticalPairHorizontal
  simp only [Bool.false_eq_true,if_false]
  field_simp [show b ≠ 0 from hy.ne']
  linear_combination hb

private theorem exteriorProfile_rescale_weight {x y : Plane} (hy : 0 < meridionalRadius y)
    (θ τ : ℝ) (hD : 0 ≤ greenDenominator x y θ τ) :
    (meridionalRadius y^5)⁻¹ * exteriorScaledWeight (meridionalRadius y)
      (exteriorProfileVector (y,θ,τ)) (meridionalEmbedding x) =
      greenDenominator x y θ τ^(-(5/2:ℝ)) := by
  let b := meridionalRadius y
  let D := exteriorUnitDenominator (exteriorProfileVector (y,θ,τ)) (b⁻¹ • meridionalEmbedding x)
  have heq : b^2*D = greenDenominator x y θ τ := exteriorProfile_normalized_denominator hy θ τ
  have hD' : 0 ≤ D := by
    have hh : 0 ≤ b^2*D := heq.symm ▸ hD
    exact nonneg_of_mul_nonneg_right hh (sq_pos_of_pos hy)
  rw [← heq]
  have h : (b^2)^(-(5/2:ℝ)) = (b^5)⁻¹ := by
    rw [← Real.rpow_natCast,← Real.rpow_mul hy.le]
    norm_num [Real.rpow_neg,hy.le,Real.rpow_natCast,b]; rfl
  rw [Real.mul_rpow (sq_nonneg _) hD',h]
  rfl

/-- On the positive interior observation region, the Green potential is
one half of the profile times r²z. -/
theorem exteriorProfile_eq_green_potential {q : ℝ → ℝ → ℝ} {B : Set Plane}
    (hB : IsCompact B) (hU : B ⊆ Upper) (hq : Continuous (azimuthalVorticity q))
    {ρ : ℝ} (hρ : 0<ρ) (hrad : ∀ y ∈ B, ρ ≤ meridionalRadius y) {x : Plane}
    (hx : x ∈ Upper) (hxr : meridionalRadius x < ρ) :
    (∫ y in B, exteriorProfileAmplitude q y*meridionalGreen x y) =
      (x.1^2*x.2/2)*exteriorProfile q B (meridionalEmbedding x) := by
  let Iθ := Ioc (0:ℝ) Real.pi
  let Iτ := Ioc (0:ℝ) 1
  let θμ := (volume : Measure ℝ).restrict Iθ
  let τμ := (volume : Measure ℝ).restrict Iτ
  let F := fun p : Parameter => exteriorProfileWeight q p*
    exteriorScaledWeight (exteriorProfileRadius p) (exteriorProfileVector p) (meridionalEmbedding x)
  have hm := exteriorProfile_ae_parameters hB.measurableSet hρ hrad
  obtain ⟨a,ha,ha'⟩ := exists_between ((div_lt_one₀ hρ).mpr hxr)
  have hi : Integrable F (exteriorProfileMeasure B) :=
    exteriorAverage_integrable_integrand measurable_exteriorProfileRadius measurable_exteriorProfileVector
      (measurable_exteriorProfileWeight hq) (integrable_exteriorProfileWeight hB hq hρ hrad)
      hρ hm ha' (exterior_embedding_norm x ▸ ((div_lt_iff₀ hρ).mp ha).le)
  have houter : Integrable F ((volume.restrict B).prod (θμ.prod τμ)) := hi
  change _ = (x.1^2*x.2/2)*(∫ p, F p ∂(volume.restrict B).prod (θμ.prod τμ))
  rw [integral_prod _ houter,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) hB.measurableSet,houter.prod_right_ae] with y hy hsec
  have hY : y ∈ Upper := hU hy
  have hYρ : 0 < meridionalRadius y := hρ.trans_le (hrad y hy)
  have hxy : x ≠ y := fun he => (hxr.trans_le (hrad y hy)).ne (congrArg meridionalRadius he)
  rw [meridionalGreen_eq_positive_integral hx.1 hx.2 hY.1 hY.2 hxy,integral_prod _ hsec]
  simp only [intervalIntegral.integral_of_le Real.pi_pos.le,intervalIntegral.integral_of_le zero_le_one]
  have hF (θ τ : ℝ) (hτ : τ ∈ Iτ) : F (y,θ,τ) =
      (3*y.1^2*y.2*exteriorProfileAmplitude q y*(2/Real.pi))*
        ((Real.sin θ)^2*(greenDenominator x y θ τ)^(-(5/2:ℝ))) := by
    unfold F exteriorProfileWeight exteriorProfileDensity exteriorProfileRadius
    change (3*y.1^2*y.2*(meridionalRadius y^5)⁻¹*exteriorProfileAmplitude q y*
        (2/Real.pi*(Real.sin θ)^2))*exteriorScaledWeight (meridionalRadius y)
          (exteriorProfileVector (y,θ,τ)) (meridionalEmbedding x) = _
    rw [show (3*y.1^2*y.2*(meridionalRadius y^5)⁻¹*exteriorProfileAmplitude q y*
        (2/Real.pi*(Real.sin θ)^2))*exteriorScaledWeight (meridionalRadius y)
          (exteriorProfileVector (y,θ,τ)) (meridionalEmbedding x) =
        (3*y.1^2*y.2*exteriorProfileAmplitude q y*(2/Real.pi))*
          ((Real.sin θ)^2*((meridionalRadius y^5)⁻¹*exteriorScaledWeight (meridionalRadius y)
            (exteriorProfileVector (y,θ,τ)) (meridionalEmbedding x))) by ring,
      exteriorProfile_rescale_weight hYρ θ τ
        ((sq_nonneg (meridionalRadius (x-y))).trans
          (greenDenominator_ge_distance_sq hx.1.le hx.2.le hY.1.le hY.2.le θ hτ.1.le))]
  have hinner (θ : ℝ) : (∫ τ, F (y,θ,τ) ∂τμ) =
      (3*y.1^2*y.2*exteriorProfileAmplitude q y*(2/Real.pi)) *
        ((Real.sin θ)^2*(∫ τ, (greenDenominator x y θ τ)^(-(5/2:ℝ)) ∂τμ)) := by
    rw [← integral_const_mul,← integral_const_mul]
    exact integral_congr_ae ((ae_restrict_mem (μ := volume) measurableSet_Ioc).mono fun τ hτ => hF θ τ hτ)
  simp_rw [hinner,integral_const_mul]
  change exteriorProfileAmplitude q y*
      ((3/Real.pi)*x.1^2*y.1^2*x.2*y.2*
        ∫ θ, Real.sin θ^2*∫ τ, greenDenominator x y θ τ^(-(5/2:ℝ)) ∂τμ ∂θμ) = _
  ring

end
end EulerBlowup
