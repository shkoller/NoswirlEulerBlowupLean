import EulerBlowup.GreenTailStrain
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Compression-weighted area and the mass of material points in the meridional cone. -/
namespace EulerBlowup
open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
local notation "Plane" => ℝ × ℝ

/-- The positive cone kernel at a point controls the reciprocal squared radius. -/
theorem one_le_halfAxialKernel_mul_sq {x : Plane} (hz : 0 < x.2)
    (hl : 2*x.2 ≤ x.1) (hu : x.1 ≤ 4*x.2) : 1 ≤ 3*(meridionalRadius x)^2*halfAxialKernel x := by
  let b := meridionalRadius x
  have hb : 0 < b := meridionalRadius_pos (x := x) (fun h => hz.ne' (by simp [h]))
  have hr : 0 < x.1 := (by positivity : 0 < 2*x.2).trans_le hl
  have hs : b^2=x.1^2+x.2^2 := meridionalRadius_sq _
  let v := x.2/b
  have hv : 0 < v := div_pos hz hb
  have h₁ : 6/25 ≤ v := by
    rw [show v=x.2/b from rfl,le_div_iff₀ hb]
    apply nonneg_le_nonneg_of_sq_le_sq hz.le
    nlinarith only [pow_le_pow_left₀ hr.le hu 2, hs, sq_nonneg x.2]
  have h₂ : v ≤ 1/2 := by
    rw [show v=x.2/b from rfl,div_le_iff₀ hb]
    apply nonneg_le_nonneg_of_sq_le_sq (by positivity)
    nlinarith only [pow_le_pow_left₀ (by positivity : 0 ≤ 2*x.2) hl 2,hs,sq_nonneg x.2]
  have hmono := mul_nonneg (sub_nonneg.mpr h₁) (show 0 ≤ 1-v^2-v*(6/25)-(6/25)^2 by
    nlinarith only [pow_le_pow_left₀ hv.le h₂ 2,h₂])
  have hv3 : 2/9 ≤ v*(1-v^2) := by nlinarith only [hmono]
  have heq : 3*b^2*halfAxialKernel x = 9/2*(v*(1-v^2)) := by
    change 3*b^2*((3/2:ℝ)*x.1^2*x.2/b^5)=_
    dsimp [v]
    rw [show x.1^2=b^2-x.2^2 by linarith only [hs]]
    field_simp; ring
  rw [show meridionalRadius x=b from rfl,heq]
  linarith only [hv3]

private theorem weighted_radius_moment {X : Type*} [MeasurableSpace X] (ν : Measure X) [IsFiniteMeasure ν]
    {B : X → ℝ} (hB : Integrable B ν) (hB₀ : 0 ≤ᵐ[ν] B) {ρ E : ℝ}
    (hρ : 0 < ρ)
    (htail : ∀ t : ℝ, ρ^2 < t → ν.real {x | t ≤ B x} ≤ 7*t^(-(5/4:ℝ))*E) :
    (∫ x, B x ∂ν) ≤ ρ^2*ν.real univ+28*ρ^(-(1/2:ℝ))*E := by
  let f := fun t : ℝ => ν.real {x | t ≤ B x}
  have hn (t : ℝ) : 0 ≤ f t := ENNReal.toReal_nonneg
  have hm : Antitone f := fun _ _ hab => measureReal_mono (fun _ h => hab.trans h)
  have hF (t : ℝ) : f t ≤ ν.real univ := measureReal_mono (subset_univ _)
  have hp : 0 < ρ^2 := sq_pos_of_pos hρ
  have a : IntegrableOn f (Ioc 0 (ρ^2)) volume := by
    apply (integrableOn_const measure_Ioc_lt_top.ne (C := ν.real univ)).mono' hm.measurable.aestronglyMeasurable
    exact Eventually.of_forall fun t => by rw [Real.norm_eq_abs,abs_of_nonneg (hn t)]; exact hF t
  have b := ((integrableOn_Ioi_rpow_of_lt (by norm_num : -(5/4:ℝ) < -1) hp).const_mul (7*E))
  have d : IntegrableOn f (Ioi (ρ^2)) volume := by
    apply b.mono' hm.measurable.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := ρ^2))] with t ht
    rw [Real.norm_eq_abs,abs_of_nonneg (hn t)]
    exact (htail t ht).trans_eq (by ring)
  have hsmall := setIntegral_mono_on a (integrableOn_const measure_Ioc_lt_top.ne (C := ν.real univ))
    measurableSet_Ioc (fun t _ => hF t)
  have hlarge := setIntegral_mono_on d b measurableSet_Ioi (fun t ht => (htail t ht).trans_eq (by ring))
  rw [integral_const,Measure.real,Measure.restrict_apply_univ,Real.volume_Ioc,ENNReal.toReal_ofReal (by linarith : 0 ≤ ρ^2-0),sub_zero,smul_eq_mul] at hsmall
  rw [integral_const_mul,integral_Ioi_rpow_of_lt (by norm_num) hp] at hlarge
  have hpow : (ρ^2)^(-(5/4:ℝ)+1)=ρ^(-(1/2:ℝ)) := by rw [← Real.rpow_natCast_mul hρ.le]; norm_num
  rw [hpow] at hlarge
  rw [hB.integral_eq_integral_meas_le hB₀]
  have hset : Ioi (0:ℝ) = Ioc 0 (ρ^2) ∪ Ioi (ρ^2) := by
    ext t; simp only [mem_Ioi,mem_union,mem_Ioc]; constructor
    · intro h; by_cases ht : t ≤ ρ^2
      · exact Or.inl ⟨h,ht⟩
      · exact Or.inr (lt_of_not_ge ht)
    · rintro (h|h); exact h.1; exact hp.trans h
  rw [hset,setIntegral_union (disjoint_left.mpr (fun t ht ht' => ht'.not_ge ht.2)) measurableSet_Ioi a d]
  exact add_le_add hsmall (hlarge.trans_eq (by ring))

/-- The mass of the labels satisfying the angular inequalities at time s,
with the coefficients 3 and 84 of the manuscript. -/
theorem euler_ring_cone_mass {α b s : ℝ} (χ : RingCutoff) (hp : 0 < α) (hα : α < 1/3) (n : ℕ)
    {I : Set ℝ} {u₀ : Space → Space} {u : Space → ℝ → Space} {p : Space → ℝ → ℝ}
    {φ : Plane → ℝ → Plane} (he : ClassicalEulerOn α I u₀ u p) (hn : NoSwirlOn I u)
    (hf : IsMeridionalFlowOn I u φ) (hI : Icc 0 b ⊆ I) (hs : s ∈ Icc 0 b)
    (hplane : ∀ t ∈ Icc 0 b, ∀ r : ℝ, u (meridionalEmbedding (r,0)) t 2 = 0)
    {ρ : ℝ} (hρ : 0 < ρ) :
    let μ := ringMeasure α χ n
    μ.real {Y | 2*(φ Y s).2 ≤ (φ Y s).1 ∧ (φ Y s).1 ≤ 4*(φ Y s).2} ≤
      3*ρ^2*(-labelStrain (ringMeasure α χ) φ n s/2) +
      84*ρ^(-(1/2:ℝ))*Real.sqrt (2*Real.pi*(∫ Y, ∫ Y', meridionalGreen (φ Y s) (φ Y' s) ∂μ ∂μ)) := by
  let μ := ringMeasure α χ n
  letI := ringMeasure_isFiniteMeasure α χ n hp hα
  let K := fun Y => halfAxialKernel (φ Y s)
  let B := fun Y => meridionalRadius (φ Y s)^2
  let ν := μ.withDensity (fun Y => ENNReal.ofReal (K Y))
  let C := {Y | 2*(φ Y s).2 ≤ (φ Y s).1 ∧ (φ Y s).1 ≤ 4*(φ Y s).2}
  let E := Real.sqrt (2*Real.pi*(∫ Y, ∫ Y', meridionalGreen (φ Y s) (φ Y' s) ∂μ ∂μ))
  have hc := (hf.2.1 s (hI hs)).continuous
  have hBcont : Continuous B := (continuous_meridionalRadius.comp hc).pow 2
  have hC : MeasurableSet C := (measurableSet_le (hc.snd.const_mul 2).measurable hc.fst.measurable).inter
    (measurableSet_le hc.fst.measurable (hc.snd.const_mul 4).measurable)
  have hkmeas : Measurable K := by
    unfold K halfAxialKernel
    exact (((hc.fst.measurable.pow_const 2).const_mul _).mul hc.snd.measurable).div
      ((continuous_meridionalRadius.comp hc).measurable.pow_const 5)
  have hmem := ringMeasure_ae_mem_upperRing α χ n
  have hpos (y) (hy : y ∈ upperRing α χ n) :=
    meridionalFlow_positive_quadrant he hn hf hI hplane hs hy.1 hy.2.1
  have hk : Integrable K μ := by
    simpa only [K,halfAxialKernel_eq_axialKernel,div_eq_mul_inv] using
      (transportedRing_label_kernel_integrable χ hp hα n hc.continuousOn
        (fun y hy => (hpos y hy).2)).mul_const ((2:ℝ)⁻¹)
  have hk₀ : ∀ᵐ y ∂μ, 0 ≤ K y := hmem.mono fun y hy => by
    unfold K halfAxialKernel
    have hz := (hpos y hy).2
    have hb : 0 ≤ meridionalRadius (φ y s) := norm_nonneg _
    positivity
  have hset (S : Set Plane) (hS : MeasurableSet S) :
      ν S = ENNReal.ofReal (∫ y in S, K y ∂μ) := by
    rw [show ν S = _ from withDensity_apply _ hS]
    exact (ofReal_integral_eq_lintegral_ofReal hk.integrableOn (ae_restrict_of_ae hk₀)).symm
  letI : IsFiniteMeasure ν := ⟨by rw [hset _ MeasurableSet.univ]; exact ENNReal.ofReal_lt_top⟩
  have hreal (S : Set Plane) (hS : MeasurableSet S) :
      ν.real S = ∫ y in S, K y ∂μ := by
    rw [Measure.real,hset _ hS,ENNReal.toReal_ofReal (integral_nonneg_of_ae (ae_restrict_of_ae hk₀))]
  obtain ⟨a,ha⟩ := (isCompact_upperRing χ n hp hα).exists_bound_of_continuousOn hBcont.continuousOn
  have hνmem : ∀ᵐ y ∂ν, y ∈ upperRing α χ n := (withDensity_absolutelyContinuous μ _).ae_le hmem
  have hbi : Integrable B ν := (integrable_const a).mono' hBcont.aestronglyMeasurable
    (hνmem.mono fun y hy => ha y hy)
  have hprod : Integrable (fun y => K y*B y) μ := by
    apply (hk.norm.mul_const a).mono' ((hkmeas.mul hBcont.measurable).aestronglyMeasurable)
    filter_upwards [hmem] with y hy
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (ha y hy) (norm_nonneg _)
  have htail (t : ℝ) (ht : ρ^2 < t) :
      ν.real {y | t ≤ B y} ≤ 7*t^(-(5/4:ℝ))*E := by
    have hp' : 0 < t := (sq_nonneg ρ).trans_lt ht
    have hS : {y | t ≤ B y} = {y | Real.sqrt t ≤ meridionalRadius (φ y s)} := by
      ext y
      simp only [mem_setOf_eq, B, Real.sqrt_le_iff]
      exact ⟨fun h => ⟨norm_nonneg _, h⟩, And.right⟩
    rw [hreal _ (measurableSet_le measurable_const hBcont.measurable),hS]
    have hh := euler_ring_tail_strain_le χ hp hα n he hn hf hI hs hplane (Real.sqrt_pos.mpr hp')
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul hp'.le] at hh
    convert hh using 1 <;> norm_num [E,K,μ,Real.sqrt_eq_rpow]
  have hmoment := weighted_radius_moment ν hbi (Eventually.of_forall fun y => sq_nonneg _) hρ htail
  have hmass : ν.real univ = -labelStrain (ringMeasure α χ) φ n s/2 := by
    rw [hreal _ MeasurableSet.univ,Measure.restrict_univ]
    simp only [K, halfAxialKernel_eq_axialKernel, labelStrain, neg_neg, integral_div, μ]
  have hw : (∫ y, B y ∂ν) = ∫ y, K y*B y ∂μ := by
    rw [show ν=μ.withDensity (fun Y => ENNReal.ofReal (K Y)) from rfl,
      integral_withDensity_eq_integral_toReal_smul hkmeas.ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    exact integral_congr_ae (hk₀.mono fun y hy => by simp only [ENNReal.toReal_ofReal hy,smul_eq_mul])
  rw [hw,hmass] at hmoment
  have hcone : μ.real C ≤ 3*(∫ y, K y*B y ∂μ) := by
    rw [← integral_const_mul, ← setIntegral_one_eq_measureReal, ← integral_indicator hC]
    apply integral_mono_ae ((integrable_const (1:ℝ)).indicator hC) (hprod.const_mul 3)
    filter_upwards [hmem,hk₀] with y hy hky
    by_cases h : y ∈ C
    · rw [indicator_of_mem h]
      exact (one_le_halfAxialKernel_mul_sq (hpos y hy).2 h.1 h.2).trans_eq (by dsimp [K,B]; ring)
    · rw [indicator_of_notMem h]
      exact mul_nonneg (by norm_num) (mul_nonneg hky (sq_nonneg _))
  change μ.real C ≤ 3*ρ^2*(-labelStrain (ringMeasure α χ) φ n s/2)+84*ρ^(-(1/2:ℝ))*E
  linarith only [hmoment,hcone]

end
end EulerBlowup
