import EulerBlowup.GreenDilation
import EulerBlowup.TransportedRing
import EulerBlowup.VerticalPair
import EulerBlowup.NarrowCylinder
import EulerBlowup.EulerMeridionalVolume
import EulerBlowup.MeridionalImage
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! The inverse-radius estimate against transported vorticity in the upper quadrant. -/
namespace EulerBlowup
open Set MeasureTheory Real Filter
noncomputable section
local notation "Plane" => ℝ × ℝ

private theorem radius_continuous : Continuous meridionalRadius := by
  have he : Continuous (fun x : Plane => (![x.1,x.2] : Fin 2 → ℝ)) := by
    refine continuous_pi fun i => ?_
    fin_cases i <;> simp [continuous_fst,continuous_snd]
  exact ((PiLp.continuous_toLp _ _).comp he).norm

def meridionalQuarterDisk (ρ : ℝ) : Set Plane :=
  {x | 0 < x.1 ∧ 0 < x.2 ∧ meridionalRadius x < ρ}

theorem measurableSet_meridionalQuarterDisk (ρ : ℝ) : MeasurableSet (meridionalQuarterDisk ρ) :=
  (measurableSet_lt measurable_const measurable_fst).inter
    ((measurableSet_lt measurable_const measurable_snd).inter (measurableSet_lt radius_continuous.measurable measurable_const))

lemma meridionalRadius_polarSymm {y : Plane} (hr : 0 < y.1) : meridionalRadius (polarCoord.symm y) = y.1 := by
  apply (sq_eq_sq₀ (show 0 ≤ meridionalRadius (polarCoord.symm y) from norm_nonneg _) hr.le).mp
  rw [meridionalRadius_sq]
  change (y.1*cos y.2)^2+(y.1*sin y.2)^2 = y.1^2
  linear_combination y.1^2 * Real.sin_sq_add_cos_sq y.2

lemma polarSymm_mem_meridionalQuarterDisk {ρ : ℝ} {y : Plane} (hy : y ∈ polarCoord.target) :
    polarCoord.symm y ∈ meridionalQuarterDisk ρ ↔ y ∈ Ioo 0 ρ ×ˢ Ioo 0 (π/2) := by
  obtain ⟨hr,hl,hu⟩ := show 0 < y.1 ∧ -π < y.2 ∧ y.2 < π from hy
  have hradius := meridionalRadius_polarSymm hr
  change 0 < y.1*cos y.2 ∧ 0 < y.1*sin y.2 ∧ meridionalRadius (polarCoord.symm y) < ρ ↔ _
  rw [hradius,mul_pos_iff_of_pos_left hr,mul_pos_iff_of_pos_left hr]
  constructor
  · rintro ⟨hc,hs,hh⟩
    refine ⟨⟨hr,hh⟩,lt_of_not_ge (fun h => hs.not_ge (sin_nonpos_of_nonpos_of_neg_pi_le h hl.le)),?_⟩
    exact lt_of_not_ge (fun h => hc.not_ge (cos_nonpos_of_pi_div_two_le_of_le h (by linarith [pi_pos])))
  · rintro ⟨h₁,h₂⟩
    exact ⟨cos_pos_of_mem_Ioo ⟨by linarith [h₂.1,pi_pos],h₂.2⟩,sin_pos_of_pos_of_lt_pi h₂.1 hu,h₁.2⟩

private theorem meridionalQuarterDisk_radial_integral {ρ : ℝ} (hρ : 0 < ρ) :
    (∫ x in meridionalQuarterDisk ρ, x.1/meridionalRadius x) = ρ^2/2 := by
  let S : Set Plane := Ioo 0 ρ ×ˢ Ioo 0 (π/2)
  have hS : MeasurableSet S := measurableSet_Ioo.prod measurableSet_Ioo
  have hsub : S ⊆ polarCoord.target := fun _ h =>
    ⟨h.1.1,by linarith [h.2.1,pi_pos],by linarith [h.2.2,pi_pos]⟩
  rw [← integral_indicator (measurableSet_meridionalQuarterDisk _),← integral_comp_polarCoord_symm]
  have h : (∫ y in polarCoord.target, y.1 • ((meridionalQuarterDisk ρ).indicator (fun x => x.1/meridionalRadius x) (polarCoord.symm y))) =
      ∫ y in polarCoord.target, S.indicator (fun y => y.1*cos y.2) y := by
    apply setIntegral_congr_fun polarCoord.open_target.measurableSet
    intro y hy
    change y.1 • ((meridionalQuarterDisk ρ).indicator _ (polarCoord.symm y)) = S.indicator _ y
    by_cases hm : y ∈ S
    · rw [indicator_of_mem hm,indicator_of_mem ((polarSymm_mem_meridionalQuarterDisk hy).mpr hm),smul_eq_mul]
      have hh := meridionalRadius_polarSymm hm.1.1
      rw [hh]
      change y.1*((y.1*cos y.2)/y.1)=_
      field_simp [hm.1.1.ne']
    · rw [indicator_of_notMem hm,indicator_of_notMem (fun h => hm ((polarSymm_mem_meridionalQuarterDisk hy).mp h)),smul_zero]
  rw [h,setIntegral_indicator hS,inter_eq_right.mpr hsub,Measure.volume_eq_prod]
  change (∫ y in Ioo 0 ρ ×ˢ Ioo 0 (π/2), id y.1*cos y.2 ∂volume.prod volume) = _
  rw [setIntegral_prod_mul,← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le hρ.le,
    ← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le (by positivity : 0 ≤ π/2),integral_cos]
  simp [integral_id]

private theorem meridionalQuarterDisk_radial_integrable (ρ : ℝ) :
    IntegrableOn (fun x : Plane => x.1/meridionalRadius x) (meridionalQuarterDisk ρ) := by
  have rad_nonneg (x : Plane) : 0 ≤ meridionalRadius x := norm_nonneg _
  let K : Set Plane := Icc 0 ρ ×ˢ Icc 0 ρ
  have sub : meridionalQuarterDisk ρ ⊆ K := by
    intro x hx
    have hr : x.1 ≤ meridionalRadius x := (sq_le_sq₀ hx.1.le (rad_nonneg x)).mp (by
      rw [meridionalRadius_sq]; linarith [sq_nonneg x.2])
    have hz : x.2 ≤ meridionalRadius x := (sq_le_sq₀ hx.2.1.le (rad_nonneg x)).mp (by
      rw [meridionalRadius_sq]; linarith [sq_nonneg x.1])
    exact ⟨⟨hx.1.le,hr.trans hx.2.2.le⟩,hx.2.1.le,hz.trans hx.2.2.le⟩
  have hvol : volume (meridionalQuarterDisk ρ) < ⊤ := (measure_mono sub).trans_lt ((isCompact_Icc.prod isCompact_Icc : IsCompact K).measure_lt_top)
  apply (integrableOn_const hvol.ne (C := (1:ℝ))).mono' (measurable_fst.div radius_continuous.measurable).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (measurableSet_meridionalQuarterDisk ρ)] with x hx
  have hb := meridionalRadius_pos (x := x) (fun h => (show 0 < x.1 from hx.1).ne' (by simp [h]))
  rw [Real.norm_eq_abs,abs_of_nonneg (div_nonneg hx.1.le hb.le),div_le_one hb]
  apply (sq_le_sq₀ hx.1.le hb.le).mp
  rw [meridionalRadius_sq]; linarith [sq_nonneg x.2]

/-- The part of the inverse-radius integral inside radius ρ is bounded by Qρ²/2.
On its complement each particle contributes at most 1/ρ. -/
theorem ring_inverseRadius_split {α : ℝ} (χ : RingCutoff) (hp : 0 < α) (hα : α < 1/3)
    (n : ℕ) {φ : Plane → Plane} (hc : Continuous φ)
    (hd : ∀ y ∈ upperRing α χ n, DifferentiableAt ℝ φ y) (hi : InjOn φ (upperRing α χ n))
    (hpos : ∀ y ∈ upperRing α χ n, 0 < (φ y).1 ∧ 0 < (φ y).2)
    (hj : ∀ y ∈ upperRing α χ n, (φ y).1*LinearMap.det (fderiv ℝ φ y).toLinearMap = y.1)
    {Q ρ : ℝ} (hQ : 0 ≤ Q)
    (hbound : ∀ y ∈ upperRing α χ n, -initialVorticity α χ y.1 y.2/y.1 ≤ Q) (hρ : 0 < ρ) :
    (∫ y, (meridionalRadius (φ y))⁻¹ ∂ringMeasure α χ n) ≤ Q*(ρ^2/2)+(ringMeasure α χ n).real univ/ρ := by
  let A := upperRing α χ n
  let w := ringSourceDensity α χ n
  let f := (meridionalQuarterDisk ρ).indicator (fun x => x.1/meridionalRadius x)
  let d := fun y => |LinearMap.det (fderiv ℝ φ y).toLinearMap|
  letI : (volume : Measure Plane).IsAddHaarMeasure := by rw [Measure.volume_eq_prod]; infer_instance
  have hcmp := isCompact_upperRing χ n hp hα
  have hme := measurableSet_upperRing α χ n
  have hfi : Integrable f := (meridionalQuarterDisk_radial_integrable ρ).integrable_indicator (measurableSet_meridionalQuarterDisk ρ)
  have hfpos : ∀ x, 0 ≤ f x := indicator_nonneg (fun x hx => div_nonneg hx.1.le (norm_nonneg _))
  have hcov := integral_image_eq_integral_abs_det_fderiv_smul volume hme
    (fun y hy => (hd y hy).hasFDerivAt.hasFDerivWithinAt) hi f
  have hdi := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hme
    (fun y hy => (hd y hy).hasFDerivAt.hasFDerivWithinAt) hi f).mp hfi.integrableOn
  have hdint : IntegrableOn (fun y => d y*f (φ y)) A := by simpa [d,smul_eq_mul] using hdi
  have hdc : (∫ y in A, d y*f (φ y)) ≤ ρ^2/2 := by
    calc
      _ = ∫ x in φ '' A, f x := hcov.symm
      _ ≤ ∫ x, f x := setIntegral_le_integral hfi (Eventually.of_forall hfpos)
      _ = _ := by rw [integral_indicator (measurableSet_meridionalQuarterDisk ρ),meridionalQuarterDisk_radial_integral hρ]
  have hw : Continuous w := ((Real.continuous_rpow_const hp.le).comp continuous_fst).mul
    ((χ.smooth.continuous.comp (continuous_fst.div_const _)).mul (χ.smooth.continuous.comp (continuous_snd.div_const _)))
  have hwi : IntegrableOn w A volume := hw.continuousOn.integrableOn_compact hcmp
  have hb (y : Plane) (hy : y ∈ A) : 0 < meridionalRadius (φ y) :=
    meridionalRadius_pos (x := φ y) (fun h => (hpos y hy).1.ne' (by simp [h]))
  have hin : IntegrableOn (fun y => w y*(meridionalRadius (φ y))⁻¹) A volume := (hw.continuousOn.mul ((radius_continuous.comp hc).continuousOn.inv₀ (fun y hy => (hb y hy).ne'))).integrableOn_compact hcmp
  have hest : (∫ y in A, w y*(meridionalRadius (φ y))⁻¹) ≤ ∫ y in A, Q*(d y*f (φ y))+w y*ρ⁻¹ := by
    apply setIntegral_mono_on hin ((hdint.const_mul Q).add (hwi.mul_const _)) hme
    intro y hy
    change w y*(meridionalRadius (φ y))⁻¹ ≤ Q*(d y*f (φ y))+w y*ρ⁻¹
    have hnon : 0 ≤ w y := ringSourceDensity_nonneg hy
    have hbd : w y ≤ Q*y.1 := by
      rw [show w y = -initialVorticity α χ y.1 y.2 from ringSourceDensity_eq_neg_initialVorticity hp hα hy]
      exact (div_le_iff₀ hy.1).mp (hbound y hy)
    by_cases hx : meridionalRadius (φ y) < ρ
    · have hf' : f (φ y) = (φ y).1/meridionalRadius (φ y) := indicator_of_mem (show φ y ∈ meridionalQuarterDisk ρ from ⟨(hpos y hy).1,(hpos y hy).2,hx⟩) _
      have hdet : 0 < LinearMap.det (fderiv ℝ φ y).toLinearMap := pos_of_mul_pos_right
        (show 0 < (φ y).1*LinearMap.det (fderiv ℝ φ y).toLinearMap by rw [hj y hy]; exact hy.1) (hpos y hy).1.le
      have hterm : Q*(d y*f (φ y)) = (Q*y.1)*(meridionalRadius (φ y))⁻¹ := by
        rw [hf',← hj y hy]; dsimp [d]; rw [abs_of_pos hdet]; ring
      rw [hterm]
      exact (mul_le_mul_of_nonneg_right hbd (inv_nonneg.mpr (hb y hy).le)).trans
        (le_add_of_nonneg_right (mul_nonneg hnon (inv_nonneg.mpr hρ.le)))
    · exact (mul_le_mul_of_nonneg_left (inv_anti₀ hρ (le_of_not_gt hx)) hnon).trans
        (le_add_of_nonneg_left (mul_nonneg hQ (mul_nonneg (abs_nonneg _) (hfpos _))))
  have mass : (ringMeasure α χ n).real univ = ∫ y in A, w y := by
    have h := integral_ringMeasure χ hp hα n (fun _ => (1:ℝ))
    rw [integral_const,smul_eq_mul,mul_one] at h
    exact h.trans (setIntegral_congr_fun hme fun y hy => by
      rw [mul_one]; exact (ringSourceDensity_eq_neg_initialVorticity hp hα hy).symm)
  rw [integral_ringMeasure χ hp hα n,mass]
  calc
    _ = ∫ y in A, w y*(meridionalRadius (φ y))⁻¹ := setIntegral_congr_fun hme (fun y hy => by
      rw [show w y = -initialVorticity α χ y.1 y.2 from ringSourceDensity_eq_neg_initialVorticity hp hα hy])
    _ ≤ _ := hest
    _ = Q*(∫ y in A, d y*f (φ y))+(∫ y in A, w y)/ρ := by
      rw [integral_add (hdint.const_mul Q) (hwi.mul_const _),integral_const_mul,integral_mul_const,div_eq_mul_inv]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hdc hQ) le_rfl

/-- Optimizing the preceding split gives the stronger coefficient 3/2 in the reciprocal-radius estimate. -/
theorem ring_inverseRadius_bound {α : ℝ} (χ : RingCutoff) (hp : 0 < α) (hα : α < 1/3)
    (n : ℕ) {φ : Plane → Plane} (hc : Continuous φ)
    (hd : ∀ y ∈ upperRing α χ n, DifferentiableAt ℝ φ y) (hi : InjOn φ (upperRing α χ n))
    (hpos : ∀ y ∈ upperRing α χ n, 0 < (φ y).1 ∧ 0 < (φ y).2)
    (hj : ∀ y ∈ upperRing α χ n, (φ y).1*LinearMap.det (fderiv ℝ φ y).toLinearMap = y.1)
    {Q : ℝ} (hQ : 0 < Q) (hbound : ∀ y ∈ upperRing α χ n, -initialVorticity α χ y.1 y.2/y.1 ≤ Q) :
    (∫ y, (meridionalRadius (φ y))⁻¹ ∂ringMeasure α χ n) ≤
      (3/2)*Q^(1/3:ℝ)*((ringMeasure α χ n).real univ)^(2/3:ℝ) := by
  let M := (ringMeasure α χ n).real univ
  have hM : 0 < M := lt_of_lt_of_le (by positivity [initialR_pos α hp hα n,initialZ_pos α n])
    (ringMeasure_mass_lower α χ n hp hα)
  let a := Q^(1/3:ℝ)
  let b := M^(1/3:ℝ)
  have ha : 0 < a := Real.rpow_pos_of_pos hQ _
  have hb : 0 < b := Real.rpow_pos_of_pos hM _
  have h₁ : a^3=Q := by rw [show a^3=Q^((1/3:ℝ)*3) from (Real.rpow_mul_natCast hQ.le _ _).symm]; norm_num
  have h₂ : b^3=M := by rw [show b^3=M^((1/3:ℝ)*3) from (Real.rpow_mul_natCast hM.le _ _).symm]; norm_num
  have h₃ : M^(2/3:ℝ)=b^2 := by rw [show (2/3:ℝ)=(1/3)*(↑(2:ℕ):ℝ) by norm_num]; exact Real.rpow_mul_natCast hM.le _ 2
  apply (ring_inverseRadius_split χ hp hα n hc hd hi hpos hj hQ.le hbound (div_pos hb ha)).trans_eq
  change Q*((b/a)^2/2)+M/(b/a)=(3/2)*a*M^(2/3:ℝ)
  rw [h₃,← h₁,← h₂]
  field_simp
  ring


/-- The reciprocal-radius estimate with the supremum of the prescribed specific vorticity and the
transported meridional positions. The polar integral gives coefficient 3/2. -/
theorem euler_ring_inverseRadius {α b : ℝ} (χ : RingCutoff) (hp : 0 < α) (hα : α < 1/3)
    {I : Set ℝ} {u₀ : Space → Space} {u : Space → ℝ → Space} {p : Space → ℝ → ℝ}
    {φ : Plane → ℝ → Plane} (he : ClassicalEulerOn α I u₀ u p) (hn : NoSwirlOn I u)
    (hf : IsMeridionalFlowOn I u φ) (hI : Icc 0 b ⊆ I)
    (hplane : ∀ s ∈ Icc 0 b, ∀ r : ℝ, u (meridionalEmbedding (r,0)) s 2 = 0)
    {s : ℝ} (hs : s ∈ Icc 0 b) (n : ℕ) :
    let μ := ringMeasure α χ n
    let Q := sSup ((fun y : Plane => -initialVorticity α χ y.1 y.2/y.1) '' upperRing α χ n)
    (∫ y, (meridionalRadius (φ y s))⁻¹ ∂μ) ≤ (3/2)*Q^(1/3:ℝ)*(μ.real univ)^(2/3:ℝ) := by
  let v := fun y : Plane => -initialVorticity α χ y.1 y.2/y.1
  let A := upperRing α χ n
  let Q := sSup (v '' A)
  have hb : BddAbove (v '' A) := by
    refine ⟨initialR α n^(α-1),forall_mem_image.mpr fun y hy => ?_⟩
    exact (div_le_iff₀ hy.1).mpr ((ringSourceDensity_eq_neg_initialVorticity hp hα hy) ▸
      ringSourceDensity_le_specific χ hp hα hy)
  have hbound (y : Plane) (hy : y ∈ A) : v y ≤ Q := le_csSup hb (mem_image_of_mem v hy)
  have hQ : 0 < Q := by
    by_contra! hq
    have hmass := integral_ringMeasure χ hp hα n (fun _ => (1:ℝ))
    have hzero : (∫ y in A, -initialVorticity α χ y.1 y.2 * (1:ℝ)) ≤ 0 := by
      apply integral_nonpos_of_ae
      filter_upwards [ae_restrict_mem (measurableSet_upperRing α χ n)] with y hy
      have h := (div_le_iff₀ (show 0 < y.1 from hy.1)).mp ((hbound y hy).trans hq)
      simpa only [zero_mul,mul_one] using h
    rw [integral_const,smul_eq_mul,mul_one] at hmass
    have hM : 0 < (ringMeasure α χ n).real univ := lt_of_lt_of_le (by positivity [initialR_pos α hp hα n,initialZ_pos α n])
      (ringMeasure_mass_lower α χ n hp hα)
    exact hM.not_ge (hmass.trans_le hzero)
  have hgeom := meridionalFlow_image he hn hf hs.1 ((Icc_subset_Icc_right hs.2).trans hI)
    (fun t ht => hplane t ((Icc_subset_Icc_right hs.2) ht))
  exact ring_inverseRadius_bound χ hp hα n (hf.2.1 _ (hI hs)).continuous
    (fun y _ => (hf.2.1 _ (hI hs)).differentiable one_ne_zero y) hgeom.2.1.injOn
    (fun y hy => hgeom.2.2.mapsTo ⟨hy.1,hy.2.1⟩)
    (fun y _ => euler_meridional_volume he hn hf hI y hs) hQ hbound


end
end EulerBlowup
