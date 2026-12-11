import EulerBlowup.ActiveMass
import EulerBlowup.InitialSupport
import EulerBlowup.TransportedRing

/-! Section 6a. The transported labels in a narrow cylinder have small vorticity measure. -/
namespace EulerBlowup
open Set MeasureTheory Filter
noncomputable section
local notation "Plane" => ℝ × ℝ

/-- The initial vorticity per unit cylindrical volume on a single upper vortex ring. -/
theorem ringSourceDensity_le_specific {α : ℝ} (χ : RingCutoff) (hp : 0 < α) (hα : α < 1/3)
    {n : ℕ} {Y : Plane} (hy : Y ∈ upperRing α χ n) :
    ringSourceDensity α χ n Y ≤ initialR α n^(α-1)*Y.1 := by
  have hR := initialR_pos α hp hα n
  have hpow := Real.rpow_le_rpow_of_nonpos hR (upperRing_radial_bounds hp hα hy).1.le
    (show α-1 ≤ 0 by linarith)
  calc
    _ ≤ Y.1^α := mul_le_of_le_one_right (Real.rpow_nonneg hy.1.le _)
      (mul_le_one₀ (χ.le_one _) (χ.nonneg _) (χ.le_one _))
    _ = Y.1^(α-1)*Y.1 := by rw [Real.rpow_sub_one hy.1.ne',div_mul_cancel₀ _ hy.1.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_right hpow hy.1.le

/-- The Jacobian identity alone transports the upper bound on the specific vorticity.
It applies to every measurable selection of labels whose image lies in the rectangle. -/
theorem ringMeasure_le_cylinder_volume {α : ℝ} (χ : RingCutoff) (hp : 0 < α) (hα : α < 1/3)
    (n : ℕ) {φ : Plane → Plane} {D : Set Plane} (hm : MeasurableSet D) {a b : ℝ}
    (hd : ∀ y ∈ upperRing α χ n, DifferentiableAt ℝ φ y) (hinj : InjOn φ (upperRing α χ n))
    (hr : ∀ y ∈ upperRing α χ n, 0 < (φ y).1)
    (hj : ∀ y ∈ upperRing α χ n, (φ y).1 * LinearMap.det (fderiv ℝ φ y).toLinearMap = y.1)
    (hrect : MapsTo φ (D ∩ upperRing α χ n) (Icc 0 a ×ˢ Icc 0 b)) :
    (ringMeasure α χ n).real D ≤ initialR α n^(α-1) * ∫ x : Plane in Icc 0 a ×ˢ Icc 0 b, x.1 := by
  letI : (volume : Measure Plane).IsAddHaarMeasure := by rw [Measure.volume_eq_prod]; infer_instance
  let V := D ∩ upperRing α χ n
  let c := initialR α n^(α-1)
  have hc : 0 ≤ c := Real.rpow_nonneg (initialR_pos α hp hα n).le _
  have hmV : MeasurableSet V := hm.inter (measurableSet_upperRing ..)
  have hsrc : IntegrableOn (fun y : Plane => c*y.1) V := by
    apply ((continuous_const.mul continuous_fst).continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).mono_set
    intro y hy
    obtain ⟨r,R⟩ := upperRing_radial_bounds hp hα hy.2
    obtain ⟨z,Z⟩ := upperRing_axial_bounds hy.2
    exact ⟨⟨r.le,R.le⟩,⟨z.le,Z.le⟩⟩
  have hnn : 0 ≤ᵐ[volume.restrict V] (fun y : Plane => c*y.1) :=
    (ae_restrict_mem hmV).mono fun _ h => mul_nonneg hc h.2.1.le
  have hmass : (ringMeasure α χ n).real D ≤ ∫ y in V, c*y.1 := by
    change ((ringMeasure α χ n) D).toReal ≤ _
    rw [ringMeasure_apply _ _ _ hm]
    have he := ofReal_integral_eq_lintegral_ofReal hsrc hnn
    have hle : (∫⁻ y in V, ENNReal.ofReal (ringSourceDensity α χ n y)) ≤
        ENNReal.ofReal (∫ y in V, c*y.1) := by
      rw [he]
      exact setLIntegral_mono' hmV (fun y hy => ENNReal.ofReal_le_ofReal (ringSourceDensity_le_specific χ hp hα hy.2))
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq
      (ENNReal.toReal_ofReal (integral_nonneg_of_ae hnn))
  have heq : (∫ y in V, y.1) = ∫ x in φ '' V, x.1 := by
    rw [integral_image_eq_integral_abs_det_fderiv_smul volume hmV
      (fun y hy => (hd y hy.2).hasFDerivAt.hasFDerivWithinAt) (hinj.mono inter_subset_right) Prod.fst]
    apply setIntegral_congr_fun hmV
    intro y hy
    have hj' := hj y hy.2
    have hpos := hr y hy.2
    have hdpos : 0 < LinearMap.det (fderiv ℝ φ y).toLinearMap :=
      pos_of_mul_pos_right (hj' ▸ hy.2.1 : 0 < (φ y).1 * LinearMap.det (fderiv ℝ φ y).toLinearMap) hpos.le
    simpa [abs_of_pos hdpos,smul_eq_mul,mul_comm] using hj'.symm
  have htgt : IntegrableOn (fun x : Plane => x.1) (Icc 0 a ×ˢ Icc 0 b) :=
    continuous_fst.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hle := setIntegral_mono_set (s := φ '' V) htgt
    ((ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)).mono (fun _ h => h.1.1))
    (Eventually.of_forall (fun _ hx => image_subset_iff.mpr hrect hx))
  rw [integral_const_mul, heq] at hmass
  exact hmass.trans (mul_le_mul_of_nonneg_left hle hc)

theorem narrow_cylinder_mass {α : ℝ} (χ : RingCutoff) (hp : 0 < α) (hα : α < 1/3)
    (n : ℕ) {φ : Plane → Plane} (hm : Measurable φ) {J : ℝ} (hJ : 0 < J)
    (hd : ∀ y ∈ upperRing α χ n, DifferentiableAt ℝ φ y) (hinj : InjOn φ (upperRing α χ n))
    (hpos : ∀ y ∈ upperRing α χ n, 0 < (φ y).1 ∧ 0 < (φ y).2)
    (hj : ∀ y ∈ upperRing α χ n, (φ y).1 * LinearMap.det (fderiv ℝ φ y).toLinearMap = y.1) :
    (ringMeasure α χ n).real {y | (φ y).2 ≤ 24 * initialZ α n * J^2 ∧ (φ y).1 < initialR α n / (32*J)} ≤
      3/256 * initialR α n^(1+α) * initialZ α n := by
  let a := initialR α n / (32*J)
  let b := 24 * initialZ α n * J^2
  have ha : 0 ≤ a := div_nonneg (initialR_pos α hp hα n).le (by positivity)
  have hb : 0 ≤ b := mul_nonneg (mul_nonneg (by norm_num) (initialZ_pos α n).le) (sq_nonneg _)
  have h := ringMeasure_le_cylinder_volume χ hp hα n (a := a) (b := b)
    ((measurableSet_le hm.snd measurable_const).inter (measurableSet_lt hm.fst measurable_const))
    hd hinj (fun y hy => (hpos y hy).1) hj
    (fun y hy => ⟨⟨(hpos y hy.2).1.le, hy.1.2.le⟩, ⟨(hpos y hy.2).2.le,hy.1.1⟩⟩)
  rw [← narrow_cylinder_integral (initialR_pos α hp hα n) hJ]
  apply h.trans_eq
  congr 1
  have hi : IntegrableOn (fun x : Plane => x.1) (Icc 0 a ×ˢ Icc 0 b) :=
    continuous_fst.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  rw [IntegrableOn,Measure.volume_eq_prod,← Measure.prod_restrict] at hi
  rw [Measure.volume_eq_prod,← Measure.prod_restrict,integral_prod_symm _ hi]
  simp only [integral_Icc_eq_integral_Ioc,intervalIntegral.integral_of_le ha,intervalIntegral.integral_of_le hb,b,a]

end
end EulerBlowup
