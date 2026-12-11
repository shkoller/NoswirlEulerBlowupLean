import EulerBlowup.NarrowCylinder
import EulerBlowup.MeridionalImage
import EulerBlowup.EulerMeridionalVolume

/-! Local comparison of the transported upper-ring measure with meridional area. -/
namespace EulerBlowup
open Set MeasureTheory Filter
open scoped ENNReal
noncomputable section
local notation "Plane" => ℝ × ℝ

theorem ringMeasure_map_restrict_radius_le {α : ℝ} (χ : RingCutoff) (hp : 0 < α) (hα : α < 1/3)
    (n : ℕ) {φ : Plane → Plane} (hc : Continuous φ)
    (hd : ∀ y ∈ upperRing α χ n, DifferentiableAt ℝ φ y) (hi : InjOn φ (upperRing α χ n))
    (hr : ∀ y ∈ upperRing α χ n, 0 < (φ y).1)
    (hj : ∀ y ∈ upperRing α χ n, (φ y).1*LinearMap.det (fderiv ℝ φ y).toLinearMap = y.1)
    {Q D : ℝ} (hQ : 0 ≤ Q)
    (hbound : ∀ y ∈ upperRing α χ n, -initialVorticity α χ y.1 y.2/y.1 ≤ Q) :
    ((ringMeasure α χ n).map φ).restrict {x | x.1 ≤ D} ≤ ENNReal.ofReal (Q*D) • volume := by
  let A := upperRing α χ n
  letI : (volume : Measure Plane).IsAddHaarMeasure := by rw [Measure.volume_eq_prod]; infer_instance
  apply Measure.le_iff.mpr
  intro S hS
  let B := (φ ⁻¹' (S ∩ {x | x.1 ≤ D})) ∩ A
  have hM : MeasurableSet (S ∩ {x : Plane | x.1 ≤ D}) :=
    hS.inter (measurableSet_le measurable_fst measurable_const)
  have hB : MeasurableSet B := (hc.measurable hM).inter (measurableSet_upperRing α χ n)
  have hsub : B ⊆ A := inter_subset_right
  have hcov := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hB
    (fun y hy => (hd y (hsub hy)).hasFDerivAt.hasFDerivWithinAt) (hi.mono hsub) (fun _ => (1:ℝ≥0∞))
  simp only [mul_one,lintegral_const,Measure.restrict_apply_univ,one_mul] at hcov
  rw [Measure.restrict_apply hS,Measure.map_apply hc.measurable hM,ringMeasure,
      withDensity_apply _ (hc.measurable hM),Measure.restrict_restrict (hc.measurable hM),Measure.smul_apply,smul_eq_mul]
  change (∫⁻ y in B, ENNReal.ofReal (ringSourceDensity α χ n y)) ≤ _
  calc
    _ ≤ ∫⁻ y in B, ENNReal.ofReal (Q*D)*ENNReal.ofReal |LinearMap.det (fderiv ℝ φ y).toLinearMap| := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hB] with y hy
      have hyA := hsub hy
      have hyd : (φ y).1 ≤ D := hy.1.2
      have hdet := pos_of_mul_pos_right (show 0 < (φ y).1*LinearMap.det (fderiv ℝ φ y).toLinearMap by rw [hj y hyA]; exact hyA.1) (hr y hyA).le
      rw [abs_of_pos hdet,← ENNReal.ofReal_mul (mul_nonneg hQ ((hr y hyA).le.trans hyd))]
      apply ENNReal.ofReal_le_ofReal
      rw [ringSourceDensity_eq_neg_initialVorticity hp hα hyA]
      calc
        _ ≤ Q*y.1 := (div_le_iff₀ hyA.1).mp (hbound y hyA)
        _ = Q*(φ y).1*LinearMap.det (fderiv ℝ φ y).toLinearMap := by rw [mul_assoc,hj y hyA]
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hyd hQ) hdet.le
    _ = ENNReal.ofReal (Q*D)*volume (φ '' B) := by rw [lintegral_const_mul',← hcov]; exact ENNReal.ofReal_ne_top
    _ ≤ _ := mul_le_mul_right (measure_mono (show φ '' B ⊆ S from fun _ ⟨_,hy,he⟩ => he ▸ hy.1.1)) _

end
end EulerBlowup
