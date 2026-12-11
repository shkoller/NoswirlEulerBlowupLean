import EulerBlowup.CylindricalVolume
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! Cylindrical change of variables for the three-dimensional Biot–Savart integrand. -/
namespace EulerBlowup
open Set MeasureTheory
noncomputable section
local notation "Plane" => ℝ × ℝ

private def cartesianSplit : Space ≃ᵐ ℝ × Plane :=
  ((MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 2)).trans
    ((MeasurableEquiv.refl ℝ).prodCongr MeasurableEquiv.finTwoArrow)

private theorem volume_cartesianSplit : MeasurePreserving cartesianSplit :=
  ((MeasurePreserving.id (μ := (volume : Measure ℝ))).prod (volume_preserving_finTwoArrow ℝ)).comp
    ((volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 2).comp (PiLp.volume_preserving_ofLp (Fin 3)))

private theorem integrable_horizontal_polar {f : Plane → ℝ} (hf : Integrable f) :
    IntegrableOn (fun p : Plane => p.1 * f (polarCoord.symm p)) polarCoord.target := by
  have hi := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume polarCoord.open_target.measurableSet
    (fun x _ => (hasFDerivAt_polarCoord_symm x).hasFDerivWithinAt) polarCoord.symm.injOn f).mp hf.integrableOn
  simp only [det_fderivPolarCoordSymm,smul_eq_mul] at hi
  refine hi.congr_fun ?_ polarCoord.open_target.measurableSet
  intro p hp
  exact congrArg (· * f (polarCoord.symm p)) (abs_of_pos hp.1)

private theorem integral_horizontal_polar {f : Plane → ℝ} (hf : Integrable f) :
    (∫ x, f x) = ∫ r in Ioi (0:ℝ), ∫ θ in (0:ℝ)..(2*Real.pi), r * f (r*Real.cos θ,r*Real.sin θ) := by
  have hi' := integrable_horizontal_polar hf
  rw [← integral_comp_polarCoord_symm f]
  rw [polarCoord_target,Measure.volume_eq_prod] at hi' ⊢
  simp only [smul_eq_mul]
  rw [setIntegral_prod _ hi']
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r _
  let k := fun θ => r*f (r*Real.cos θ,r*Real.sin θ)
  have hperiod : Function.Periodic k (2*Real.pi) := fun θ => by simp [k]
  have h := hperiod.intervalIntegral_add_eq (-Real.pi) 0
  rw [show -Real.pi+2*Real.pi = Real.pi by ring,zero_add,
    intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi),
    integral_Ioc_eq_integral_Ioo] at h
  exact h

private theorem cartesianSplit_cylinder (z r θ : ℝ) :
    cartesianSplit.symm (z,r*Real.cos θ,r*Real.sin θ) = cylindricalPoint (r,z) θ := by
  apply cartesianSplit.injective
  rw [cartesianSplit.apply_symm_apply]
  apply Prod.ext
  · change z = (cylindricalPoint (r,z) θ) 2
    simp [cylindricalPoint]
  · apply Prod.ext
    · change r * Real.cos θ = (cylindricalPoint (r,z) θ) 0
      simp [cylindricalPoint]
    · change r * Real.sin θ = (cylindricalPoint (r,z) θ) 1
      simp [cylindricalPoint]

/-- The angle of the observation point may be fixed at zero independently of the
source angle, which is integrated over a full turn. -/
theorem integral_cylindrical_coordinates {f : Space → ℝ} (hf : Integrable f) :
    (∫ x, f x) = ∫ z : ℝ, ∫ r in Ioi (0:ℝ), ∫ θ in (0:ℝ)..(2*Real.pi),
      r*f (cylindricalPoint (r,z) θ) := by
  let g : ℝ × Plane → ℝ := fun p => f (cartesianSplit.symm p)
  have hg := (volume_cartesianSplit.symm.integrable_comp_emb cartesianSplit.symm.measurableEmbedding).2 hf
  change Integrable g volume at hg
  have h := volume_cartesianSplit.symm.integral_comp cartesianSplit.symm.measurableEmbedding f
  change (∫ p, g p) = _ at h
  have hgp : Integrable g (volume.prod volume) := by rwa [← Measure.volume_eq_prod]
  rw [← h,Measure.volume_eq_prod,integral_prod _ hgp]
  apply integral_congr_ae
  filter_upwards [(show Integrable g (volume.prod volume) by rwa [← Measure.volume_eq_prod]).prod_right_ae] with z hz
  rw [integral_horizontal_polar hz]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r _
  apply intervalIntegral.integral_congr
  intro θ _
  apply congrArg (r * ·)
  apply congrArg f
  exact cartesianSplit_cylinder z r θ

/-- Absolute integrability survives integration over the angle. The source labels
in the resulting product measure are ordered as radius, height. -/
theorem integrable_cylindrical_angular_mean {f : Space → ℝ} (hm : Measurable f) (hi : Integrable f) :
    Integrable (fun p : Plane => ∫ θ in (0:ℝ)..(2*Real.pi), p.1*f (cylindricalPoint p θ))
      ((volume.restrict (Ioi (0:ℝ))).prod volume) := by
  let g : ℝ × Plane → ℝ := fun p => f (cartesianSplit.symm p)
  have hg : Integrable g (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (volume_cartesianSplit.symm.integrable_comp_emb cartesianSplit.symm.measurableEmbedding).2 hi
  let A := fun (p : Plane) (θ : ℝ) => p.1 * f (cylindricalPoint p θ)
  let I := Ioo (-Real.pi) Real.pi
  have heq (p : Plane) : (∫ θ in (0:ℝ)..(2*Real.pi), A p θ) = ∫ θ in I, A p θ := by
    have hp : Function.Periodic (A p) (2*Real.pi) := fun θ => by simp [A,cylindricalPoint]
    have h := hp.intervalIntegral_add_eq (-Real.pi) 0
    rw [show -Real.pi+2*Real.pi = Real.pi by ring, zero_add,
      intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi),
      integral_Ioc_eq_integral_Ioo] at h
    exact h.symm
  change Integrable (fun p => ∫ θ in (0:ℝ)..(2*Real.pi), A p θ) _
  simp_rw [heq]
  have hAm : Measurable (Function.uncurry A) := by
    refine measurable_fst.fst.mul (hm.comp ?_)
    unfold cylindricalPoint
    fun_prop
  have hAz (z : ℝ) (hz : Integrable (fun x : Plane => g (z,x))) :
      Integrable (fun p : Plane => A (p.1,z) p.2) ((volume.restrict (Ioi 0)).prod (volume.restrict I)) := by
    have h := integrable_horizontal_polar hz
    change IntegrableOn (fun p : Plane => p.1 * g (z,polarCoord.symm p)) (Ioi 0 ×ˢ I) at h
    rw [IntegrableOn,Measure.volume_eq_prod,← Measure.prod_restrict] at h
    refine h.congr (.of_forall fun p => ?_)
    change p.1*f (cartesianSplit.symm (z,p.1*Real.cos p.2,p.1*Real.sin p.2)) = _
    rw [cartesianSplit_cylinder]
  apply (integrable_prod_iff' hAm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable).2
  refine ⟨hg.prod_right_ae.mono fun z hz => (hAz z hz).integral_prod_left, ?_⟩
  apply hg.integral_norm_prod_left.mono'
  · exact (hAm.stronglyMeasurable.integral_prod_right'.norm.integral_prod_left').aestronglyMeasurable
  filter_upwards [hg.prod_right_ae] with z hz
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  calc
    _ ≤ ∫ r in Ioi (0:ℝ), ∫ θ in I, ‖A (r,z) θ‖ :=
      integral_mono_ae (hAz z hz).integral_prod_left.norm (hAz z hz).integral_norm_prod_left
        (.of_forall fun r => norm_integral_le_integral_norm _)
    _ = ∫ y : Plane, ‖g (z,y)‖ := by
      rw [← integral_comp_polarCoord_symm (fun y : Plane => ‖g (z,y)‖)]
      have hh := integrable_horizontal_polar hz.norm
      rw [polarCoord_target,Measure.volume_eq_prod] at hh ⊢
      simp only [smul_eq_mul]
      rw [setIntegral_prod _ hh]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro r hr
      apply setIntegral_congr_fun isOpen_Ioo.measurableSet
      intro θ _
      change ‖r*f (cylindricalPoint (r,z) θ)‖ =
        r*‖f (cartesianSplit.symm (z,r*Real.cos θ,r*Real.sin θ))‖
      rw [cartesianSplit_cylinder,norm_mul,Real.norm_of_nonneg (show 0 ≤ r from le_of_lt hr)]


/-- Folding the height at zero integrates the two reflected contributions on the
same open meridional quadrant. -/
theorem integral_fold_meridional_height {g : Plane → ℝ}
    (hg : Integrable g ((volume.restrict (Ioi (0:ℝ))).prod volume)) :
    (∫ z : ℝ, ∫ r in Ioi (0:ℝ), g (r,z)) =
      ∫ y in Ioi (0:ℝ) ×ˢ Ioi (0:ℝ), (g y + g (y.1,-y.2)) := by
  let ν := (volume : Measure ℝ).restrict (Ioi 0)
  let e := (MeasurableEquiv.refl ℝ).prodCongr (Homeomorph.neg ℝ).toMeasurableEquiv
  have he : MeasurePreserving e (ν.prod volume) (ν.prod volume) :=
    (MeasurePreserving.id (μ := ν)).prod (Measure.measurePreserving_neg (volume : Measure ℝ))
  have hn : Integrable (fun y : Plane => g (y.1,-y.2)) (ν.prod volume) :=
    (he.integrable_comp_emb e.measurableEmbedding).2 hg
  have hboth := (hg.add hn).integrableOn (s := (univ : Set ℝ) ×ˢ Ioi (0:ℝ))
  rw [IntegrableOn,← Measure.prod_restrict, Measure.restrict_univ] at hboth
  change Integrable (fun y : Plane => g y + g (y.1,-y.2)) (ν.prod ν) at hboth
  rw [← integral_prod_symm g hg,integral_prod g hg,Measure.volume_eq_prod,← Measure.prod_restrict,
    integral_prod _ hboth]
  apply integral_congr_ae
  filter_upwards [hg.prod_right_ae,hn.prod_right_ae] with r hr hrn
  rw [integral_add hr.integrableOn hrn.integrableOn]
  change (∫ z : ℝ, g (r,z)) = _ + ∫ z in Ioi (0:ℝ), (fun w => g (r,w)) (-z)
  rw [integral_comp_neg_Ioi 0 (fun z => g (r,z)),neg_zero,add_comm]
  exact (intervalIntegral.integral_Iic_add_Ioi hr.integrableOn hr.integrableOn).symm

end
end EulerBlowup
