import EulerBlowup.NewtonMass
import Mathlib.MeasureTheory.Integral.Prod

/-! The Cartesian volume element for functions of cylindrical radius and height. -/
namespace EulerBlowup
open MeasureTheory Set Metric
noncomputable section
private abbrev Horizontal := EuclideanSpace ℝ (Fin 2)

private def splitHeight : Space ≃ᵐ ℝ × Horizontal :=
  ((MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 2)).trans
    ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)))

private theorem measurePreserving_splitHeight : MeasurePreserving splitHeight := by
  exact ((MeasurePreserving.id (μ := (volume : Measure ℝ))).prod (PiLp.volume_preserving_toLp (Fin 2))).comp
    ((volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 2).comp (PiLp.volume_preserving_ofLp (Fin 3)))

private theorem splitHeight_z (x : Space) : (splitHeight x).1 = x 2 := rfl

private theorem splitHeight_r (x : Space) : ‖(splitHeight x).2‖ = cylindricalRadius x := by
  rw [← Real.sqrt_sq (norm_nonneg _),EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two]
  rfl

/-- Integration on the infinite cylinder of radius ρ separates its horizontal area
from an integrable function of height. -/
theorem integral_cylinder_height {ρ : ℝ} (hρ : 0 ≤ ρ) {f : ℝ → ℝ}
    (hf : Integrable f) :
    Integrable (fun x : Space => if cylindricalRadius x ≤ ρ then f (x 2) else 0) ∧
    (∫ x : Space, if cylindricalRadius x ≤ ρ then f (x 2) else 0) =
      (∫ z, f z) * (ρ^2 * Real.pi) := by
  let g := (closedBall (0 : Horizontal) ρ).indicator (fun _ => (1 : ℝ))
  have hg : Integrable g :=
    (integrableOn_const (isCompact_closedBall (0 : Horizontal) ρ).measure_ne_top).integrable_indicator
      measurableSet_closedBall
  have hprod := hf.mul_prod hg
  have he : (fun x : Space => if cylindricalRadius x ≤ ρ then f (x 2) else 0) =
      (fun p : ℝ × Horizontal => f p.1 * g p.2) ∘ splitHeight := by
    funext x
    simp [g, Set.indicator, mem_closedBall, dist_zero_right,
      splitHeight_z, splitHeight_r, mul_ite]
  rw [he]
  constructor
  · apply (measurePreserving_splitHeight.integrable_comp_emb splitHeight.measurableEmbedding).mpr
    simpa only [Measure.volume_eq_prod] using hprod
  · change (∫ x : Space, (fun p : ℝ × Horizontal => f p.1 * g p.2) (splitHeight x)) = _
    rw [measurePreserving_splitHeight.integral_comp splitHeight.measurableEmbedding (fun p : ℝ × Horizontal => f p.1 * g p.2),
      Measure.volume_eq_prod, integral_prod_mul]
    congr 1
    rw [show (∫ y, g y) = volume.real (closedBall (0 : Horizontal) ρ) by
      simp only [g, integral_indicator_const _ measurableSet_closedBall, smul_eq_mul, mul_one]]
    simp [Measure.real, ENNReal.toReal_ofReal hρ, ENNReal.toReal_ofReal Real.pi_pos.le]

/-- Integration in the horizontal Euclidean plane gives the factor `2π r`. -/
theorem integral_cylindricalRadius_height {f : ℝ → ℝ → ℝ}
    (hi : Integrable (fun x : Space => f (cylindricalRadius x) (x 2)) volume) :
    (∫ x : Space, f (cylindricalRadius x) (x 2)) =
      2 * Real.pi * ∫ z : ℝ, ∫ r in Ioi (0:ℝ), r * f r z := by
  let g := fun p : ℝ × Horizontal => f ‖p.2‖ p.1
  have heq : (fun x : Space => f (cylindricalRadius x) (x 2)) = g ∘ splitHeight := by
    funext x; simp [g,splitHeight_r,splitHeight_z]
  rw [heq] at hi ⊢
  have hg := (measurePreserving_splitHeight.integrable_comp_emb splitHeight.measurableEmbedding).mp hi
  change (∫ x : Space, g (splitHeight x)) = _
  rw [measurePreserving_splitHeight.integral_comp splitHeight.measurableEmbedding]
  rw [Measure.volume_eq_prod,integral_prod _ hg,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  change (∫ y : Horizontal, (fun r : ℝ => f r z) ‖y‖) = _
  rw [integral_fun_norm_addHaar (volume : Measure Horizontal) (fun r => f r z)]
  simp [Measure.real,smul_eq_mul,nsmul_eq_mul, ENNReal.toReal_ofReal Real.pi_pos.le, mul_assoc]

/-- Absolute convergence in cylindrical coordinates, including the radial volume factor. -/
theorem integrable_cylindricalRadius_height {f : ℝ → ℝ → ℝ}
    (hm : Measurable (Function.uncurry f))
    (hi : Integrable (fun x : Space => f (cylindricalRadius x) (x 2)) volume) :
    Integrable (fun p : ℝ × ℝ => p.1 * f p.1 p.2)
      ((volume.restrict (Ioi (0:ℝ))).prod volume) := by
  let g := fun p : ℝ × Horizontal => f ‖p.2‖ p.1
  have heq : (fun x : Space => f (cylindricalRadius x) (x 2)) = g ∘ splitHeight := by
    funext x; simp [g,splitHeight_r,splitHeight_z]
  rw [heq] at hi
  have hg := (measurePreserving_splitHeight.integrable_comp_emb splitHeight.measurableEmbedding).mp hi
  rw [Measure.volume_eq_prod] at hg
  apply (integrable_prod_iff' (measurable_fst.mul hm).aestronglyMeasurable).mpr
  constructor
  · filter_upwards [hg.prod_right_ae] with z hz
    have h := (integrable_fun_norm_addHaar (volume : Measure Horizontal) (f := fun r => f r z)).mp hz
    simpa using h
  · have h := hg.integral_norm_prod_left.mul_const (2 * Real.pi)⁻¹
    apply h.congr
    filter_upwards with z
    change (∫ y : Horizontal, (fun r : ℝ => ‖f r z‖) ‖y‖) * (2 * Real.pi)⁻¹ = _
    rw [integral_fun_norm_addHaar (volume : Measure Horizontal) (fun r => ‖f r z‖)]
    simp [Measure.real,smul_eq_mul,nsmul_eq_mul,ENNReal.toReal_ofReal Real.pi_pos.le]
    have hnorm : (∫ r in Ioi (0:ℝ), |r| * |f r z|) = ∫ r in Ioi (0:ℝ), r * |f r z| := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro r hr
      exact congrArg (· * |f r z|) (abs_of_pos hr)
    rw [hnorm]
    field_simp

/-- Folding an even integrand in the vertical coordinate gives `4π` on the
open positive quadrant. -/
theorem integral_cylindricalRadius_height_even {f : ℝ → ℝ → ℝ}
    (hi : Integrable (fun x : Space => f (cylindricalRadius x) (x 2)) volume)
    (he : ∀ r z : ℝ, f r (-z) = f r z) :
    (∫ x : Space, f (cylindricalRadius x) (x 2)) =
      4 * Real.pi * ∫ z in Ioi (0:ℝ), ∫ r in Ioi (0:ℝ), r * f r z := by
  rw [integral_cylindricalRadius_height hi]
  let g := fun z => ∫ r in Ioi (0:ℝ), r * f r z
  have heq : (fun z => g |z|) = g := by
    funext z; by_cases hz : 0 ≤ z
    · rw [abs_of_nonneg hz]
    · simp [g,abs_of_neg (lt_of_not_ge hz),he]
  have h := integral_comp_abs (f := g)
  rw [heq] at h
  change 2 * Real.pi * (∫ z, g z) = 4 * Real.pi * ∫ z in Ioi (0:ℝ), g z
  rw [h]; ring

end
end EulerBlowup
