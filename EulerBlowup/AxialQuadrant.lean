import EulerBlowup.CylindricalIntegral
import EulerBlowup.AxialKernel

/-! The axial strain integral on the upper meridional quadrant, with its normalization. -/
namespace EulerBlowup
open Set MeasureTheory
noncomputable section

theorem norm_pow_five_cylindrical (x : Space) :
    ‖x‖^5 = (cylindricalRadius x ^2 + x 2 ^2) ^ (5/2:ℝ) := by
  have h : cylindricalRadius x ^2 + x 2 ^2 = ‖x‖^2 := by
    simp [cylindricalRadius,Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _)),
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  rw [h,← Real.rpow_natCast_mul (norm_nonneg x)]
  norm_num

/-- The azimuthal integral gives `2π` and odd reflection gives another factor two.
These cancel the Biot–Savart normalization at the axis. -/
theorem axial_strain_integral_quadrant {q : ℝ → ℝ → ℝ}
    (ho : ∀ r z, q r (-z) = -q r z)
    (hi : Integrable (fun x : Space =>
      x 2 * cylindricalRadius x * q (cylindricalRadius x) (x 2) / ‖x‖^5) volume) :
    3 / (4 * Real.pi) * (∫ x : Space,
      x 2 * cylindricalRadius x * q (cylindricalRadius x) (x 2) / ‖x‖^5) =
      ∫ z in Ioi (0:ℝ), ∫ r in Ioi (0:ℝ), axialKernel r z * q r z := by
  let f := fun r z : ℝ => z * r * q r z / (r^2+z^2)^(5/2:ℝ)
  have heq (x : Space) : x 2 * cylindricalRadius x * q (cylindricalRadius x) (x 2) / ‖x‖^5 =
      f (cylindricalRadius x) (x 2) := by rw [norm_pow_five_cylindrical]
  simp only [heq] at hi ⊢
  have h := integral_cylindricalRadius_height_even hi (fun r z => by dsimp [f]; rw [ho]; ring_nf)
  rw [h,← mul_assoc,show 3/(4*Real.pi)*(4*Real.pi) = 3 by field_simp,← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro z _
  change 3 * (∫ r in Ioi (0:ℝ), r * f r z) = _
  rw [← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r _
  unfold f axialKernel
  ring

end
end EulerBlowup
