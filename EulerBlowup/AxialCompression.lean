import EulerBlowup.AxialBiotSavart
import EulerBlowup.AxialQuadrant

/-! The signed upper-quadrant strain formula for compact Hölder azimuthal vorticity. -/
namespace EulerBlowup
open Set MeasureTheory
noncomputable section

theorem axialDensity_eq_quotient (q : ℝ → ℝ → ℝ) (y : Space) :
    y 2 * ‖y‖ ^ (-5:ℝ) * (cylindricalRadius y * q (cylindricalRadius y) (y 2)) =
      y 2 * cylindricalRadius y * q (cylindricalRadius y) (y 2) / ‖y‖^5 := by
  rw [show (-5:ℝ) = -((5:ℕ):ℝ) by norm_num,Real.rpow_neg (norm_nonneg _),Real.rpow_natCast]
  ring

theorem axial_derivative_eq_quadrant {q : ℝ → ℝ → ℝ} {α H : ℝ}
    (hw : Continuous (azimuthalVorticity q)) (hs : HasCompactSupport (azimuthalVorticity q))
    (hα : 0 < α) (hH : 0 ≤ H) (hh : ∀ x y, ‖azimuthalVorticity q x - azimuthalVorticity q y‖ ≤ H*‖x-y‖^α)
    (ho : ∀ r z, q r (-z) = -q r z) :
    fderiv ℝ (fun x : Space => (4 * Real.pi)⁻¹ • ∫ y, biotIntegrand (azimuthalVorticity q) x y)
      0 axialUnitVector 2 = ∫ z in Ioi (0:ℝ), ∫ r in Ioi (0:ℝ), axialKernel r z * q r z := by
  have hi := integrable_azimuthalBiotSavart_density hw hs hα hH hh
  simp only [axialDensity_eq_quotient] at hi
  rw [azimuthalBiotSavart_axial_fderiv_zero hw hs hα hH hh]
  simp only [axialDensity_eq_quotient]
  exact axial_strain_integral_quadrant ho hi

theorem initialVelocity_axial_quadrant {α : ℝ} (χ : RingCutoff) (hp : 0 < α) (hα : α < 1/3) :
    fderiv ℝ (initialVelocity α χ) 0 axialUnitVector 2 =
      ∫ z in Ioi (0:ℝ), ∫ r in Ioi (0:ℝ), axialKernel r z * initialVorticity α χ r z := by
  obtain ⟨H,hH,hh⟩ := cartesianInitialVorticity_holder χ hp hα
  exact axial_derivative_eq_quadrant (q := initialVorticity α χ)
    (cartesianInitialVorticity_continuous χ hp hα) (cartesianInitialVorticity_hasCompactSupport χ hp hα)
    hp hH hh (initialVorticity_odd α χ)

private theorem initialVorticity_height_nonpos {α : ℝ} (χ : RingCutoff) {r : ℝ} (hr : 0 ≤ r) (z : ℝ) :
    z * initialVorticity α χ r z ≤ 0 := by
  have hup (a : ℝ) (ha : 0 < a) : initialVorticity α χ r a ≤ 0 := by
    rcases hr.eq_or_lt with he|hr
    · simp [← he]
    rw [initialVorticity_of_pos _ _ hr ha,upperVorticity]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Real.rpow_nonneg hr.le _))
      (tsum_nonneg (fun n => mul_nonneg (χ.nonneg _) (χ.nonneg _)))
  rcases lt_trichotomy z 0 with hz|hz|hz
  · have hh := hup (-z) (neg_pos.mpr hz)
    rw [initialVorticity_odd] at hh
    exact mul_nonpos_of_nonpos_of_nonneg hz.le (neg_nonpos.mp hh)
  · simp [hz]
  · exact mul_nonpos_of_nonneg_of_nonpos hz.le (hup z hz)

/-- Strict compression at time zero follows from the first plateau alone. -/
theorem initialVelocity_axial_strictly_negative {α : ℝ} (χ : RingCutoff) (hp : 0 < α) (hα : α < 1/3) :
    fderiv ℝ (initialVelocity α χ) 0 axialUnitVector 2 < 0 := by
  let g := fun y : Space => -(y 2 * cylindricalRadius y * initialVorticity α χ (cylindricalRadius y) (y 2) / ‖y‖^5)
  obtain ⟨H,hH,hh⟩ := cartesianInitialVorticity_holder χ hp hα
  have hi := integrable_azimuthalBiotSavart_density (q := initialVorticity α χ)
    (cartesianInitialVorticity_continuous χ hp hα) (cartesianInitialVorticity_hasCompactSupport χ hp hα) hp hH hh
  simp only [axialDensity_eq_quotient] at hi
  have hn (x : Space) : 0 ≤ g x := by
    dsimp [g]
    rw [mul_right_comm (x 2)]
    exact neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (initialVorticity_height_nonpos χ (Real.sqrt_nonneg _) _) (Real.sqrt_nonneg _))
      (by positivity))
  let R := initialR α 0
  let Z := initialZ α 0
  have hR : 0 < R := initialR_pos α hp hα 0
  have hZ : 0 < Z := initialZ_pos α 0
  let U := {x : Space | cylindricalRadius x/R ∈ Ioo (5/4:ℝ) (7/4) ∧ x 2/Z ∈ Ioo (5/4:ℝ) (7/4)}
  have hU : IsOpen U := (isOpen_Ioo.preimage (cylindricalRadius_lipschitz.continuous.div_const R)).inter
    (isOpen_Ioo.preimage ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.div_const Z))
  let x : Space := WithLp.toLp 2 ![(3/2)*R,0,(3/2)*Z]
  have hx : x ∈ U := by
    have hr : cylindricalRadius x = 3/2*R := by simp [x,cylindricalRadius,Real.sqrt_sq (by positivity : 0 ≤ 3/2*R)]
    change cylindricalRadius x / R ∈ _ ∧ (3/2*Z)/Z ∈ _
    rw [hr]; simp [mul_div_cancel_right₀ _ hR.ne',mul_div_cancel_right₀ _ hZ.ne']; norm_num
  have hsub : U ⊆ Function.support g := by
    intro y hy
    obtain ⟨hr,hz⟩ := hy
    have hrr : 0 < cylindricalRadius y := by linarith [(lt_div_iff₀ hR).mp hr.1]
    have hzz : 0 < y 2 := by linarith [(lt_div_iff₀ hZ).mp hz.1]
    have hyd : y ≠ 0 := by intro h; simp [h] at hzz
    have hq := initialVorticity_on_core (χ := χ) hp hα (Ioo_subset_Icc_self hr) (Ioo_subset_Icc_self hz)
    change -(y 2 * cylindricalRadius y * initialVorticity α χ (cylindricalRadius y) (y 2) / ‖y‖^5) ≠ 0
    rw [hq]
    exact neg_ne_zero.mpr (div_ne_zero (mul_ne_zero (mul_ne_zero hzz.ne' hrr.ne')
      (neg_ne_zero.mpr (Real.rpow_pos_of_pos hrr _).ne')) (pow_ne_zero _ (norm_ne_zero_iff.mpr hyd)))
  have hg := (integral_pos_iff_support_of_nonneg hn hi.neg).mpr ((hU.measure_pos volume ⟨x,hx⟩).trans_le (measure_mono hsub))
  rw [initialVelocity_axial_fderiv_zero χ hp hα]
  simp only [axialDensity_eq_quotient]
  apply mul_neg_of_pos_of_neg (by positivity)
  simpa [g,integral_neg] using hg

end
end EulerBlowup
