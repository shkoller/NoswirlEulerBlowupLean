import EulerBlowup.SupportVolume
import EulerBlowup.AxialCompression

/-! The axial strain produced by vorticity of bounded specific size and finite support volume. -/
namespace EulerBlowup
open Set MeasureTheory
noncomputable section

private theorem axial_numerator_le (r z N : ℝ) (hz : 0 ≤ z) (hN : 0 ≤ N)
    (he : r^2+z^2 = N^2) : 3*z*r^2 ≤ (6/5:ℝ)*N^3 := by
  have hcube : (r^2+z^2)^3 = N^6 := by rw [he]; ring
  have h1 : 27*r^4*z^2 ≤ 4*N^6 := by
    nlinarith only [hcube, mul_nonneg (sq_nonneg (r^2-2*z^2))
      (show 0 ≤ 4*r^2+z^2 by positivity)]
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  nlinarith only [h1,pow_nonneg hN 6]

/-- The bound has coefficient one when a³ is the upper support volume and its
reflection has the same volume. -/
theorem biotSavart_axial_support_volume {q : ℝ → ℝ → ℝ} {α H : ℝ}
    (hw : Continuous (azimuthalVorticity q)) (hsp : HasCompactSupport (azimuthalVorticity q))
    (hp : 0 < α) (hH : 0 ≤ H) (hh : ∀ x y, ‖azimuthalVorticity q x - azimuthalVorticity q y‖ ≤ H*‖x-y‖^α)
    {S : Set Space} (hm : MeasurableSet S) (hfin : volume S ≠ ⊤) (hcut : ∀ x ∉ S, q (cylindricalRadius x) (x 2) = 0)
    {Q a : ℝ} (hQ : 0 ≤ Q) (hspec : ∀ x : Space, |q (cylindricalRadius x) (x 2)| ≤ Q*cylindricalRadius x)
    (ha : 0 < a) (hvol : volume.real S ≤ 2*a^3) :
    |fderiv ℝ (fun x : Space => (4*Real.pi)⁻¹ • ∫ y, biotIntegrand (azimuthalVorticity q) x y)
      0 axialUnitVector 2| ≤ Q*a := by
  let F := fun x : Space => x 2 * cylindricalRadius x * q (cylindricalRadius x) (x 2) / ‖x‖^5
  have hi := integrable_azimuthalBiotSavart_density hw hsp hp hH hh
  simp only [axialDensity_eq_quotient] at hi
  obtain ⟨hiS,hS⟩ := inverseSquare_support_volume hm hfin 0 ha hvol
  simp only [zero_sub,norm_neg] at hiS hS
  have bound (x : Space) : |F x| ≤ (2/5*Q)*S.indicator (fun y : Space => (‖y‖^2)⁻¹) x := by
    by_cases hxs : x ∈ S
    · rw [indicator_of_mem hxs]
      by_cases hx : x = 0
      · simp [F,hx,cylindricalRadius]
      have hN := norm_pos_iff.mpr hx
      have hr := Real.sqrt_nonneg (x 0^2+x 1^2)
      change 0 ≤ cylindricalRadius x at hr
      have he : cylindricalRadius x^2 + |x 2|^2 = ‖x‖^2 := by
        simp [cylindricalRadius,Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _)),
          EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three]
      have hn := axial_numerator_le _ _ _ (abs_nonneg _) hN.le he
      dsimp [F]
      rw [abs_div,abs_mul,abs_mul,abs_of_nonneg hr,abs_of_pos (pow_pos hN _),div_le_iff₀ (pow_pos hN _)]
      have hlin := mul_le_mul_of_nonneg_left (hspec x) (mul_nonneg (abs_nonneg (x 2)) hr)
      have hkn := mul_le_mul_of_nonneg_right hn hQ
      rw [show 2/5*Q*(‖x‖^2)⁻¹*‖x‖^5 = (2/5)*Q*‖x‖^3 by field_simp]
      nlinarith only [hlin,hkn]
    · simp [F,hxs,hcut x hxs]
  have hnorm := (norm_integral_le_integral_norm F).trans
    (integral_mono_ae hi.norm ((hiS.integrable_indicator hm).const_mul (2/5*Q))
      (Filter.Eventually.of_forall (fun y => by simpa only [Real.norm_eq_abs] using bound y)))
  rw [integral_const_mul,integral_indicator hm] at hnorm
  have total := hnorm.trans (mul_le_mul_of_nonneg_left hS (by positivity))
  rw [azimuthalBiotSavart_axial_fderiv_zero hw hsp hp hH hh]
  simp only [axialDensity_eq_quotient,abs_mul,abs_of_pos (by positivity : 0 < 3/(4*Real.pi))]
  change 3/(4*Real.pi) * ‖∫ y, F y‖ ≤ Q*a
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity : 0 < 4*Real.pi)]
  nlinarith only [total, mul_nonneg (mul_nonneg hQ ha.le) (sub_nonneg.mpr Real.pi_gt_three.le)]

end
end EulerBlowup
