import EulerBlowup.VerticalPairAngular
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-! The exact source-angle integral of the inverse square of the Cartesian distance. -/
namespace EulerBlowup
open Real MeasureTheory Set
noncomputable section

private def angularQuadratic (a b θ : ℝ) := ((a^2+b^2)+(a^2-b^2)*cos θ)/2

private theorem angularQuadratic_half (a b θ : ℝ) :
    angularQuadratic a b θ = a^2*cos (θ/2)^2 + b^2*sin (θ/2)^2 := by
  have h : cos θ = 2*cos (θ/2)^2-1 := by
    nth_rewrite 1 [show θ=2*(θ/2) by ring]
    rw [cos_two_mul]
  unfold angularQuadratic
  rw [h]
  linear_combination -(b^2)*sin_sq_add_cos_sq (θ/2)

private theorem angularQuadratic_pos {a b : ℝ} (ha : 0<a) (hb : 0<b) (θ : ℝ) :
    0 < angularQuadratic a b θ := by
  rw [angularQuadratic_half]
  rcases eq_or_ne (cos (θ/2)) 0 with h | h
  · have h' := sin_sq_add_cos_sq (θ/2)
    rw [h] at h' ⊢
    nlinarith [sq_pos_of_pos hb]
  · exact add_pos_of_pos_of_nonneg (mul_pos (sq_pos_of_pos ha) (sq_pos_of_ne_zero h)) (by positivity)

private theorem angularQuadratic_quarter {a b : ℝ} (ha : 0<a) (hb : 0<b) :
    (∫ θ in (0:ℝ)..π/2, (angularQuadratic a b θ)⁻¹) = 2/(a*b)*arctan (b/a) := by
  let f := fun θ => 2/(a*b) * arctan ((b/a)*tan (θ/2))
  have hd (θ : ℝ) (ht : θ∈uIcc 0 (π/2)) : HasDerivAt f (angularQuadratic a b θ)⁻¹ θ := by
    rw [uIcc_of_le (by positivity)] at ht
    have hc : 0 < cos (θ/2) := cos_pos_of_mem_Ioo ⟨by linarith [ht.1,pi_pos],by linarith [ht.2,pi_pos]⟩
    have hd := (((hasDerivAt_arctan _).comp θ (((hasDerivAt_tan hc.ne').comp θ
      ((hasDerivAt_id θ).div_const 2)).const_mul (b/a))).const_mul (2/(a*b)))
    convert hd using 1
    simp only [Function.comp_apply,id_eq]
    rw [angularQuadratic_half,tan_eq_sin_div_cos]
    have hQ := angularQuadratic_pos ha hb θ
    rw [angularQuadratic_half] at hQ
    field_simp [ha.ne',hb.ne',hc.ne',hQ.ne']
  have hcont : Continuous (fun θ => (angularQuadratic a b θ)⁻¹) := by
    unfold angularQuadratic
    exact (continuous_const.add (continuous_const.mul continuous_cos) |>.div_const 2).inv₀ (fun θ => (angularQuadratic_pos ha hb θ).ne')
  have H := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable ..)
  simpa [f, show π/2/2=π/4 by ring,tan_pi_div_four] using H

theorem integral_inverse_angular_quadratic {a b : ℝ} (ha : 0<a) (hb : 0<b) :
    (∫ θ in (0:ℝ)..2*π, (angularQuadratic a b θ)⁻¹) = 2*π/(a*b) := by
  let f := fun θ => (angularQuadratic a b θ)⁻¹
  let g := fun θ => (angularQuadratic b a θ)⁻¹
  have hπ := Real.pi_pos
  have hcont : Continuous f := by
    unfold f angularQuadratic
    exact (continuous_const.add (continuous_const.mul continuous_cos) |>.div_const 2).inv₀ (fun θ => (angularQuadratic_pos ha hb θ).ne')
  have hf (θ : ℝ) : f (2*π-θ) = f θ := by simp [f,angularQuadratic,Real.cos_two_pi_sub]
  have hg (θ : ℝ) : f (π-θ) = g θ := by simp [f,g,angularQuadratic,Real.cos_pi_sub];ring_nf
  have full := intervalIntegral.integral_comp_sub_left (a:=0) (b:=π) f (2*π)
  simp only [hf,sub_zero,show 2*π-π=π by ring] at full
  have half := intervalIntegral.integral_comp_sub_left (a:=0) (b:=π/2) f π
  simp only [hg,sub_zero,show π-π/2=π/2 by ring] at half
  change (∫ θ in (0:ℝ)..2*π, f θ) = _
  rw [←intervalIntegral.integral_add_adjacent_intervals (b:=π) (hcont.intervalIntegrable ..) (hcont.intervalIntegrable ..),←full,
    ←intervalIntegral.integral_add_adjacent_intervals (b:=π/2) (hcont.intervalIntegrable ..) (hcont.intervalIntegrable ..),←half]
  change ((∫ θ in (0:ℝ)..π/2, (angularQuadratic a b θ)⁻¹) +
    (∫ θ in (0:ℝ)..π/2, (angularQuadratic b a θ)⁻¹)) + _ = _
  rw [angularQuadratic_quarter ha hb,angularQuadratic_quarter hb ha]
  have h := arctan_inv_of_pos (div_pos hb ha)
  rw [inv_div] at h
  rw [h]
  ring

/-- The Poisson integral in the proof of the single vortex ring velocity bound.
The planar source-observer distance d is positive and a is the product rr′. -/
theorem integral_inverse_square_angle {d a : ℝ} (hd : 0<d) (ha : 0≤a) :
    (∫ θ in (0:ℝ)..2*π, (d^2+2*a*(1-cos θ))⁻¹) = 2*π/(d*sqrt (d^2+4*a)) := by
  have hb : 0<d^2+4*a := add_pos_of_pos_of_nonneg (sq_pos_of_pos hd) (by positivity)
  rw [←integral_inverse_angular_quadratic hd (sqrt_pos.mpr hb)]
  apply intervalIntegral.integral_congr
  intro θ _
  change (d^2+2*a*(1-cos θ))⁻¹ = (angularQuadratic d (sqrt (d^2+4*a)) θ)⁻¹
  rw [angularQuadratic,sq_sqrt hb.le]
  congr 1
  ring

end
end EulerBlowup
