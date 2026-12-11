import EulerBlowup.VerticalPairKernel
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! Two representations of the Dirichlet Green function in the upper meridional quadrant. -/
namespace EulerBlowup
open MeasureTheory Set
noncomputable section
local notation "Plane" => ℝ × ℝ

def meridionalGreen (x y : Plane) : ℝ :=
  let F := fun b : Bool => ∫ θ in (0:ℝ)..Real.pi,
    Real.cos θ * verticalPairDenominator b x y θ ^ (-(1/2:ℝ))
  x.1*y.1/(2*Real.pi)*(F false-F true)

def greenDenominator (x y : Plane) (θ τ : ℝ) : ℝ :=
  verticalPairDenominator false x y θ + 4*τ*x.2*y.2

private theorem green_direct_pos {x y : Plane} (hr : 0 < x.1) (hr' : 0 < y.1) (hxy : x ≠ y)
    (θ : ℝ) : 0 < verticalPairDenominator false x y θ := by
  have h : 0 < (x.1-y.1)^2+(x.2-y.2)^2 := by
    by_contra! hz
    have h₁ : x.1 = y.1 := by nlinarith [sq_nonneg (x.2-y.2),sq_nonneg (x.1-y.1)]
    have h₂ : x.2 = y.2 := by nlinarith [sq_nonneg (x.2-y.2),sq_nonneg (x.1-y.1)]
    exact hxy (Prod.ext h₁ h₂)
  have hcos := Real.cos_le_one θ
  have hw : 0 ≤ 2*x.1*y.1*(1-Real.cos θ) := by positivity [sub_nonneg.mpr hcos]
  simpa only [verticalPairDenominator,verticalPairHorizontal,Bool.false_eq_true,if_false] using
    (show 0 < (x.1-y.1)^2+2*x.1*y.1*(1-Real.cos θ)+(x.2-y.2)^2 by linarith)

theorem green_angle_parts (b : Bool) (x y : Plane) (hd : ∀ θ, 0 < verticalPairDenominator b x y θ) :
    (∫ θ in (0:ℝ)..Real.pi, Real.cos θ * verticalPairDenominator b x y θ ^ (-(1/2:ℝ))) =
    x.1*y.1 * ∫ θ in (0:ℝ)..Real.pi, Real.sin θ^2 * verticalPairDenominator b x y θ ^ (-(3/2:ℝ)) := by
  let D := verticalPairDenominator b x y
  have hD (θ : ℝ) : HasDerivAt D (2*x.1*y.1*Real.sin θ) θ := by
    have h := (((Real.hasDerivAt_cos θ).const_sub 1).const_mul (2*x.1*y.1)).const_add ((x.1-y.1)^2)
    change HasDerivAt (fun θ => (x.1-y.1)^2+2*x.1*y.1*(1-Real.cos θ)+(x.2-(if b then -y.2 else y.2))^2) _ θ
    simpa using h.add_const ((x.2-(if b then -y.2 else y.2))^2)
  have hc : Continuous D := continuous_iff_continuousAt.mpr fun θ => (hD θ).continuousAt
  have hpow (a : ℝ) : Continuous (fun θ => D θ ^ a) := hc.rpow_const fun θ => Or.inl (hd θ).ne'
  let g := fun θ => D θ ^ (-(1/2:ℝ))
  let dg := fun θ => -(x.1*y.1) * (Real.sin θ * D θ ^ (-(3/2:ℝ)))
  have hg (θ : ℝ) : HasDerivAt g (dg θ) θ := by
    convert (hD θ).rpow_const (p := -(1/2:ℝ)) (Or.inl (hd θ).ne') using 1
    dsimp [dg,g]
    ring_nf
  have hi := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := (0:ℝ)) (b := Real.pi) Real.continuous_sin.continuousOn (hpow _).continuousOn
    (fun θ _ => Real.hasDerivAt_sin θ) (fun θ _ => hg θ) (Real.continuous_cos.intervalIntegrable _ _)
    ((continuous_const.mul (Real.continuous_sin.mul (hpow _))).intervalIntegrable _ _ : IntervalIntegrable dg volume 0 Real.pi)
  have hrewrite : (fun θ => Real.sin θ * dg θ) =
      (fun θ => -(x.1*y.1) * (Real.sin θ^2 * D θ ^ (-(3/2:ℝ)))) := by funext θ; dsimp [dg]; ring
  rw [hrewrite,intervalIntegral.integral_const_mul] at hi
  simp only [Real.sin_pi,Real.sin_zero,zero_mul,sub_zero,zero_sub] at hi
  change (∫ θ in (0:ℝ)..Real.pi, Real.cos θ * g θ) = _
  linarith

/-- Integrating first in the reflected height parameter removes subtraction of
the two singular angular kernels. -/
theorem green_height_integral {d a : ℝ} (hd : 0 < d) (ha : 0 ≤ a) :
    d ^ (-(3/2:ℝ)) - (d+a) ^ (-(3/2:ℝ)) =
      (3/2:ℝ)*a * ∫ τ in (0:ℝ)..1, (d+τ*a) ^ (-(5/2:ℝ)) := by
  have hpos (τ : ℝ) (h : τ ∈ uIcc (0:ℝ) 1) : 0 < d+τ*a := by
    rw [uIcc_of_le zero_le_one] at h
    exact add_pos_of_pos_of_nonneg hd (mul_nonneg h.1 ha)
  let g := fun τ => (d+τ*a)^(-(3/2:ℝ))
  let dg := fun τ => (-(3/2:ℝ)*a) * ((d+τ*a)^(-(5/2:ℝ)))
  have hdg (τ : ℝ) (ht : τ ∈ uIcc 0 1) : HasDerivAt g (dg τ) τ := by
    convert (((hasDerivAt_id τ).mul_const a).const_add d).rpow_const (p := -(3/2:ℝ))
      (Or.inl (hpos τ ht).ne') using 1
    dsimp [g,dg]
    ring_nf
  have hcont : ContinuousOn (fun τ => (d+τ*a)^(-(5/2:ℝ))) (uIcc (0:ℝ) 1) :=
    (continuous_const.add (continuous_id.mul continuous_const)).continuousOn.rpow_const (fun τ h => Or.inl (hpos τ h).ne')
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hdg (continuousOn_const.mul hcont |>.intervalIntegrable)
  dsimp [g,dg] at h
  rw [intervalIntegral.integral_const_mul] at h
  simp only [zero_mul,one_mul,add_zero] at h
  linarith


/-- The reflected angular Newton kernel is exactly the positive double integral
of equation (2.7), including the coefficient 3/π. -/
theorem meridionalGreen_eq_positive_integral {x y : Plane}
    (hr : 0 < x.1) (hz : 0 < x.2) (hr' : 0 < y.1) (hz' : 0 < y.2) (hxy : x ≠ y) :
    meridionalGreen x y = (3/Real.pi)*x.1^2*y.1^2*x.2*y.2 *
      ∫ θ in (0:ℝ)..Real.pi, ∫ τ in (0:ℝ)..1,
        Real.sin θ^2 * greenDenominator x y θ τ ^ (-(5/2:ℝ)) := by
  let D := fun b => verticalPairDenominator b x y
  have hD (b : Bool) (θ : ℝ) : 0 < D b θ := by
    cases b
    · exact green_direct_pos hr hr' hxy θ
    · dsimp [D]
      rw [verticalPairDenominator_reflected]
      exact add_pos_of_pos_of_nonneg (green_direct_pos hr hr' hxy θ) (by positivity)
  let f := fun b θ => Real.sin θ^2*(D b θ)^(-(3/2:ℝ))
  have hi (b : Bool) : IntervalIntegrable (f b) volume 0 Real.pi := by
    have hc : Continuous (D b) := by
      change Continuous (fun θ => (x.1-y.1)^2+2*x.1*y.1*(1-Real.cos θ)+(x.2-(if b then -y.2 else y.2))^2)
      fun_prop
    exact ((Real.continuous_sin.pow 2).mul (hc.rpow_const fun θ => Or.inl (hD b θ).ne')).intervalIntegrable _ _
  let a := 4*x.2*y.2
  let g := fun θ => ∫ τ in (0:ℝ)..1, Real.sin θ^2 * greenDenominator x y θ τ ^ (-(5/2:ℝ))
  have hpoint (θ : ℝ) : f false θ - f true θ = ((3/2:ℝ)*a)*g θ := by
    have hh := green_height_integral (hD false θ) (show 0 ≤ a by dsimp [a]; positivity)
    dsimp [f,g,D]
    rw [← mul_sub,verticalPairDenominator_reflected,intervalIntegral.integral_const_mul]
    unfold greenDenominator
    simp only [show ∀ τ, 4*τ*x.2*y.2 = τ*a from fun τ => by dsimp [a]; ring]
    change Real.sin θ^2 * ((D false θ)^(-(3/2:ℝ)) - (D false θ+a)^(-(3/2:ℝ))) = _
    rw [hh]
    ring
  dsimp only [meridionalGreen]
  rw [green_angle_parts false x y (hD false),green_angle_parts true x y (hD true)]
  change x.1*y.1/(2*Real.pi)*(x.1*y.1*(∫ θ in (0:ℝ)..Real.pi, f false θ) -
    x.1*y.1*(∫ θ in (0:ℝ)..Real.pi, f true θ)) = _
  rw [← mul_sub,← intervalIntegral.integral_sub (hi false) (hi true)]
  simp_rw [hpoint]
  rw [intervalIntegral.integral_const_mul]
  dsimp [a,g]
  ring

/-- Strict positivity off the diagonal in the open upper quadrant. -/
theorem meridionalGreen_pos {x y : Plane}
    (hr : 0 < x.1) (hz : 0 < x.2) (hr' : 0 < y.1) (hz' : 0 < y.2) (hxy : x ≠ y) :
    0 < meridionalGreen x y := by
  let D := fun b => verticalPairDenominator b x y
  let f := fun b θ => Real.sin θ^2 * D b θ ^ (-(3/2:ℝ))
  have hD (b : Bool) (θ : ℝ) : 0 < D b θ := by
    cases b
    · exact green_direct_pos hr hr' hxy θ
    · dsimp [D]
      rw [verticalPairDenominator_reflected]
      exact add_pos_of_pos_of_nonneg (green_direct_pos hr hr' hxy θ) (by positivity)
  have hc (b : Bool) : Continuous (f b) := by
    have hcD : Continuous (D b) := by
      change Continuous (fun θ => (x.1-y.1)^2+2*x.1*y.1*(1-Real.cos θ)+(x.2-(if b then -y.2 else y.2))^2)
      fun_prop
    exact (Real.continuous_sin.pow 2).mul (hcD.rpow_const fun θ => Or.inl (hD b θ).ne')
  have hpos (θ : ℝ) (hθ : θ ∈ Ioo 0 Real.pi) : 0 < f false θ - f true θ := by
    apply sub_pos.mpr
    apply mul_lt_mul_of_pos_left _ (sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2))
    apply Real.rpow_lt_rpow_of_neg (hD false θ) _ (by norm_num)
    dsimp [D]
    rw [verticalPairDenominator_reflected]
    exact lt_add_of_pos_right _ (by positivity)
  dsimp only [meridionalGreen]
  rw [green_angle_parts false x y (hD false),green_angle_parts true x y (hD true),← mul_sub]
  apply mul_pos (by positivity [Real.pi_pos])
  apply mul_pos (by positivity)
  change 0 < (∫ θ in (0:ℝ)..Real.pi, f false θ) - ∫ θ in (0:ℝ)..Real.pi, f true θ
  rw [← intervalIntegral.integral_sub ((hc false).intervalIntegrable _ _) ((hc true).intervalIntegrable _ _)]
  apply intervalIntegral.integral_pos Real.pi_pos ((hc false).sub (hc true)).continuousOn
  · intro θ hθ
    rcases lt_or_eq_of_le hθ.2 with h | rfl
    · exact (hpos θ ⟨hθ.1,h⟩).le
    · simp [f]
  · exact ⟨Real.pi/2,⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩,
      hpos _ ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩⟩

end
end EulerBlowup
