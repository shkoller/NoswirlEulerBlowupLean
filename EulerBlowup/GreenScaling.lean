import EulerBlowup.GreenFunction

/-! Exchange of labels and simultaneous dilation of the axisymmetric Green function. -/
namespace EulerBlowup
open Set Filter MeasureTheory
open scoped Topology
noncomputable section
local notation "Plane" => ℝ × ℝ

theorem meridionalGreen_comm (x y : Plane) : meridionalGreen x y = meridionalGreen y x := by
  have h (b : Bool) : verticalPairDenominator b x y = verticalPairDenominator b y x :=
    funext (verticalPairDenominator_comm b x y)
  dsimp only [meridionalGreen]
  rw [h false,h true,mul_comm x.1 y.1]

theorem meridionalGreen_dilate {c : ℝ} (hc : 0 < c) {x y : Plane} (hr : 0 ≤ x.1) (hr' : 0 ≤ y.1) :
    meridionalGreen (c • x) (c • y) = c*meridionalGreen x y := by
  have hpow : (c^2)^(-(1/2:ℝ)) = c⁻¹ := by
    rw [← Real.rpow_natCast,← Real.rpow_mul hc.le]
    norm_num
    rw [Real.rpow_neg hc.le, Real.rpow_one]
  have hD (b : Bool) (θ : ℝ) :
      verticalPairDenominator b (c • x) (c • y) θ = c^2 * verticalPairDenominator b x y θ := by
    cases b <;> simp [verticalPairDenominator,verticalPairHorizontal] <;> ring
  have hi (b : Bool) : (∫ θ in (0:ℝ)..Real.pi,
      Real.cos θ * verticalPairDenominator b (c • x) (c • y) θ ^ (-(1/2:ℝ))) =
      c⁻¹ * ∫ θ in (0:ℝ)..Real.pi, Real.cos θ * verticalPairDenominator b x y θ ^ (-(1/2:ℝ)) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro θ _
    dsimp only
    rw [hD, Real.mul_rpow (sq_nonneg c) (verticalPairDenominator_nonneg b hr hr' θ),hpow]
    ring
  dsimp only [meridionalGreen]
  rw [hi false,hi true]
  simp only [Prod.smul_fst,smul_eq_mul]
  field_simp

/-- The directional derivative when both meridional positions dilate together. -/
theorem meridionalGreen_hasDerivAt_dilate {x y : Plane} (hr : 0 ≤ x.1) (hr' : 0 ≤ y.1) :
    HasDerivAt (fun c : ℝ => meridionalGreen (c • x) (c • y)) (meridionalGreen x y) 1 := by
  have hd := (hasDerivAt_id (1:ℝ)).mul_const (meridionalGreen x y)
  apply (show HasDerivAt (fun c : ℝ => c*meridionalGreen x y) (meridionalGreen x y) 1 from by simpa using hd).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds (show (0:ℝ)<1 by norm_num)] with c hc
  exact meridionalGreen_dilate hc hr hr'

end
end EulerBlowup
