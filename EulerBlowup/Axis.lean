import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Tactic.Linarith

/-! # The meridional determinant on the axis

The first coordinate is the signed meridional extension of the radial flow.
The determinant has dimension two, as in Section 2 of the manuscript.
-/

namespace EulerBlowup

open Filter Set
open scoped Topology

noncomputable def meridionalClock (φ : ℝ × ℝ → ℝ → ℝ × ℝ) (t : ℝ) : ℝ :=
  LinearMap.det (fderiv ℝ (fun Y => φ Y t) (0, 0)).toLinearMap

/-- Divide the cylindrical volume identity by `R>0` and pass to `R↓0`. Here
`a R` is the radial component of the flow and `D R` its meridional determinant
on the same fixed axial label. -/
theorem volume_on_axis {a D : ℝ → ℝ} {a' : ℝ} (ha : HasDerivAt a a' 0)
    (ha0 : a 0 = 0) (hD : ContinuousAt D 0)
    (hvol : ∀ R : ℝ, 0 < R → a R * D R = R) : a' * D 0 = 1 := by
  have hratio : Tendsto (fun R => a R / R) (𝓝[>] 0) (𝓝 a') := by
    simpa [ha0, div_eq_inv_mul] using ha.tendsto_slope_zero_right
  have hlim := hratio.mul (hD.tendsto.mono_left nhdsWithin_le_nhds)
  have heq : (fun R => a R / R * D R) =ᶠ[𝓝[>] 0] fun _ => (1 : ℝ) := by
    filter_upwards [self_mem_nhdsWithin] with R hR
    have hR' : 0 < R := hR
    field_simp [hR'.ne']
    exact hvol R hR'
  exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' heq.symm)

/-- For a diagonal meridional differential, its determinant and cylindrical
volume conservation give the axial and radial factors of the comparison map. -/
theorem meridionalClock_factors {φ : ℝ × ℝ → ℝ → ℝ × ℝ} {t a b : ℝ}
    (hdiag : (fderiv ℝ (fun Y => φ Y t) (0,0)).toLinearMap =
      LinearMap.prodMap (LinearMap.mulLeft ℝ a) (LinearMap.mulLeft ℝ b))
    (ha : 0 < a) (hvol : a * meridionalClock φ t = 1) :
    meridionalClock φ t = Real.sqrt b ∧
      b = meridionalClock φ t ^ 2 ∧ a = (meridionalClock φ t)⁻¹ := by
  have hdet : meridionalClock φ t = a * b := by
    simp [meridionalClock, hdiag, LinearMap.det_prodMap]
  have hapos : 0 < meridionalClock φ t := pos_of_mul_pos_right (hvol ▸ zero_lt_one) ha.le
  have hsq : b = meridionalClock φ t ^ 2 := by
    calc
      b = (a * meridionalClock φ t) * b := by rw [hvol, one_mul]
      _ = (a * b) * meridionalClock φ t := by ring
      _ = _ := by rw [← hdet, pow_two]
  refine ⟨?_, hsq, ?_⟩
  · rw [hsq, Real.sqrt_sq hapos.le]
  · apply (eq_div_iff hapos.ne').2 at hvol
    simpa using hvol

/-- The clock ODE from the differential equation for the axial derivative
of the flow. The square-root identity only needs to hold near the time `t`. -/
theorem meridionalClock_hasDerivAt {φ : ℝ × ℝ → ℝ → ℝ × ℝ} {b : ℝ → ℝ} {t W : ℝ}
    (hb : HasDerivAt b (b t * W) t) (hpos : 0 < b t)
    (hclock : meridionalClock φ =ᶠ[𝓝 t] fun s => Real.sqrt (b s)) :
    HasDerivAt (meridionalClock φ) (meridionalClock φ t * W / 2) t := by
  have hroot := hb.sqrt hpos.ne'
  have heq := hclock.eq_of_nhds
  rw [heq]
  convert hroot.congr_of_eventuallyEq hclock using 1
  have hs := Real.sq_sqrt hpos.le
  have hp := Real.sqrt_pos.mpr hpos
  field_simp
  nlinarith only [congrArg (fun x : ℝ => x*W) hs]

end EulerBlowup
