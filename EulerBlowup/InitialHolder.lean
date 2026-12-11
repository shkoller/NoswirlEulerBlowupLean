import EulerBlowup.RingGluing
import EulerBlowup.SingleRingHolder
import EulerBlowup.InitialGradientHolder
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! Section 3: global Hölder continuity for the prescribed Cartesian
vorticity, with a constant independent of the vortex ring index. -/

namespace EulerBlowup
open MeasureTheory
open scoped Topology

theorem initialRingPair_holder {α : ℝ} (χ : RingCutoff)
    (hα₀ : 0 < α) (hα : α < 1/3) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (x y : Space),
      ‖initialRingPair α χ n x - initialRingPair α χ n y‖ ≤ C * ‖x-y‖ ^ α := by
  obtain ⟨C, hC, hsingle⟩ := singleRingVorticity_holder α χ hα₀ hα
  refine ⟨2 * C, by positivity, ?_⟩
  intro n x y
  let f := singleRingVorticity α χ (initialR α n) (initialZ α n)
  have h := hsingle _ _ (initialR_pos α hα₀ hα n) (initialR_le_initialZ α hα₀ hα n)
  have hupper := h x y
  have hlower := h (reflectAxial x) (reflectAxial y)
  rw [norm_reflectAxial_sub] at hlower
  change ‖(f (reflectAxial x) - f x) - (f (reflectAxial y) - f y)‖ ≤ _
  rw [show (f (reflectAxial x) - f x) - (f (reflectAxial y) - f y) =
    (f (reflectAxial x) - f (reflectAxial y)) - (f x - f y) by abel]
  exact (norm_sub_le _ _).trans ((add_le_add hlower hupper).trans_eq (by ring))

theorem cartesianInitialVorticity_holder {α : ℝ} (χ : RingCutoff)
    (hα₀ : 0 < α) (hα : α < 1/3) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y : Space,
      ‖cartesianInitialVorticity α χ x - cartesianInitialVorticity α χ y‖ ≤ C * ‖x-y‖ ^ α :=
  ⟨_, (Real.rpow_nonneg (by norm_num : 0 ≤ (2:ℝ)) _).trans (le_max_right _ _),
    cartesianInitialVorticity_holder_explicit χ hα₀ hα⟩

theorem cartesianInitialVorticity_continuous {α : ℝ} (χ : RingCutoff)
    (hα₀ : 0 < α) (hα : α < 1/3) : Continuous (cartesianInitialVorticity α χ) := by
  obtain ⟨C, _, h⟩ := cartesianInitialVorticity_holder χ hα₀ hα
  apply continuous_iff_continuousAt.mpr
  intro x
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero (fun _ => norm_nonneg _) (fun y => h y x)
  have hcont : Continuous (fun y : Space => C * ‖y-x‖ ^ α) :=
    continuous_const.mul ((continuous_id.sub continuous_const).norm.rpow_const (fun _ => Or.inr hα₀.le))
  simpa [ContinuousAt, Real.zero_rpow hα₀.ne'] using hcont.continuousAt (x := x)

theorem cartesianInitialVorticity_integrable {α : ℝ} (χ : RingCutoff)
    (hα₀ : 0 < α) (hα : α < 1/3) : Integrable (cartesianInitialVorticity α χ) :=
  (cartesianInitialVorticity_continuous χ hα₀ hα).integrable_of_hasCompactSupport
    (cartesianInitialVorticity_hasCompactSupport χ hα₀ hα)

end EulerBlowup
