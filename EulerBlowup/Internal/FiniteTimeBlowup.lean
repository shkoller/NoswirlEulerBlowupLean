import EulerBlowup.PicardWellPosedness

/-! Finite-time blowup from the material local theory and the vortex-ring clock estimates. -/
open MeasureTheory Filter Set
open scoped Topology
namespace EulerBlowup.Internal

theorem finiteTimeBlowup (α : ℝ) (hα₀ : 0 < α) (hα : α < 1 / 3)
    (χ : RingCutoff) :
    let u₀ := initialVelocity α χ
    IsHolderVelocity α u₀ ∧ MemLp u₀ 2 volume ∧
    velocityCurl u₀ = cartesianInitialVorticity α χ ∧ HasCompactSupport (velocityCurl u₀) ∧
    ∃ (T : ℝ) (u : Space → ℝ → Space) (p : Space → ℝ → ℝ)
      (φ : ℝ × ℝ → ℝ → ℝ × ℝ),
      0 < T ∧ ClassicalEulerOn α (Ico 0 T) u₀ u p ∧
      IsMaximalAt α T u₀ u ∧ UniqueTestedVelocityOnOverlap α T u₀ u ∧ NoSwirlOn (Ico 0 T) u ∧
      IsMeridionalFlowOn (Ico 0 T) u φ ∧
      Tendsto (meridionalClock φ) (𝓝[<] T) (𝓝 0) ∧
      ∀ β₀ : ℝ, 0 < β₀ → β₀ < (1 - 3 * α) / 32 →
        ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Ico 0 T,
          0 < meridionalClock φ t ^ β₀ ∧
          meridionalClock φ t ^ β₀ ≤ 1 - β₀ * C / 2 * t :=
by
  exact finiteTimeBlowup_of_localWellPosednessOnBall α hα₀ hα χ
    (picard_local_well_posedness_on_ball hα₀ (by linarith))

end EulerBlowup.Internal
