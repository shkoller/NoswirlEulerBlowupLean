import EulerBlowup
import Lean.Util.CollectAxioms

open MeasureTheory Filter Set EulerBlowup
open scoped Topology

/-- The statement that the exported theorem must inhabit. -/
example (α : ℝ) (h₀ : 0 < α) (h₁ : α < 1 / 3) (χ : RingCutoff) :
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
  finiteTimeBlowup α h₀ h₁ χ

example : Nonempty RingCutoff := ⟨standardRingCutoff⟩

#print axioms EulerBlowup.finiteTimeBlowup

open Lean in
run_cmd do
  let env ← getEnv
  let mut roots := #[]
  for (name, _) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? name then
      if `EulerBlowup |>.isPrefixOf env.header.moduleNames[idx]! then
        roots := roots.push name
  unless roots.contains ``EulerBlowup.finiteTimeBlowup do
    throwError "The main theorem is missing from the axiom audit"
  let (_, result) := ((roots.forM CollectAxioms.collect).run env).run {}
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let unexpected := result.axioms.filter fun a => !allowed.contains a
  unless unexpected.isEmpty do
    throwError "Unexpected axioms in the project: {unexpected}"
  logInfo m!"Axiom audit passed for {roots.size} project declarations. Allowed axioms: {allowed}"
