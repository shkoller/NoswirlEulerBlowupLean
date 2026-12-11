import EulerBlowup.Axis
import EulerBlowup.Datum
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.Trace
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Initial velocity and classical Euler solutions in the whole space

The position-before-time convention, Euclidean ambient space, and
trace-of-the-derivative divergence follow OpenAI's
`Euler/SolutionDefinitions.lean`. The definitions below specify the lifespan, spatial Hölder regularity,
meridional flow and initial vorticity.
-/

namespace EulerBlowup

open MeasureTheory Set Filter
open scoped Topology ContDiff
noncomputable section

/-- A concrete cutoff satisfying every condition in the datum definition. -/
def standardRingCutoff : RingCutoff := by
  let f : ContDiffBump (3/2 : ℝ) := ⟨1/4, 3/8, by norm_num, by norm_num⟩
  refine ⟨f, f.contDiff, ?_, f.nonneg', fun _ => f.le_one, ?_⟩
  · rw [f.tsupport_eq]
    intro x hx
    change dist x (3/2 : ℝ) ≤ 3/8 at hx
    rw [Real.dist_eq, abs_le] at hx
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  · intro x hx
    apply f.one_of_mem_closedBall
    change dist x (3/2 : ℝ) ≤ 1/4
    rw [Real.dist_eq, abs_le]
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

abbrev Space := EuclideanSpace ℝ (Fin 3)

def cylindricalRadius (x : Space) : ℝ := Real.sqrt (x 0 ^ 2 + x 1 ^ 2)

/-- The Cartesian vorticity, with value zero on the axis. -/
def cartesianInitialVorticity (α : ℝ) (χ : RingCutoff) (x : Space) : Space :=
  (initialVorticity α χ (cylindricalRadius x) (x 2) / cylindricalRadius x) •
    WithLp.toLp 2 ![-x 1, x 0, 0]

theorem cartesianInitialVorticity_on_axis (α : ℝ) (χ : RingCutoff) (x : Space)
    (hx : x 0 = 0) (hy : x 1 = 0) : cartesianInitialVorticity α χ x = 0 := by
  simp [cartesianInitialVorticity, cylindricalRadius, hx, hy]

/-- Decaying Biot–Savart normalization of the initial velocity. The value
assigned to the integrand at its single diagonal point is zero. -/
def initialVelocity (α : ℝ) (χ : RingCutoff) (x : Space) : Space :=
  (4 * Real.pi)⁻¹ • ∫ y : Space, (‖x-y‖ ^ 3)⁻¹ •
    WithLp.toLp 2 (crossProduct (WithLp.ofLp (cartesianInitialVorticity α χ y))
      (WithLp.ofLp (x-y)))

/-- The Cartesian curl in the cyclic coordinate order used in OpenAI's Euler
definitions. In particular its third component is ∂₁v₂ − ∂₂v₁. -/
def velocityCurl (v : Space → Space) (x : Space) : Space :=
  WithLp.toLp 2 fun i : Fin 3 =>
    (fderiv ℝ v x (EuclideanSpace.single (i+1) 1)) (i+2) -
      (fderiv ℝ v x (EuclideanSpace.single (i+2) 1)) (i+1)

/-- The bounded, inhomogeneous spatial `C^{1,α}` class. -/
def IsHolderVelocity (α : ℝ) (v : Space → Space) : Prop :=
  ContDiff ℝ 1 v ∧ ∃ K : ℝ, 0 ≤ K ∧
    (∀ x, ‖v x‖ ≤ K ∧ ‖fderiv ℝ v x‖ ≤ K) ∧
    ∀ x y, ‖fderiv ℝ v x - fderiv ℝ v y‖ ≤ K * ‖x-y‖ ^ α

/-- Continuity in the intersection of the full Hölder and energy norms.
The Hölder estimate is imposed on each spatial derivative difference. -/
def ContinuousVelocityOn (α : ℝ) (I : Set ℝ) (u : Space → ℝ → Space) : Prop :=
  ∀ t ∈ I, ∀ ε : ℝ, 0 < ε → ∀ᶠ s in 𝓝[I] t,
    eLpNorm (fun x => u x s - u x t) 2 volume < ENNReal.ofReal ε ∧
    (∀ x, ‖u x s - u x t‖ ≤ ε ∧
      ‖fderiv ℝ (u · s) x - fderiv ℝ (u · t) x‖ ≤ ε) ∧
    ∀ x y, ‖(fderiv ℝ (u · s) x - fderiv ℝ (u · t) x) -
      (fderiv ℝ (u · s) y - fderiv ℝ (u · t) y)‖ ≤ ε * ‖x-y‖ ^ α

/-- A classical solution with a scalar pressure and zero external force.
The time derivative at zero is taken from within the lifespan. -/
structure ClassicalEulerOn (α : ℝ) (I : Set ℝ) (u₀ : Space → Space)
    (u : Space → ℝ → Space) (p : Space → ℝ → ℝ) : Prop where
  initial : ∀ x, u x 0 = u₀ x
  space_regular : ∀ t ∈ I, IsHolderVelocity α (u · t) ∧ MemLp (u · t) 2 volume
  path_continuous : ContinuousVelocityOn α I u
  pressure_differentiable : ∀ t ∈ I, Differentiable ℝ (p · t)
  divergence_free : ∀ t ∈ I, ∀ x, (fderiv ℝ (u · t) x).trace ℝ Space = 0
  euler : ∀ t ∈ I, ∀ x, HasDerivWithinAt (u x)
    (-gradient (p · t) x - fderiv ℝ (u · t) x (u x t)) I t

/-- Cylindrical axisymmetry without swirl as a pointwise Cartesian identity. -/
def NoSwirlOn (I : Set ℝ) (u : Space → ℝ → Space) : Prop :=
  ∃ ur uz : ℝ → ℝ → ℝ → ℝ, ∀ t ∈ I, ∀ x : Space,
    let r := cylindricalRadius x
    u x t = WithLp.toLp 2 ![ur r (x 2) t * x 0 / r, ur r (x 2) t * x 1 / r, uz r (x 2) t]

/-- Restricting the Cartesian flow to the signed meridional plane at angle zero. -/
def IsMeridionalFlowOn (I : Set ℝ) (u : Space → ℝ → Space) (φ : ℝ × ℝ → ℝ → ℝ × ℝ) : Prop :=
  (∀ Y, φ Y 0 = Y) ∧ (∀ t ∈ I, ContDiff ℝ 1 (φ · t)) ∧
  ∀ t ∈ I, ∀ Y, let x : Space := WithLp.toLp 2 ![(φ Y t).1, 0, (φ Y t).2]
    HasDerivWithinAt (φ Y) ((u x t) 0, (u x t) 2) I t

/-- No extension of the classical velocity beyond the finite endpoint.
Pressures are compared only through the Euler equation. -/
def IsMaximalAt (α T : ℝ) (u₀ : Space → Space) (u : Space → ℝ → Space) : Prop :=
  ∀ S : ℝ, T < S → ¬ ∃ (v : Space → ℝ → Space) (p : Space → ℝ → ℝ),
    ClassicalEulerOn α (Ico 0 S) u₀ v p ∧ ∀ x, EqOn (v x) (u x) (Ico 0 T)

/-- Classical velocities with the same initial value agree on their common lifespan. -/
def UniqueVelocityOnOverlap (α T : ℝ) (u₀ : Space → Space) (u : Space → ℝ → Space) : Prop :=
  ∀ (S : ℝ) (v : Space → ℝ → Space) (p : Space → ℝ → ℝ), 0 < S →
    ClassicalEulerOn α (Ico 0 S) u₀ v p →
    ∀ x, EqOn (v x) (u x) (Ico 0 (min S T))

theorem lifespan_le_of_maximal_unique {α T S : ℝ} {u₀ : Space → Space}
    {u v : Space → ℝ → Space} {p : Space → ℝ → ℝ}
    (hT : 0 < T) (hm : IsMaximalAt α T u₀ u) (hu : UniqueVelocityOnOverlap α T u₀ u)
    (hv : ClassicalEulerOn α (Ico 0 S) u₀ v p) : S ≤ T := by
  by_contra! h
  apply hm S h
  exact ⟨v, p, hv, by simpa [min_eq_right h.le] using hu S v p (hT.trans h) hv⟩

end
end EulerBlowup
