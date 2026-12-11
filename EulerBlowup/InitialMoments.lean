import EulerBlowup.InitialHolder
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Group.Integral

/-! Section 3: zeroth and first moments of the actual Cartesian vorticity. -/

namespace EulerBlowup
open MeasureTheory

noncomputable section

def axialReflectionEquiv : Space ≃ₗᵢ[ℝ] Space where
  toFun := reflectAxial
  invFun := reflectAxial
  left_inv x := by ext i; fin_cases i <;> simp
  right_inv x := by ext i; fin_cases i <;> simp
  map_add' x y := by ext i; fin_cases i <;> simp [reflectAxial]; ring
  map_smul' c x := by ext i; fin_cases i <;> simp [reflectAxial]
  norm_map' x := by
    have hz : reflectAxial 0 = 0 := by ext i; fin_cases i <;> simp
    simpa only [hz, sub_zero] using norm_reflectAxial_sub x 0

/-- The Cartesian field with azimuthal component `q(r,z)`, extended by zero
on the axis. -/
def azimuthalVorticity (q : ℝ → ℝ → ℝ) (x : Space) : Space :=
  (q (cylindricalRadius x) (x 2) / cylindricalRadius x) • WithLp.toLp 2 ![-x 1, x 0, 0]

theorem azimuthalVorticity_axial_reflection {q : ℝ → ℝ → ℝ}
    (hodd : ∀ r, 0 ≤ r → ∀ z, q r (-z) = -q r z) (x : Space) :
    azimuthalVorticity q (reflectAxial x) = -azimuthalVorticity q x := by
  simp [azimuthalVorticity, hodd _ (show 0 ≤ cylindricalRadius x from Real.sqrt_nonneg _), neg_div]

theorem azimuthalVorticity_central_reflection {q : ℝ → ℝ → ℝ}
    (hodd : ∀ r, 0 ≤ r → ∀ z, q r (-z) = -q r z) (x : Space) :
    azimuthalVorticity q (-x) = azimuthalVorticity q x := by
  have hr : cylindricalRadius (-x) = cylindricalRadius x := by
    simp [cylindricalRadius, PiLp.neg_apply]
  have hv : (WithLp.toLp 2 ![-(-x) 1, (-x) 0, 0] : Space) =
      -(WithLp.toLp 2 ![-x 1, x 0, 0] : Space) := by
    ext i
    fin_cases i <;> simp [PiLp.neg_apply]
  unfold azimuthalVorticity
  rw [hr, hv]
  simp [PiLp.neg_apply, hodd _ (show 0 ≤ cylindricalRadius x from Real.sqrt_nonneg _), neg_div]

theorem vorticity_axial_reflection (α : ℝ) (χ : RingCutoff) (x : Space) :
    cartesianInitialVorticity α χ (reflectAxial x) = -cartesianInitialVorticity α χ x :=
  azimuthalVorticity_axial_reflection (fun r _ z => initialVorticity_odd α χ r z) x

theorem vorticity_central_reflection (α : ℝ) (χ : RingCutoff) (x : Space) :
    cartesianInitialVorticity α χ (-x) = cartesianInitialVorticity α χ x :=
  azimuthalVorticity_central_reflection (fun r _ z => initialVorticity_odd α χ r z) x

private theorem vector_eq_zero_of_neg_eq {v : Space} (h : -v = v) : v = 0 := by
  ext i
  have hi := congrArg (fun w : Space => w i) h
  change -v i = v i at hi
  change v i = 0
  linarith

theorem integral_zero_of_axial_reflection (f : Space → Space)
    (hodd : ∀ x, f (reflectAxial x) = -f x) : (∫ x, f x) = 0 := by
  apply vector_eq_zero_of_neg_eq
  have h := axialReflectionEquiv.measurePreserving.integral_comp
    axialReflectionEquiv.toMeasurableEquiv.measurableEmbedding f
  change (∫ x : Space, f (reflectAxial x)) = _ at h
  simpa only [hodd, integral_neg] using h

theorem integral_zero_of_central_reflection (f : Space → Space)
    (hodd : ∀ x, f (-x) = -f x) : (∫ x, f x) = 0 := by
  apply vector_eq_zero_of_neg_eq
  simpa only [hodd, integral_neg] using integral_neg_eq_self f volume

/-- Cancellation of the constant and linear moments for any odd azimuthal
vorticity. Continuity and compact support ensure all integrals exist. -/
theorem azimuthalVorticity_moments {q : ℝ → ℝ → ℝ}
    (hodd : ∀ r, 0 ≤ r → ∀ z, q r (-z) = -q r z)
    (hc : Continuous (azimuthalVorticity q)) (hs : HasCompactSupport (azimuthalVorticity q)) :
    Integrable (azimuthalVorticity q) ∧ (∫ x, azimuthalVorticity q x) = 0 ∧
      ∀ i : Fin 3, Integrable (fun x : Space => x i • azimuthalVorticity q x) ∧
        (∫ x : Space, x i • azimuthalVorticity q x) = 0 := by
  refine ⟨hc.integrable_of_hasCompactSupport hs,
    integral_zero_of_axial_reflection _ (azimuthalVorticity_axial_reflection hodd), fun i => ⟨?_, ?_⟩⟩
  · have hi : Continuous (fun x : Space => x i) := PiLp.continuous_apply 2 _ i
    exact (hi.smul hc).integrable_of_hasCompactSupport (hs.smul_left (f := fun x : Space => x i))
  · apply integral_zero_of_central_reflection
    intro x
    simp only [PiLp.neg_apply, azimuthalVorticity_central_reflection hodd, neg_smul]

/-- The integral of the vorticity vanishes by the change of variables
`(x₁,x₂,x₃) ↦ (x₁,x₂,-x₃)`. -/
theorem cartesianInitialVorticity_integral_zero (α : ℝ) (χ : RingCutoff) :
    (∫ x : Space, cartesianInitialVorticity α χ x) = 0 :=
  integral_zero_of_axial_reflection _ (vorticity_axial_reflection α χ)

theorem cartesianInitialVorticity_firstMoment_integrable {α : ℝ} (χ : RingCutoff)
    (hα₀ : 0 < α) (hα : α < 1/3) (i : Fin 3) :
    Integrable (fun x : Space => x i • cartesianInitialVorticity α χ x) := by
  apply Continuous.integrable_of_hasCompactSupport
  · have hi : Continuous (fun x : Space => x i) := PiLp.continuous_apply 2 _ i
    exact hi.smul (cartesianInitialVorticity_continuous χ hα₀ hα)
  · exact (cartesianInitialVorticity_hasCompactSupport χ hα₀ hα).smul_left
      (f := fun x : Space => x i)

/-- Central reflection leaves the Cartesian vorticity invariant, so each of
its three first moments vanishes. -/
theorem cartesianInitialVorticity_firstMoment_zero (α : ℝ) (χ : RingCutoff) (i : Fin 3) :
    (∫ x : Space, x i • cartesianInitialVorticity α χ x) = 0 := by
  apply integral_zero_of_central_reflection
  intro x
  simp only [PiLp.neg_apply, vorticity_central_reflection, neg_smul]

end

end EulerBlowup
