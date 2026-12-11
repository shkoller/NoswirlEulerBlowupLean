import EulerBlowup.Cartesian
import EulerBlowup.Axis
import Mathlib.LinearAlgebra.Basis.Fin
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! The two-dimensional Jacobian of the meridional flow from its Cartesian Jacobian. -/
namespace EulerBlowup
open Filter
open scoped Topology
noncomputable section

private abbrev e (i : Fin 3) : Space := EuclideanSpace.single i 1

/-- Cartesian embedding of the signed meridional plane at angle zero. -/
def meridionalEmbedding : (ℝ × ℝ) →L[ℝ] Space :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (e 0) + (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (e 2)

/-- Cartesian point at azimuthal angle `θ`. -/
def cylindricalPoint (Y : ℝ × ℝ) (θ : ℝ) : Space :=
  (Y.1 * Real.cos θ) • e 0 + (Y.1 * Real.sin θ) • e 1 + Y.2 • e 2

theorem cylindricalPoint_zero (Y : ℝ × ℝ) : cylindricalPoint Y 0 = meridionalEmbedding Y := by
  simp [cylindricalPoint, meridionalEmbedding]

theorem cylindricalPoint_deriv (Y : ℝ × ℝ) :
    HasDerivAt (cylindricalPoint Y) (Y.1 • e 1) 0 := by
  have hc := ((Real.hasDerivAt_cos 0).const_mul Y.1).smul_const (e 0)
  have hs := ((Real.hasDerivAt_sin 0).const_mul Y.1).smul_const (e 1)
  unfold cylindricalPoint
  simpa only [Real.sin_zero, Real.cos_zero, neg_zero, mul_zero, mul_one, zero_smul, zero_add] using
    (hc.add hs).add_const (Y.2 • e 2)

theorem meridional_det (A : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) :
    LinearMap.det A.toLinearMap = (A (1,0)).1 * (A (0,1)).2 - (A (0,1)).1 * (A (1,0)).2 := by
  rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ), Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply]

private theorem cartesian_det (D : Space →L[ℝ] Space) :
    LinearMap.det D.toLinearMap =
    D (e 0) 0 * D (e 1) 1 * D (e 2) 2 - D (e 0) 0 * D (e 2) 1 * D (e 1) 2 -
    D (e 1) 0 * D (e 0) 1 * D (e 2) 2 + D (e 1) 0 * D (e 2) 1 * D (e 0) 2 +
    D (e 2) 0 * D (e 0) 1 * D (e 1) 2 - D (e 2) 0 * D (e 1) 1 * D (e 0) 2 := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
  simp only [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
  rfl

/-- A meridional representation of a differentiable Cartesian map gives
`φ_r det Dφ = R det DF`, including the angular factor at azimuth zero. -/
theorem meridional_det_of_cartesian {F : Space → Space} {φ : ℝ × ℝ → ℝ × ℝ} {Y : ℝ × ℝ}
    (hF : DifferentiableAt ℝ F (meridionalEmbedding Y)) (hφ : DifferentiableAt ℝ φ Y)
    (hplane : (F ∘ meridionalEmbedding) =ᶠ[𝓝 Y] (meridionalEmbedding ∘ φ))
    (horbit : (F ∘ cylindricalPoint Y) =ᶠ[𝓝 0] cylindricalPoint (φ Y)) :
    (φ Y).1 * LinearMap.det (fderiv ℝ φ Y).toLinearMap =
      Y.1 * LinearMap.det (fderiv ℝ F (meridionalEmbedding Y)).toLinearMap := by
  let D := fderiv ℝ F (meridionalEmbedding Y)
  let A := fderiv ℝ φ Y
  have hD : D.comp meridionalEmbedding = meridionalEmbedding.comp A :=
    ((hF.hasFDerivAt.comp Y meridionalEmbedding.hasFDerivAt).congr_of_eventuallyEq hplane.symm).unique
      (meridionalEmbedding.hasFDerivAt.comp Y hφ.hasFDerivAt)
  have hline := hF.hasFDerivAt
  rw [← cylindricalPoint_zero] at hline
  have hθ : D (Y.1 • e 1) = (φ Y).1 • e 1 := by
    simpa only [D, cylindricalPoint_zero] using ((hline.comp_hasDerivAt 0 (cylindricalPoint_deriv Y)).congr_of_eventuallyEq horbit.symm).unique
      (cylindricalPoint_deriv (φ Y))
  have hor (v : ℝ × ℝ) : D (meridionalEmbedding v) = meridionalEmbedding (A v) :=
    congrArg (fun L : (ℝ × ℝ) →L[ℝ] Space => L v) hD
  have hx := hor (1,0)
  have hz := hor (0,1)
  simp [meridionalEmbedding] at hx hz
  have hmid := congrArg (fun p : Space => p 1) hθ
  simp [PiLp.smul_apply, e] at hmid
  change (φ Y).1 * LinearMap.det A.toLinearMap = Y.1 * LinearMap.det D.toLinearMap
  rw [meridional_det, cartesian_det, hx, hz]
  simp [PiLp.add_apply, PiLp.smul_apply, e]
  linear_combination ((A (0,1)).1 * (A (1,0)).2 - (A (1,0)).1 * (A (0,1)).2) * hmid

end
end EulerBlowup
