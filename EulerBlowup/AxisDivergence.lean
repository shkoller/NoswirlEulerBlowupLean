import EulerBlowup.Cartesian
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.LinearAlgebra.Trace

/-! The axial and radial derivatives of a no-swirl velocity on the symmetry axis. -/
namespace EulerBlowup
open Filter
open scoped Topology
noncomputable section

private abbrev basisVector (i : Fin 3) : Space := EuclideanSpace.single i 1

private theorem axial_component_hasDerivAt {v : Space → Space} {a : Space}
    (hv : DifferentiableAt ℝ v a) (i j : Fin 3) :
    HasDerivAt (fun r : ℝ => v (a + r • basisVector j) i)
      (fderiv ℝ v a (basisVector j) i) 0 := by
  have hline : HasDerivAt (fun r : ℝ => a + r • basisVector j) (basisVector j) 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const (basisVector j)).const_add a
  have h := ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp a hv.hasFDerivAt)
  have ht : a + (0:ℝ) • basisVector j = a := by simp
  have h' := h
  rw [← ht] at h'
  simpa using h'.comp_hasDerivAt 0 hline

/-- Incompressibility gives twice the signed radial derivative on the axis
as the negative axial derivative, at every height. -/
theorem axial_derivative_of_noSwirl {I : Set ℝ} {u : Space → ℝ → Space} {t : ℝ}
    (ht : t ∈ I) (hn : NoSwirlOn I u) (z : ℝ)
    (hv : DifferentiableAt ℝ (u · t) (EuclideanSpace.single 2 z))
    (hd : LinearMap.trace ℝ Space (fderiv ℝ (u · t) (EuclideanSpace.single 2 z)).toLinearMap = 0) :
    2 * fderiv ℝ (u · t) (EuclideanSpace.single 2 z) (EuclideanSpace.single 0 1) 0 =
      -fderiv ℝ (u · t) (EuclideanSpace.single 2 z) (EuclideanSpace.single 2 1) 2 := by
  let a : Space := EuclideanSpace.single 2 z
  let D := fderiv ℝ (u · t) a
  obtain ⟨ur,uz,hu⟩ := hn
  have heq (r : ℝ) : u (a + r • basisVector 0) t 0 = u (a + r • basisVector 1) t 1 := by
    rw [hu t ht, hu t ht]
    simp [a, basisVector, cylindricalRadius, PiLp.add_apply, PiLp.smul_apply]
  have hrad : D (basisVector 0) 0 = D (basisVector 1) 1 := by
    have h := axial_component_hasDerivAt hv 0 0
    rw [funext heq] at h
    exact h.unique (axial_component_hasDerivAt hv 1 1)
  have htrace : D (basisVector 0) 0 + D (basisVector 1) 1 + D (basisVector 2) 2 = 0 := by
    change LinearMap.trace ℝ Space D.toLinearMap = 0 at hd
    rw [LinearMap.trace_eq_matrix_trace ℝ (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis] at hd
    simpa only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply,
      OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply, Fin.sum_univ_three] using hd
  change 2 * D (basisVector 0) 0 = -D (basisVector 2) 2
  linarith

/-- Equation (2.4), with the quotient on both sides of the signed radial axis. -/
theorem radial_quotient_on_axis {I : Set ℝ} {u : Space → ℝ → Space} {t : ℝ}
    (ht : t ∈ I) (hn : NoSwirlOn I u) (z : ℝ)
    (hv : DifferentiableAt ℝ (u · t) (EuclideanSpace.single 2 z))
    (hd : LinearMap.trace ℝ Space (fderiv ℝ (u · t) (EuclideanSpace.single 2 z)).toLinearMap = 0) :
    Tendsto (fun r : ℝ => u (EuclideanSpace.single 2 z + r • EuclideanSpace.single 0 1) t 0 / r)
      (𝓝[≠] 0) (𝓝 (-(fderiv ℝ (u · t) (EuclideanSpace.single 2 z)
        (EuclideanSpace.single 2 1) 2)/2)) := by
  have heq := axial_derivative_of_noSwirl ht hn z hv hd
  have hl := (axial_component_hasDerivAt hv 0 0).tendsto_slope_zero
  obtain ⟨ur,uz,hrepr⟩ := hn
  have hzero : u (EuclideanSpace.single 2 z) t 0 = 0 := by rw [hrepr t ht]; simp
  have h := show fderiv ℝ (u · t) (EuclideanSpace.single 2 z) (basisVector 0) 0 =
      -(fderiv ℝ (u · t) (EuclideanSpace.single 2 z) (basisVector 2) 2)/2 by linarith
  simpa [hzero, h, div_eq_inv_mul] using hl

end
end EulerBlowup
