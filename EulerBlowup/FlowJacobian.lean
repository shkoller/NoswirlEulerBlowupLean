import EulerBlowup.CylindricalVolume
import Mathlib.Analysis.Calculus.MeanValue

/-! Volume preservation along the Cartesian variational equation. -/
namespace EulerBlowup
open Set
noncomputable section

private theorem det_deriv_three {I : Set ℝ} {t : ℝ}
    {A : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {B : Matrix (Fin 3) (Fin 3) ℝ}
    (ha : ∀ i j, HasDerivWithinAt (fun s => A s i j) ((B * A t) i j) I t) :
    HasDerivWithinAt (fun s => (A s).det) (B.trace * (A t).det) I t := by
  have h (i j k l m n : Fin 3) := ((ha i j).mul (ha k l)).mul (ha m n)
  have h' := (((((h 0 0 1 1 2 2).sub (h 0 0 1 2 2 1)).sub (h 0 1 1 0 2 2)).add
    (h 0 1 1 2 2 0)).add (h 0 2 1 0 2 1)).sub (h 0 2 1 1 2 0)
  simp only [Matrix.det_fin_three]
  convert h' using 1
  simp only [Pi.mul_apply, Matrix.mul_apply, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three]
  ring

private abbrev cartBasis := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis

/-- Liouville's identity along the spatial derivative of a Cartesian flow. -/
theorem jacobian_hasDerivWithinAt {I : Set ℝ} {t : ℝ} {D : ℝ → Space →L[ℝ] Space}
    {B : Space →L[ℝ] Space} (hd : HasDerivWithinAt D (B.comp (D t)) I t) :
    HasDerivWithinAt (fun s => LinearMap.det (D s).toLinearMap)
      (LinearMap.trace ℝ Space B.toLinearMap * LinearMap.det (D t).toLinearMap) I t := by
  let A := fun s => LinearMap.toMatrix cartBasis cartBasis (D s).toLinearMap
  let M := LinearMap.toMatrix cartBasis cartBasis B.toLinearMap
  have hmat : M * A t = LinearMap.toMatrix cartBasis cartBasis (B.comp (D t)).toLinearMap := by
    symm
    exact LinearMap.toMatrix_comp cartBasis cartBasis cartBasis _ _
  have hentry (i j : Fin 3) : HasDerivWithinAt (fun s => A s i j) ((M*A t) i j) I t := by
    rw [hmat]
    have h := hd.clm_apply (hasDerivWithinAt_const t I (EuclideanSpace.single j 1 : Space))
    have h' := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivWithinAt t h
    simpa [A, LinearMap.toMatrix_apply, cartBasis, OrthonormalBasis.coe_toBasis,
      EuclideanSpace.basisFun_apply] using h'
  have h := det_deriv_three hentry
  simpa only [A, M, LinearMap.det_toMatrix, ← LinearMap.trace_eq_matrix_trace] using h

theorem jacobian_eq_one_of_variational_eq {I : Set ℝ} (hI : Convex ℝ I) (h0 : 0 ∈ I)
    {D B : ℝ → Space →L[ℝ] Space} (hd : ∀ t ∈ I, HasDerivWithinAt D ((B t).comp (D t)) I t)
    (hz : ∀ t ∈ I, LinearMap.trace ℝ Space (B t).toLinearMap = 0)
    (hi : D 0 = ContinuousLinearMap.id ℝ Space) {t : ℝ} (ht : t ∈ I) :
    LinearMap.det (D t).toLinearMap = 1 := by
  have h (s : ℝ) (hs : s ∈ I) : HasDerivWithinAt (fun r => LinearMap.det (D r).toLinearMap) 0 I s := by
    simpa [hz s hs] using jacobian_hasDerivWithinAt (hd s hs)
  have heq := hI.norm_image_sub_le_of_norm_hasDerivWithin_le h (C := 0) (by simp) h0 ht
  simpa [hi, sub_eq_zero] using heq

end
end EulerBlowup
