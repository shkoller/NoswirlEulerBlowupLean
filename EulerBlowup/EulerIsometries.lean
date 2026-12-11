import EulerBlowup.Cartesian
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! Orthogonal invariance in the full Hölder and energy topology of the classical Euler class. -/
namespace EulerBlowup
open MeasureTheory Set Filter
open scoped Topology RealInnerProductSpace
noncomputable section

private def orthogonalDerivative (O : Space ≃ₗᵢ[ℝ] Space) (A : Space →L[ℝ] Space) : Space →L[ℝ] Space :=
  O.symm.toLinearIsometry.toContinuousLinearMap.comp (A.comp O.toLinearIsometry.toContinuousLinearMap)

private theorem orthogonalDerivative_norm (O : Space ≃ₗᵢ[ℝ] Space) (A : Space →L[ℝ] Space) :
    ‖orthogonalDerivative O A‖ = ‖A‖ := by
  rw [orthogonalDerivative,LinearIsometry.norm_toContinuousLinearMap_comp,ContinuousLinearMap.opNorm_comp_linearIsometryEquiv]

private theorem orthogonalDerivative_sub (O : Space ≃ₗᵢ[ℝ] Space) (A B : Space →L[ℝ] Space) :
    orthogonalDerivative O A - orthogonalDerivative O B = orthogonalDerivative O (A-B) := by
  ext x; simp [orthogonalDerivative]

private theorem orthogonal_fderiv (O : Space ≃ₗᵢ[ℝ] Space) {v : Space → Space}
    (hv : Differentiable ℝ v) (x : Space) :
    fderiv ℝ (fun x => O.symm (v (O x))) x = orthogonalDerivative O (fderiv ℝ v (O x)) :=
  (O.symm.toLinearIsometry.toContinuousLinearMap.hasFDerivAt.comp x
    ((hv _).hasFDerivAt.comp x O.toLinearIsometry.toContinuousLinearMap.hasFDerivAt)).fderiv

/-- The gradient transforms by the inverse orthogonal map. -/
theorem orthogonal_gradient (O : Space ≃ₗᵢ[ℝ] Space) {f : Space → ℝ}
    (hf : Differentiable ℝ f) (x : Space) :
    gradient (fun x => f (O x)) x = O.symm (gradient f (O x)) := by
  apply ext_inner_right ℝ
  intro y
  have d : DifferentiableAt ℝ (fun x => f (O x)) x := (hf _).comp x O.toLinearIsometry.toContinuousLinearMap.differentiableAt
  rw [inner_gradient_left d,
    O.symm.inner_map_eq_flip,inner_gradient_left (hf _)]
  exact congrArg (fun A : Space →L[ℝ] ℝ => A y)
    (((hf _).hasFDerivAt.comp x O.toLinearIsometry.toContinuousLinearMap.hasFDerivAt).fderiv)

private theorem orthogonal_eLpNorm (O : Space ≃ₗᵢ[ℝ] Space) {v : Space → Space}
    (hv : AEStronglyMeasurable v volume) :
    eLpNorm (fun x => O.symm (v (O x))) 2 volume = eLpNorm v 2 volume := by
  refine (eLpNorm_congr_norm_ae (g := v ∘ O) (Eventually.of_forall (fun x => O.symm.norm_map _))).trans ?_
  exact eLpNorm_comp_measurePreserving hv O.measurePreserving

/-- Spatial orthogonal changes of variables preserve all six fields of the
classical Euler predicate, including continuity in the full Hölder seminorm. -/
theorem ClassicalEulerOn.orthogonal {α : ℝ} {I : Set ℝ} {u₀ : Space → Space}
    {u : Space → ℝ → Space} {p : Space → ℝ → ℝ}
    (he : ClassicalEulerOn α I u₀ u p) (O : Space ≃ₗᵢ[ℝ] Space) :
    ClassicalEulerOn α I (fun x => O.symm (u₀ (O x))) (fun x t => O.symm (u (O x) t))
      (fun x t => p (O x) t) := by
  have du t (ht:t∈I) := (he.space_regular t ht).1.1.differentiable one_ne_zero
  have distO (x y : Space) : ‖O x-O y‖ = ‖x-y‖ := by rw [←map_sub,O.norm_map]
  constructor
  · exact fun x => congrArg O.symm (he.initial _)
  · intro t ht
    obtain ⟨reg,lp⟩ := he.space_regular t ht
    have c := O.symm.toLinearIsometry.toContinuousLinearMap.contDiff.comp (reg.1.comp O.toLinearIsometry.toContinuousLinearMap.contDiff)
    obtain ⟨_,K,hK,hb,hH⟩ := reg
    refine ⟨⟨c,K,hK,fun x => ?_,fun x y => ?_⟩,⟨c.continuous.aestronglyMeasurable,?_⟩⟩
    · rw [O.symm.norm_map,orthogonal_fderiv O (du t ht),orthogonalDerivative_norm]
      exact hb _
    · rw [orthogonal_fderiv O (du t ht),orthogonal_fderiv O (du t ht),orthogonalDerivative_sub,orthogonalDerivative_norm]
      simpa only [distO] using hH (O x) (O y)
    · rw [orthogonal_eLpNorm O lp.1];exact lp.2
  · intro t ht ε hε
    filter_upwards [he.path_continuous t ht ε hε,self_mem_nhdsWithin] with s hs hsI
    refine ⟨?_,fun x => ?_,fun x y => ?_⟩
    · simp_rw [←map_sub]
      have eq := orthogonal_eLpNorm (v := fun x => u x s - u x t) O ((he.space_regular s hsI).2.1.sub (he.space_regular t ht).2.1)
      exact eq.trans_lt hs.1
    · rw [←map_sub,O.symm.norm_map,orthogonal_fderiv O (du s hsI),orthogonal_fderiv O (du t ht),
        orthogonalDerivative_sub,orthogonalDerivative_norm]
      exact hs.2.1 _
    · simp_rw [orthogonal_fderiv O (du s hsI),orthogonal_fderiv O (du t ht),orthogonalDerivative_sub,
        orthogonalDerivative_norm]
      simpa only [distO] using hs.2.2 (O x) (O y)
  · exact fun t ht => (he.pressure_differentiable t ht).comp O.toLinearIsometry.toContinuousLinearMap.differentiable
  · intro t ht x
    rw [orthogonal_fderiv O (du t ht)]
    exact (LinearMap.trace_conj' (fderiv ℝ (u · t) (O x)).toLinearMap O.symm.toLinearEquiv).trans
      (he.divergence_free t ht _)
  · intro t ht x
    have H := O.symm.toLinearIsometry.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt t (he.euler t ht (O x))
    rw [orthogonal_gradient O (he.pressure_differentiable t ht),orthogonal_fderiv O (du t ht)]
    simpa [orthogonalDerivative] using H

end
end EulerBlowup
