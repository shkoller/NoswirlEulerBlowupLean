import EulerBlowup.NewtonCurl

/-! The Cartesian curl inherits the spatial Hölder exponent of the velocity gradient. -/
namespace EulerBlowup
noncomputable section

/-- The alternating part of a Cartesian velocity gradient, in cyclic coordinates. -/
def curlOfGradient : (Space →L[ℝ] Space) →L[ℝ] Space :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A => WithLp.toLp 2 (fun i : Fin 3 =>
        (A (EuclideanSpace.single (i+1) 1)) (i+2) -
        (A (EuclideanSpace.single (i+2) 1)) (i+1))
      map_add' := by intro A B; ext i; exact add_sub_add_comm _ _ _ _
      map_smul' := by intro c A; ext i; exact (mul_sub _ _ _).symm }

theorem IsHolderVelocity.curl_regular {α : ℝ} {v : Space → Space} (hv : IsHolderVelocity α v) :
    Continuous (velocityCurl v) ∧ ∃ H : ℝ, 0≤H ∧
      ∀ x y, ‖velocityCurl v x - velocityCurl v y‖ ≤ H*‖x-y‖^α := by
  obtain ⟨hd,K,hK,_,hgrad⟩ := hv
  change Continuous (curlOfGradient ∘ fderiv ℝ v) ∧ _
  refine ⟨curlOfGradient.continuous.comp (hd.continuous_fderiv one_ne_zero),
    ‖curlOfGradient‖*K,mul_nonneg curlOfGradient.opNorm_nonneg hK,?_⟩
  intro x y
  change ‖curlOfGradient (fderiv ℝ v x)-curlOfGradient (fderiv ℝ v y)‖ ≤ _
  rw [←map_sub,mul_assoc]
  exact (curlOfGradient.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hgrad x y) curlOfGradient.opNorm_nonneg)

end
end EulerBlowup
