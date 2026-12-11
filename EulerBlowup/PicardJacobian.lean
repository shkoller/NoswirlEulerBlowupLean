import EulerBlowup.PicardRelativeGeometry
import EulerBlowup.FlowJacobian

/-! Incompressibility for flows obtained by iteration on the displacement. -/
namespace EulerBlowup
open Set Function
noncomputable section

/-- Evaluation of the spatial derivative is continuous linear on displacements. -/
def displacementGradientEval (α : ℝ) (x : Space) :
    holderDisplacement α →L[ℝ] (Space →L[ℝ] Space) :=
  LinearMap.mkContinuous
    { toFun := fun f => f.val.2.1 x
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 (fun f => by simpa only [one_mul,←holderDisplacement.derivative] using
      ((holderDisplacement.bounds f).1 x).2)

/-- The Banach-space derivative gives the variational equation by continuous
linear evaluation. A divergence-free recovered velocity therefore makes the
Jacobian identically one, including at the time endpoints. -/
theorem picard_flow_jacobian_one {α T : ℝ} (hT : 0≤T)
    (f v : ℝ → holderDisplacement α) (u : ℝ → Space → Space) (init : f 0=0)
    (ode : ∀ t ∈ Icc 0 T, HasDerivWithinAt f (v t) (Icc 0 T) t)
    (rep : ∀ t ∈ Icc 0 T, ((v t).val.1 : Space → Space)=u t ∘ picardTrialMap (f t))
    (reg : ∀ t ∈ Icc 0 T, Differentiable ℝ (u t))
    (div : ∀ t ∈ Icc 0 T, ∀ x, (fderiv ℝ (u t) x).trace ℝ Space=0)
    {s : ℝ} (hs : s ∈ Icc 0 T) (x : Space) :
    LinearMap.det (fderiv ℝ (picardTrialMap (f s)) x).toLinearMap=1 := by
  let D := fun t => fderiv ℝ (picardTrialMap (f t)) x
  let B := fun t => fderiv ℝ (u t) (picardTrialMap (f t) x)
  apply jacobian_eq_one_of_variational_eq (I := Icc 0 T) (D := D) (B := B) (convex_Icc ..)
    (left_mem_Icc.mpr hT) _ (fun t ht => div t ht _) _ hs
  · intro t ht
    have traj : Differentiable ℝ (picardTrialMap (f t)) :=
      differentiable_id.add ((holderDisplacement.regular (f t)).differentiable one_ne_zero)
    have dvd : displacementGradientEval α x (v t)=(B t).comp (D t) := by
      change (v t).val.2.1 x=_
      rw [←holderDisplacement.derivative,rep t ht]
      exact fderiv_comp x (reg t ht _) (traj x)
    have h := ((displacementGradientEval α x).hasFDerivAt.comp_hasDerivWithinAt t (ode t ht)).const_add
      (ContinuousLinearMap.id ℝ Space)
    change HasDerivWithinAt (fun a => ContinuousLinearMap.id ℝ Space+displacementGradientEval α x (f a))
      (displacementGradientEval α x (v t)) (Icc 0 T) t at h
    rw [dvd] at h
    have eq (a : ℝ) : D a=ContinuousLinearMap.id ℝ Space+displacementGradientEval α x (f a) := by
      rw [show D a=_ from picard_trial_gradient (f a) x,holderDisplacement.derivative]
      rfl
    simpa only [funext eq] using h
  · change fderiv ℝ (picardTrialMap (f 0)) x=_
    rw [init]
    have zero : picardTrialMap (0 : holderDisplacement α)=id := funext (fun a => add_zero a)
    rw [zero,fderiv_id]

end
end EulerBlowup
