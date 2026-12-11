import EulerBlowup.WeakEulerEnergySpace
import EulerBlowup.WeakEulerOrthogonality

/-! The exact cancellation of transport in the difference of kinetic energies. -/
namespace EulerBlowup
open Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace BoundedContinuousFunction
set_option maxHeartbeats 1000000
noncomputable section

theorem lerayProjectionL2_symmetric (a b : EulerVelocityL2) :
    ⟪lerayProjectionL2 a,b⟫=⟪a,lerayProjectionL2 b⟫ := Submodule.inner_starProjection_left_eq_right _ _ _

private theorem inner_representatives (f g : continuousEnergyField) :
    ⟪f.val.2,g.val.2⟫=∫ x, ⟪f.val.1 x,g.val.1 x⟫ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  have h : (f.val.2 : Space → Space)=ᵐ[volume] f.val.1 := f.property
  have k : (g.val.2 : Space → Space)=ᵐ[volume] g.val.1 := g.property
  filter_upwards [h,k] with x p q; rw [p,q]

theorem continuousEnergyField.l2_apply_le (A : Space →ᵇ (Space →L[ℝ] Space)) (v : continuousEnergyField) :
    ‖(continuousEnergyField.applyField A v).val.2‖≤‖A‖*‖v.val.2‖ := by
  rw [Lp.norm_def,Lp.norm_def]
  let a := continuousEnergyField.applyField A v
  have ra : (a.val.2 : Space → Space)=ᵐ[volume] a.val.1 := a.property
  have rv : (v.val.2 : Space → Space)=ᵐ[volume] v.val.1 := v.property
  have e : ∀ᵐ x ∂volume, ‖a.val.2 x‖≤‖A‖*‖v.val.2 x‖ := by
    filter_upwards [ra,rv] with x h k
    calc
      ‖a.val.2 x‖=‖A x (v.val.1 x)‖ := congrArg norm h
      _ ≤ ‖A‖*‖v.val.1 x‖ := ((A x).le_opNorm _).trans (mul_le_mul_of_nonneg_right (A.norm_coe_le_norm x) (norm_nonneg _))
      _ = _ := congrArg (fun z : Space => ‖A‖*‖z‖) k.symm
  simpa only [ENNReal.toReal_mul,ENNReal.toReal_ofReal (norm_nonneg A)] using
    ENNReal.toReal_mono (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (Lp.memLp v.val.2).2).ne
      (eLpNorm_le_mul_eLpNorm_of_ae_le_mul e 2)

theorem weak_euler_convective_energy (U V : continuousEnergyField)
    (A B : Space →ᵇ (Space →L[ℝ] Space))
    (ru : ContDiff ℝ 1 (U.val.1 : Space → Space)) (rv : ContDiff ℝ 1 (V.val.1 : Space → Space))
    (dA : ∀ x, A x=fderiv ℝ U.val.1 x) (dB : ∀ x, B x=fderiv ℝ V.val.1 x)
    (div : ∀ x, (B x).trace ℝ Space=0) :
    |⟪U.val.2-V.val.2,(continuousEnergyField.applyField A U).val.2-(continuousEnergyField.applyField B V).val.2⟫|
      ≤ ‖A‖*‖U.val.2-V.val.2‖^2 := by
  let W := U-V
  let w := (W.val.1 : Space → Space)
  have reg : ContDiff ℝ 1 w := ru.sub rv
  have D (x) : fderiv ℝ w x=(A-B) x := by
    change fderiv ℝ ((U.val.1 : Space → Space)-(V.val.1 : Space → Space)) x=A x-B x
    rw [dA,dB,fderiv_sub (ru.differentiable one_ne_zero x) (rv.differentiable one_ne_zero x)]
  let p := fun x => ⟪w x,w x⟫
  have rp : ContDiff ℝ 1 p := reg.inner ℝ reg
  have gp (x) : gradient p x=2 • (fderiv ℝ w x).adjoint (w x) := by
    apply ext_inner_right ℝ
    intro y
    rw [inner_gradient_left (rp.differentiable one_ne_zero x)]
    change fderiv ℝ (fun x => ⟪w x,w x⟫) x y = _
    rw [fderiv_inner_apply ℝ (reg.differentiable one_ne_zero x) (reg.differentiable one_ne_zero x) y]
    simp only [two_smul,inner_add_left,ContinuousLinearMap.adjoint_inner_left]
    rw [real_inner_comm (fderiv ℝ w x y) (w x)]
  have w₂ : MemLp w 2 volume := (Lp.memLp W.val.2).ae_eq W.property
  have v₂ : MemLp (V.val.1 : Space → Space) 2 volume := (Lp.memLp V.val.2).ae_eq V.property
  have g₂ : MemLp (gradient p) 2 volume := by
    have c := (InnerProductSpace.toDual ℝ Space).symm.continuous.comp (rp.continuous_fderiv one_ne_zero)
    apply w₂.of_le_mul c.aestronglyMeasurable (c := 2*‖A-B‖)
    filter_upwards with x
    change ‖gradient p x‖≤_
    rw [gp,D,two_smul]
    have b : ‖((A-B) x).adjoint (w x)‖≤‖A-B‖*‖w x‖ :=
      (((A-B) x).adjoint.le_opNorm _).trans (mul_le_mul_of_nonneg_right
        ((ContinuousLinearMap.adjoint.norm_map _).le.trans ((A-B).norm_coe_le_norm x)) (norm_nonneg _))
    exact (norm_add_le ..).trans (by linarith)
  have ortho := integral_inner_gradient_eq_zero_of_divergence_free rv v₂ (fun x => dB x ▸ div x) rp g₂
  have e (x) : ⟪gradient p x,V.val.1 x⟫=2*⟪w x,(A-B) x (V.val.1 x)⟫ := by
    rw [gp,D,two_smul,inner_add_left,ContinuousLinearMap.adjoint_inner_left,two_mul]
  simp only [e,integral_const_mul,mul_eq_zero,OfNat.ofNat_ne_zero,false_or] at ortho
  have tr : ⟪W.val.2,(continuousEnergyField.applyField (A-B) V).val.2⟫=0 := by
    rw [inner_representatives]; exact ortho
  have split : continuousEnergyField.applyField A U-continuousEnergyField.applyField B V =
      continuousEnergyField.applyField A W+continuousEnergyField.applyField (A-B) V := by
    apply continuousEnergyField.ext_point
    intro x
    change A x (U.val.1 x)-B x (V.val.1 x) = A x (U.val.1 x-V.val.1 x)+(A x-B x) (V.val.1 x)
    rw [map_sub,ContinuousLinearMap.sub_apply]; abel
  change |⟪W.val.2,(continuousEnergyField.applyField A U-continuousEnergyField.applyField B V).val.2⟫| ≤ ‖A‖*‖W.val.2‖^2
  rw [split]
  change |⟪W.val.2,(continuousEnergyField.applyField A W).val.2+(continuousEnergyField.applyField (A-B) V).val.2⟫| ≤ _
  rw [inner_add_right,tr,add_zero]
  calc
    _ ≤ ‖W.val.2‖*‖(continuousEnergyField.applyField A W).val.2‖ := abs_real_inner_le_norm ..
    _ ≤ ‖W.val.2‖*(‖A‖*‖W.val.2‖) := mul_le_mul_of_nonneg_left (continuousEnergyField.l2_apply_le A W) (norm_nonneg _)
    _ = _ := by ring

end
end EulerBlowup
