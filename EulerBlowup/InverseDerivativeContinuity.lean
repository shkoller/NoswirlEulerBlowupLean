import EulerBlowup.FlowLabelDerivative
import Mathlib.Analysis.Calculus.FDeriv.Comp

/-! Continuity in time of the derivative of an inverse family, uniformly in space. -/
namespace EulerBlowup
open Set Filter Metric
open scoped Topology NNReal
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Uniform spatial Hölder control of the forward differential transfers
time continuity of the map and its differential to the inverse differential. -/
theorem inverse_derivative_time_continuous {α : ℝ} (hp:0<α) {I : Set ℝ}
    {F A : ℝ → E → E} {P : ℝ≥0} {H M L : ℝ} (hH : 0≤H)
    (hf : ∀ s∈I, Differentiable ℝ (F s)) (ha : ∀ s∈I, Differentiable ℝ (A s))
    (left : ∀ s∈I, Function.LeftInverse (A s) (F s))
    (right : ∀ s∈I, Function.RightInverse (A s) (F s)) (lip : ∀ s∈I, LipschitzWith P (A s))
    (hspace : ∀ t∈I, ∀ x y, ‖fderiv ℝ (F t) x - fderiv ℝ (F t) y‖≤H*‖x-y‖^α)
    (hvel : ∀ t∈I, ∀ s∈I, ∀ y, ‖F s y-F t y‖ ≤ M*‖s-t‖)
    (hdt : ∀ t∈I, ∀ s∈I, ∀ y, ‖fderiv ℝ (F s) y-fderiv ℝ (F t) y‖ ≤ L*‖s-t‖) :
    ∀ t∈I, ∀ ε>0, ∀ᶠ s in 𝓝[I] t, ∀ x, ‖fderiv ℝ (A s) x-fderiv ℝ (A t) x‖≤ε := by
  intro t ht ε hε
  let g := fun s:ℝ => (P:ℝ)^2*(H*((P:ℝ)*M*‖s-t‖)^α+L*‖s-t‖)
  have cg : Continuous g := by
    dsimp only [g]
    exact continuous_const.mul ((continuous_const.mul
      ((continuous_const.mul (continuous_id.sub continuous_const).norm).rpow_const
        (fun _ => Or.inr hp.le))).add (continuous_const.mul (continuous_id.sub continuous_const).norm))
  have small : ∀ᶠ s in 𝓝[I] t, g s<ε := (cg.continuousAt.eventually_lt_const
    (by simpa only [g,sub_self,norm_zero,mul_zero,Real.zero_rpow hp.ne',add_zero] using hε : g t<ε)).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin,small] with s hs hε'
  intro x
  let As := fderiv ℝ (A s) x
  let At := fderiv ℝ (A t) x
  let Fs := fderiv ℝ (F s) (A s x)
  let Ft := fderiv ℝ (F t) (A t x)
  have id₁ : As.comp Fs = ContinuousLinearMap.id ℝ E := by
    have d := (ha s hs (F s (A s x))).hasFDerivAt.comp (A s x) (hf s hs (A s x)).hasFDerivAt
    rw [right s hs x] at d
    have ee : A s ∘ F s = id := funext (left s hs)
    rw [ee] at d
    exact d.fderiv.symm.trans fderiv_id
  have id₂ : Ft.comp At = ContinuousLinearMap.id ℝ E := by
    have d := (hf t ht (A t x)).hasFDerivAt.comp x (ha t ht x).hasFDerivAt
    have ee : F t ∘ A t = id := funext (right t ht)
    rw [ee] at d
    exact d.fderiv.symm.trans fderiv_id
  have alg : As-At = (As.comp (Ft-Fs)).comp At := by
    ext y
    simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.sub_apply,map_sub]
    have h₁ := congrArg (fun D : E →L[ℝ] E => D (At y)) id₁
    have h₂ := congrArg (fun D : E →L[ℝ] E => D y) id₂
    change As (Fs (At y))=At y at h₁
    change Ft (At y)=y at h₂
    rw [h₁,h₂]
  have distA : ‖A s x-A t x‖ ≤ (P:ℝ)*M*‖s-t‖ := by
    have d := (lip s hs).norm_sub_le x (F s (A t x))
    rw [left s hs] at d
    have v := hvel t ht s hs (A t x)
    rw [right t ht,norm_sub_rev] at v
    exact d.trans ((mul_le_mul_of_nonneg_left v P.coe_nonneg).trans_eq (mul_assoc ..).symm)
  have derivF : ‖Ft-Fs‖ ≤ H*((P:ℝ)*M*‖s-t‖)^α+L*‖s-t‖ := by
    rw [norm_sub_rev]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (fderiv ℝ (F s) (A t x)) _).trans (add_le_add ?_ (hdt t ht s hs _))
    exact (hspace s hs _ _).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) distA hp.le) hH)
  change ‖As-At‖≤ε
  rw [alg]
  have a₁ : ‖As‖ ≤ P := norm_fderiv_le_of_lipschitz ℝ (lip s hs)
  have a₂ : ‖At‖ ≤ P := norm_fderiv_le_of_lipschitz ℝ (lip t ht)
  calc
    _ ≤ ‖As.comp (Ft-Fs)‖*‖At‖ := (As.comp (Ft-Fs)).opNorm_comp_le At
    _ ≤ ((P:ℝ)*(H*((P:ℝ)*M*‖s-t‖)^α+L*‖s-t‖))*P :=
      mul_le_mul ((As.opNorm_comp_le _).trans (mul_le_mul a₁ derivF (norm_nonneg _) P.coe_nonneg))
        a₂ (norm_nonneg _) (mul_nonneg P.coe_nonneg ((norm_nonneg _).trans derivF))
    _ = g s := by dsimp only [g];ring
    _ ≤ ε := hε'.le

end
end EulerBlowup
