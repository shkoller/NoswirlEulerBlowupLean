import EulerBlowup.PicardJacobian
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Differentiation of the Cauchy vorticity against a spatial test. -/
namespace EulerBlowup
open Set Metric MeasureTheory Filter Function
open scoped Topology
noncomputable section
set_option maxHeartbeats 900000

/-- The weak vorticity equation in labels. The two terms on the right
differentiate the transported test function and the vortex vector, respectively. -/
theorem picard_tested_cauchy_derivative {α T : ℝ}
    (f V : ℝ → holderDisplacement α) (ω : Space → Space) (hc : Continuous ω) (hw : HasCompactSupport ω)
    (ode : ∀ t∈Icc 0 T, HasDerivWithinAt f (V t) (Icc 0 T) t)
    (small : ∀ t∈Icc 0 T, ‖f t‖≤1/8) (cont : ContinuousOn V (Icc 0 T))
    (ψ : Space → ℝ) (test : ContDiff ℝ 1 ψ) (hsupp : HasCompactSupport ψ)
    {t : ℝ} (ht : t∈Ioo 0 T) :
    let Φ := fun s => picardTrialMap (f s)
    let U := fun s => (V s).val.1
    let Ω := fun s a => fderiv ℝ (Φ s) a (ω a)
    HasDerivAt (fun s => ∫ a, ψ (Φ s a) • Ω s a)
      (∫ a, fderiv ℝ ψ (Φ t a) (U t a) • Ω t a + ψ (Φ t a) • fderiv ℝ (U t) a (ω a)) t := by
  intro Φ U Ω
  let q := fun s a => ψ (Φ s a) • Ω s a
  let dq := fun s a => fderiv ℝ ψ (Φ s a) (U s a) • Ω s a + ψ (Φ s a) • fderiv ℝ (U s) a (ω a)
  have reg (s) : ContDiff ℝ 1 (Φ s) := contDiff_id.add (holderDisplacement.regular (f s))
  have rc (s) : Continuous (Ω s) := ((reg s).continuous_fderiv one_ne_zero).clm_apply hc
  have qc (s) : Continuous (q s) := (test.continuous.comp (reg s).continuous).smul (rc s)
  have dqc (s) : Continuous (dq s) := by
    apply Continuous.add
    · exact (((test.continuous_fderiv one_ne_zero).comp (reg s).continuous).clm_apply (V s).val.1.continuous).smul (rc s)
    · exact (test.continuous.comp (reg s).continuous).smul
        (((holderDisplacement.regular (V s)).continuous_fderiv one_ne_zero).clm_apply hc)
  obtain ⟨P,p⟩ := hsupp.exists_bound_of_continuous test.continuous
  obtain ⟨D,d⟩ := (hsupp.fderiv ℝ).exists_bound_of_continuous (test.continuous_fderiv one_ne_zero)
  obtain ⟨K,k⟩ := (isCompact_Icc : IsCompact (Icc (0:ℝ) T)).exists_bound_of_continuousOn cont
  have k0 : 0≤K := (norm_nonneg _).trans (k t (Ioo_subset_Icc_self ht))
  have d0 := (norm_nonneg _).trans (d 0)
  have p0 := (norm_nonneg _).trans (p 0)
  have maj (s) (hs : s∈Ioo 0 T) (a) : ‖dq s a‖ ≤ (2*D*K+P*K)*‖ω a‖ := by
    have b := (holderDisplacement.bounds (V s)).1 a
    have sz := k s (Ioo_subset_Icc_self hs)
    have dφ : ‖fderiv ℝ (Φ s) a‖≤2 := norm_fderiv_le_of_lipschitz ℝ (picard_trial_lipschitz (f s) (small s (Ioo_subset_Icc_self hs)))
    have first := ((fderiv ℝ ψ (Φ s a)).le_opNorm (U s a)).trans
      (mul_le_mul (d _) (b.1.trans sz) (norm_nonneg _) d0)
    have vortex := ((fderiv ℝ (Φ s) a).le_opNorm (ω a)).trans (mul_le_mul_of_nonneg_right dφ (norm_nonneg _))
    have derivative := ((fderiv ℝ (U s) a).le_opNorm (ω a)).trans
      (mul_le_mul_of_nonneg_right (b.2.trans sz) (norm_nonneg _))
    apply (norm_add_le ..).trans
    rw [norm_smul,norm_smul]
    exact (add_le_add (mul_le_mul first vortex (norm_nonneg _) (mul_nonneg d0 k0))
      (mul_le_mul (p _) derivative (norm_nonneg _) p0)).trans_eq (by ring)
  have hdiff (s) (hs : s∈Ioo 0 T) (a) : HasDerivAt (fun v => q v a) (dq s a) s := by
    have der := (ode s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
    have pos : HasDerivAt (fun v => Φ v a) (U s a) s :=
      ((displacementEval α a).hasFDerivAt.comp_hasDerivAt s der).const_add a
    have grad := ((displacementGradientEval α a).hasFDerivAt.comp_hasDerivAt s der).const_add
      (ContinuousLinearMap.id ℝ Space)
    have grad' : HasDerivAt (fun v => fderiv ℝ (Φ v) a) (fderiv ℝ (U s) a) s := by
      simpa only [Φ,U,picard_trial_gradient,holderDisplacement.derivative,displacementGradientEval,comp_apply] using grad
    have vortex := grad'.clm_apply (hasDerivAt_const s (ω a))
    simpa only [q,dq,Ω,comp_apply,Pi.smul_apply,map_zero,add_zero,zero_add,add_comm] using
      ((test.differentiable one_ne_zero (Φ s a)).hasFDerivAt.comp_hasDerivAt s pos).smul vortex
  have qs : HasCompactSupport (q t) := hw.mono (fun a ha => by
    by_contra hz
    have eq : ω a=0 := notMem_support.mp hz
    exact ha (by simp [q,Ω,eq]))
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Ioo 0 T) (F := q) (F' := dq)
    (isOpen_Ioo.mem_nhds ht) (Eventually.of_forall (fun s => (qc s).aestronglyMeasurable))
    ((qc t).integrable_of_hasCompactSupport qs) (dqc t).aestronglyMeasurable
    (Eventually.of_forall (fun a s hs => maj s hs a))
    ((hc.integrable_of_hasCompactSupport hw).norm.const_mul (2*D*K+P*K))
    (Eventually.of_forall (fun a s hs => hdiff s hs a))).2

/-- The same formula in physical coordinates. The derivative is computed
from the material ODE before either integral is changed to Eulerian variables. -/
theorem picard_weak_vorticity_equation {α T : ℝ}
    (f V : ℝ → holderDisplacement α) (u : Space → ℝ → Space) (ω : Space → Space)
    (hc : Continuous ω) (hw : HasCompactSupport ω)
    (ode : ∀ t∈Icc 0 T, HasDerivWithinAt f (V t) (Icc 0 T) t)
    (small : ∀ t∈Icc 0 T, ‖f t‖≤1/8) (cont : ContinuousOn V (Icc 0 T))
    (reg : ∀ t∈Icc 0 T, Differentiable ℝ (u · t))
    (det : ∀ t∈Icc 0 T, ∀ a, LinearMap.det (fderiv ℝ (picardTrialMap (f t)) a).toLinearMap=1)
    (motion : ∀ t∈Icc 0 T, ((V t).val.1 : Space → Space)=(u · t) ∘ picardTrialMap (f t))
    (curl : ∀ t∈Icc 0 T, ∀ a, velocityCurl (u · t) (picardTrialMap (f t) a)=
      fderiv ℝ (picardTrialMap (f t)) a (ω a))
    (ψ : Space → ℝ) (test : ContDiff ℝ 1 ψ) (hsupp : HasCompactSupport ψ) {t : ℝ} (ht : t∈Ioo 0 T) :
    HasDerivAt (fun s => ∫ x, ψ x • velocityCurl (u · s) x)
      (∫ x, fderiv ℝ ψ x (u x t) • velocityCurl (u · t) x +
        ψ x • fderiv ℝ (u · t) x (velocityCurl (u · t) x)) t := by
  let Φ := fun s => picardTrialMap (f s)
  let D := fun s a => fderiv ℝ (Φ s) a
  let W := fun s a => D s a (ω a)
  have df (s) : Differentiable ℝ (Φ s) := differentiable_id.add
    ((holderDisplacement.regular (f s)).differentiable one_ne_zero)
  have changeVars (s) (hs : s∈Icc 0 T) (A : Space → Space →L[ℝ] Space) :
      (∫ x, A x (velocityCurl (u · s) x))=∫ a, A (Φ s a) (W s a) := by
    obtain ⟨B,left,right,_,_⟩ := picard_trial_inverse (f s) (small s hs)
    apply picard_integral_pushforward (df s) (Function.bijective_iff_has_inverse.mpr ⟨B,left,right⟩)
    · intro a; rw [det s hs a]; norm_num
    · intro a; rw [det s hs a,inv_one,one_smul]; exact curl s hs a
  have value (s) (hs : s∈Icc 0 T) : (∫ x, ψ x • velocityCurl (u · s) x)=
      ∫ a, ψ (Φ s a) • W s a := changeVars s hs (fun x => ψ x • ContinuousLinearMap.id ℝ Space)
  have atT := Ioo_subset_Icc_self ht
  have chain (a) : fderiv ℝ (V t).val.1 a (ω a)=fderiv ℝ (u · t) (Φ t a) (W t a) := by
    rw [motion t atT,fderiv_comp a (reg t atT _) (df t a)]; rfl
  have rhs := changeVars t atT (fun x => fderiv ℝ ψ x (u x t) • ContinuousLinearMap.id ℝ Space +
    ψ x • fderiv ℝ (u · t) x)
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.id_apply] at rhs
  rw [rhs]
  have h := picard_tested_cauchy_derivative f V ω hc hw ode small cont ψ test hsupp ht
  change HasDerivAt (fun s => ∫ a, ψ (Φ s a) • W s a) _ t at h
  have vel (a) : (V t).val.1 a=u (Φ t a) t := congrFun (motion t atT) a
  simp only [vel,chain] at h
  exact h.congr_of_eventuallyEq (Filter.Eventually.mono (isOpen_Ioo.mem_nhds ht)
    (fun s hs => value s (Ioo_subset_Icc_self hs)))

end
end EulerBlowup
