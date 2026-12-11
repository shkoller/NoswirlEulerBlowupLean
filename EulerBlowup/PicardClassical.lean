import EulerBlowup.PicardPressure
import EulerBlowup.PicardMomentum
import EulerBlowup.PicardVorticityEquation
import EulerBlowup.PicardEulerian
import EulerBlowup.PicardSolenoidal
import EulerBlowup.HolderExponentRestriction

/-! A positive uniform lifespan for the Cartesian Euler equation obtained from material Picard iteration. -/
namespace EulerBlowup
open Set Metric MeasureTheory Function Filter
open scoped Topology
noncomputable section

theorem picard_classical_local_existence {α : ℝ} (hp : 0<α) (hu : α<1)
    (S K : ℝ) (hK : 0≤K) :
    ∃ T : ℝ, 0<T ∧ ∀ v : Space → Space, ContDiff ℝ 1 v → MemLp v 2 volume →
      tsupport (velocityCurl v) ⊆ closedBall 0 S →
      (∀ x, (fderiv ℝ v x).trace ℝ Space=0) →
      (∀ x, ‖fderiv ℝ v x‖≤K) → (∀ x y, ‖fderiv ℝ v x-fderiv ℝ v y‖≤K*‖x-y‖^α) →
      ∃ (u : Space → ℝ → Space) (p : Space → ℝ → ℝ),
        ClassicalEulerOn (α/2) (Icc 0 T) v u p ∧
        ContinuousOn (fun z : Space × ℝ => gradient (p · z.2) z.1) (univ ×ˢ Icc 0 T) := by
  let H := ‖curlOfGradient‖*K
  have hH : 0≤H := mul_nonneg (norm_nonneg curlOfGradient) hK
  obtain ⟨T,hT,flow⟩ := picard_biot_local_flow hp hu S H hH
  refine ⟨T,hT,fun v rv lv supp dv bound hh => ?_⟩
  let ω := velocityCurl v
  have hc : Continuous ω := curlOfGradient.continuous.comp (rv.continuous_fderiv one_ne_zero)
  have hw : HasCompactSupport ω := (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) supp
  have size (x) : ‖ω x‖≤H := (curlOfGradient.le_opNorm _).trans (mul_le_mul_of_nonneg_left (bound x) (norm_nonneg curlOfGradient))
  have hold (x y) : ‖ω x-ω y‖≤H*‖x-y‖^α := by
    change ‖curlOfGradient _-curlOfGradient _‖≤_
    rw [←map_sub]
    exact (curlOfGradient.le_opNorm _).trans ((mul_le_mul_of_nonneg_left (hh x y) (norm_nonneg curlOfGradient)).trans_eq (mul_assoc ..).symm)
  have sol (ψ : Space → ℝ) (hψ : ContDiff ℝ 1 ψ) : (∫ x, fderiv ℝ ψ x (ω x))=0 :=
    velocityCurl_gradient_test rv hw hψ
  obtain ⟨f,V,init,cf,cV,banach,point⟩ := flow ω hc supp size hold sol
  have small t (ht : t∈Icc 0 T) := (point t ht).1
  have ode t (ht : t∈Icc 0 T) := (banach t ht).1
  have det t (ht : t∈Icc 0 T) a := ((point t ht).2 a).2
  obtain ⟨u,ct,sp⟩ := picard_eulerian_velocity hp hu ω hc supp size hold sol f cf small det
  have reg t (ht : t∈Icc 0 T) := (sp t ht).1.1
  have diff t (ht : t∈Icc 0 T) := (reg t ht).differentiable one_ne_zero
  have kernel t (ht : t∈Icc 0 T) a := ((sp t ht).2.2.2.2 a).symm
  have vel t (ht : t∈Icc 0 T) a := ((banach t ht).2 a).trans (kernel t ht a)
  have curl t (ht : t∈Icc 0 T) := (sp t ht).2.2.2.1
  have motion t (ht : t∈Icc 0 T) : ((V t).val.1 : Space → Space)=(u · t) ∘ picardTrialMap (f t) :=
    funext (vel t ht)
  obtain ⟨b,cb,der⟩ := picard_eulerian_acceleration hc hw f V u cf cV ode small vel kernel diff ct
  have bc : ContinuousOn (fun z : Space × ℝ => b z.1 z.2) (univ ×ˢ Icc 0 T) :=
    cb.comp continuous_swap.continuousOn (fun z hz => ⟨hz.2,hz.1⟩)
  have uc : ContinuousOn (fun z : Space × ℝ => u z.1 z.2) (univ ×ˢ Icc 0 T) :=
    joint_continuity_of_uniform_time (fun t ht => (reg t ht).continuous)
      (fun t ht ε he => (ct t ht ε he).mono (fun _ h x => (h.2.1 x).1))
  have duc : ContinuousOn (fun z : Space × ℝ => fderiv ℝ (u · z.2) z.1) (univ ×ˢ Icc 0 T) :=
    joint_continuity_of_uniform_time (v := fun x t => fderiv ℝ (u · t) x)
      (fun t ht => (reg t ht).continuous_fderiv one_ne_zero)
      (fun t ht ε he => (ct t ht ε he).mono (fun _ h x => (h.2.1 x).2))
  have solU t (ht : t∈Icc 0 T) (ψ : Space → ℝ) (hψ : ContDiff ℝ 1 ψ) :
      (∫ x, fderiv ℝ ψ x (velocityCurl (u · t) x))=0 := by
    obtain ⟨A,left,right,_,_⟩ := picard_trial_inverse (f t) (small t ht)
    apply picard_pushforward_divergence (Φ := picardTrialMap (f t)) (ω := ω)
      (contDiff_id.add (holderDisplacement.regular (f t)))
      (bijective_iff_has_inverse.mpr ⟨A,left,right⟩) _ _ sol hψ
    · intro a; rw [det t ht]; norm_num
    · intro a; rw [det t ht,inv_one,one_smul]; exact curl t ht a
  obtain ⟨p,grad,pc⟩ := picard_pressure_of_material_acceleration hT b bc (fun t ht ψ test hs =>
    picard_acceleration_weak_curl_interior u b reg (bc.sub (duc.clm_apply uc)) der solU ht ψ test hs
      (picard_weak_vorticity_equation f V u ω hc hw ode small cV diff det motion curl ψ
        (test.of_le (by simp)) hs ht))
  have at0 : (0:ℝ)∈Icc 0 T := left_mem_Icc.mpr hT.le
  have zero : picardTrialMap (f 0)=id := by rw [init]; exact funext (fun a => add_zero a)
  have ini : (u · 0)=v := by
    apply eq_of_div_curl_memLp_two (reg 0 at0) rv (sp 0 at0).2.1 lv
    · exact fun x => ((sp 0 at0).2.2.1 x).trans (dv x).symm
    · funext a
      simpa only [zero,id_eq,fderiv_id,ContinuousLinearMap.id_apply] using curl 0 at0 a
  refine ⟨u,p,⟨congrFun ini,fun s hs => ⟨(sp s hs).1.lowerExponent (by linarith) (by linarith),
    (sp s hs).2.1⟩,ct,fun s hs x => (grad s hs x).differentiableAt,
    fun s hs => (sp s hs).2.2.1,fun s hs x => ?_⟩,pc⟩
  rw [(grad s hs x).gradient,neg_neg]
  exact der s hs x

end
end EulerBlowup
