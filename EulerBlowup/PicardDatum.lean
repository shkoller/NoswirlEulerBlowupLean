import EulerBlowup.PicardEulerian
import EulerBlowup.InitialVelocityRegularity

/-! The material Euler evolution from the explicit initial datum. -/
namespace EulerBlowup
open Set Metric MeasureTheory Function
open scoped Topology
noncomputable section

/-- The initial vorticity of the manuscript satisfies the hypotheses of the
material ODE. The recovered velocity starts at the prescribed finite-energy
velocity and has its transported curl at every label. -/
theorem picard_flow_from_datum {α : ℝ} (hp : 0<α) (hu : α<1/3) (χ : RingCutoff) :
    let ω := cartesianInitialVorticity α χ
    ∃ (T : ℝ) (f V : ℝ → holderDisplacement α) (u : Space → ℝ → Space),
      0<T ∧ f 0=0 ∧ ContinuousOn f (Icc 0 T) ∧ ContinuousOn V (Icc 0 T) ∧
      (∀ t∈Icc 0 T, HasDerivWithinAt f (V t) (Icc 0 T) t) ∧
      (u · 0)=initialVelocity α χ ∧ ContinuousVelocityOn (α/2) (Icc 0 T) u ∧
      ∀ t∈Icc 0 T, IsHolderVelocity α (u · t) ∧ MemLp (u · t) 2 volume ∧
        (∀ x, (fderiv ℝ (u · t) x).trace ℝ Space=0) ∧ ∀ a,
        LinearMap.det (fderiv ℝ (picardTrialMap (f t)) a).toLinearMap=1 ∧
        velocityCurl (u · t) (picardTrialMap (f t) a)=fderiv ℝ (picardTrialMap (f t)) a (ω a) ∧
        HasDerivWithinAt (fun s => picardTrialMap (f s) a) (u (picardTrialMap (f t) a) t) (Icc 0 T) t := by
  intro ω
  have hc := cartesianInitialVorticity_continuous χ hp hu
  have compact := cartesianInitialVorticity_hasCompactSupport χ hp hu
  have supp : tsupport ω ⊆closedBall 0 3 :=
    closure_minimal (cartesianInitialVorticity_support_subset_closedBall χ hp hu) isClosed_closedBall
  obtain ⟨M,hm⟩ := compact.exists_bound_of_continuous hc
  obtain ⟨C,hC,hh⟩ := cartesianInitialVorticity_holder χ hp hu
  let H := max M C
  have hH : 0≤H := hC.trans (le_max_right ..)
  have size (a) : ‖ω a‖≤H := (hm a).trans (le_max_left ..)
  have hold (a b) : ‖ω a-ω b‖≤H*‖a-b‖^α := (hh a b).trans
    (mul_le_mul_of_nonneg_right (le_max_right ..) (Real.rpow_nonneg (norm_nonneg _) _))
  have sol (ψ : Space → ℝ) (hψ : ContDiff ℝ 1 ψ) : (∫ a, fderiv ℝ ψ a (ω a))=0 :=
    cartesianInitialVorticity_weakly_divergence_free χ hp hu hψ
  have one : α<1 := by linarith
  obtain ⟨T,hT,flow⟩ := picard_biot_local_flow hp one 3 H hH
  obtain ⟨f,V,init,cont,contV,banach,point⟩ := flow ω hc supp size hold sol
  obtain ⟨u,ctime,space⟩ := picard_eulerian_velocity hp one ω hc supp size hold sol f cont
    (fun t ht => (point t ht).1) (fun t ht a => ((point t ht).2 a).2)
  have at0 : (0:ℝ)∈Icc 0 T := left_mem_Icc.mpr hT.le
  have zero : picardTrialMap (f 0)=id := by rw [init]; exact funext (fun a => add_zero a)
  obtain ⟨reg,l2,div,curl,_⟩ := space 0 at0
  have ini : (u · 0)=initialVelocity α χ := by
    obtain ⟨ri,ei,ci,_⟩ := initialVelocity_main_data χ hp hu
    apply eq_of_div_curl_memLp_two reg.1 ri.1 l2 ei
    · exact fun x => (div x).trans (initialVelocity_divergence_free χ hp hu x).symm
    · funext a
      simpa only [ci,zero,id_eq,fderiv_id,ContinuousLinearMap.id_apply] using curl a
  refine ⟨T,f,V,u,hT,init,cont,contV,fun t ht => (banach t ht).1,ini,ctime,fun t ht => ?_⟩
  obtain ⟨sp,en,dv,cv,mat⟩ := space t ht
  refine ⟨sp,en,dv,fun a => ⟨((point t ht).2 a).2,cv a,?_⟩⟩
  rw [mat a]
  exact ((point t ht).2 a).1

end
end EulerBlowup
