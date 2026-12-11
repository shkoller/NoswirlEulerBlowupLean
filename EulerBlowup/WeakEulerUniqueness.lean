import EulerBlowup.WeakEulerProjected
import EulerBlowup.WeakEulerConvection

/-! Finite-energy uniqueness from the time-integrated Euler equation. -/
namespace EulerBlowup
open Set Filter MeasureTheory Metric Function
open scoped Topology RealInnerProductSpace BoundedContinuousFunction
set_option maxHeartbeats 1500000
noncomputable section

private theorem weak_euler_energy_derivative {T : ℝ} {u : Space → ℝ → Space}
    (weak : WeakEulerMomentumOn (Icc 0 T) u)
    (reg : ∀ t∈Icc 0 T, ContDiff ℝ 1 (u · t))
    (div : ∀ t∈Icc 0 T, ∀ x, (fderiv ℝ (u · t) x).trace ℝ Space=0)
    (U : ℝ → continuousEnergyField) (D : ℝ → (Space →ᵇ (Space →L[ℝ] Space)))
    (cU : Continuous U) (cD : Continuous D)
    (rep : ∀ t∈Icc 0 T, ∀ x, (U t).val.1 x=u x t ∧ D t x=fderiv ℝ (u · t) x)
    (t : ℝ) (ht : t∈Ico 0 T) :
    HasDerivWithinAt (fun s => (U s).val.2) (-lerayProjectionL2 (continuousEnergyField.applyField (D t) (U t)).val.2) (Ici t) t := by
  let F : ℝ → continuousEnergyField := fun s => continuousEnergyField.applyField (D s) (U s)
  have pair : Continuous (fun s : ℝ => (D s,U s)) := cD.prodMk cU
  have cF : Continuous F := by
    exact @Continuous.comp ℝ ((Space →ᵇ (Space →L[ℝ] Space)) × continuousEnergyField) continuousEnergyField _ _ _ (fun s : ℝ => (D s,U s)) (fun z => continuousEnergyField.applyField z.1 z.2) continuousEnergyField.continuous_applyField pair
  have cL : Continuous (fun s => (F s).val.2) := continuousEnergyField.toL2.continuous.comp cF
  have eq s (hs : s∈Icc 0 T) := weak_euler_projected_equation weak reg div U F cF
    (fun r hr x => ⟨(rep r hr x).1,by change D r x ((U r).val.1 x)=_; rw [(rep r hr x).1,(rep r hr x).2]⟩) s hs
  have der := intervalIntegral.integral_hasDerivAt_right (cL.intervalIntegrable (μ := volume) 0 t)
    cL.stronglyMeasurable.stronglyMeasurableAtFilter cL.continuousAt
  have H := (lerayProjectionL2.hasFDerivAt.comp_hasDerivAt t der).const_sub (U 0).val.2
  apply H.hasDerivWithinAt.congr_of_eventuallyEq
  · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht.2)] with s hs he
    exact eq s ⟨ht.1.trans hs,he.le⟩
  · exact eq t (Ico_subset_Icc_self ht)

/-- Two divergence-free velocities in the manuscript's time and space topology
with the same initial value coincide if each satisfies the solenoidal weak momentum equation. -/
theorem weak_euler_velocity_unique {α T : ℝ} (hT : 0≤T) {u v : Space → ℝ → Space}
    (regU : ∀ t∈Icc 0 T, IsHolderVelocity α (u · t) ∧ MemLp (u · t) 2 volume)
    (regV : ∀ t∈Icc 0 T, IsHolderVelocity α (v · t) ∧ MemLp (v · t) 2 volume)
    (ctU : ContinuousVelocityOn α (Icc 0 T) u) (ctV : ContinuousVelocityOn α (Icc 0 T) v)
    (dvU : ∀ t∈Icc 0 T, ∀ x, (fderiv ℝ (u · t) x).trace ℝ Space=0)
    (dvV : ∀ t∈Icc 0 T, ∀ x, (fderiv ℝ (v · t) x).trace ℝ Space=0)
    (wU : WeakEulerMomentumOn (Icc 0 T) u) (wV : WeakEulerMomentumOn (Icc 0 T) v)
    (ini : ∀ x, u x 0=v x 0) : ∀ t∈Icc 0 T, (u · t)=(v · t) := by
  obtain ⟨U,A,cU,cA,rU⟩ := weak_euler_paths hT regU ctU
  obtain ⟨V,B,cV,cB,rV⟩ := weak_euler_paths hT regV ctV
  let w := fun t => (U t).val.2-(V t).val.2
  let F := fun t => (continuousEnergyField.applyField (A t) (U t)).val.2-
    (continuousEnergyField.applyField (B t) (V t)).val.2
  let E := fun t => ‖w t‖^2
  let e := fun t => 2*⟪w t,-lerayProjectionL2 (F t)⟫
  have eqU t (ht : t∈Icc 0 T) : ((U t).val.1 : Space → Space)=(u · t) := funext fun x => (rU t ht x).1
  have eqV t (ht : t∈Icc 0 T) : ((V t).val.1 : Space → Space)=(v · t) := funext fun x => (rV t ht x).1
  have der t (ht : t∈Ico 0 T) : HasDerivWithinAt E (e t) (Ici t) t := by
    have a := weak_euler_energy_derivative wU (fun s hs => (regU s hs).1.1) dvU U A cU cA rU t ht
    have b := weak_euler_energy_derivative wV (fun s hs => (regV s hs).1.1) dvV V B cV cB rV t ht
    simpa only [E,e,F,w,map_sub,neg_sub_neg,neg_sub] using (a.sub b).norm_sq
  have c : Continuous w := (continuousEnergyField.toL2.continuous.comp cU).sub (continuousEnergyField.toL2.continuous.comp cV)
  obtain ⟨K,hK⟩ := (isCompact_Icc : IsCompact (Icc 0 T)).exists_bound_of_continuousOn (f := A) cA.continuousOn
  have t0 : (0:ℝ)∈Icc 0 T := ⟨le_rfl,hT⟩
  have E0 : E 0=0 := by
    have h : U 0=V 0 := continuousEnergyField.ext_point (fun x => ((rU 0 t0 x).1.trans (ini x)).trans (rV 0 t0 x).1.symm)
    simp only [E,w,h,sub_self,norm_zero,zero_pow (by decide : 2≠0)]
  have idP (z : continuousEnergyField) (r : ContDiff ℝ 1 (z.val.1 : Space → Space))
      (d : ∀ x, (fderiv ℝ z.val.1 x).trace ℝ Space=0) : lerayProjectionL2 z.val.2=z.val.2 := by
    have rep : (z.val.2 : Space → Space)=ᵐ[volume] z.val.1 := z.property
    have l := (Lp.memLp z.val.2).ae_eq rep
    rw [show z.val.2=l.toLp _ from Lp.ext (rep.trans l.coeFn_toLp.symm)]
    exact lerayProjectionL2_eq_self_of_divergence_free r l d
  have zero := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (f' := e) (K := 2*K)
    (c.norm.pow 2).continuousOn der E0 (fun t ht => by
      have hs := Ico_subset_Icc_self ht
      have pU := idP (U t) (eqU t hs ▸ (regU t hs).1.1) (eqU t hs ▸ dvU t hs)
      have pV := idP (V t) (eqV t hs ▸ (regV t hs).1.1) (eqV t hs ▸ dvV t hs)
      have eP : lerayProjectionL2 (w t)=w t := by simp only [w,map_sub,pU,pV]
      have bound := weak_euler_convective_energy (U t) (V t) (A t) (B t)
        (eqU t hs ▸ (regU t hs).1.1) (eqV t hs ▸ (regV t hs).1.1)
        (fun x => by rw [eqU t hs]; exact (rU t hs x).2)
        (fun x => by rw [eqV t hs]; exact (rV t hs x).2)
        (fun x => by rw [(rV t hs x).2]; exact dvV t hs x)
      change ‖2*⟪w t,-lerayProjectionL2 (F t)⟫‖ ≤ 2*K*‖‖w t‖^2‖
      rw [norm_mul,inner_neg_right,norm_neg,←lerayProjectionL2_symmetric,eP,
        Real.norm_of_nonneg (sq_nonneg _),Real.norm_of_nonneg (by norm_num : (0:ℝ)≤2)]
      change 2*|⟪w t,F t⟫|≤_
      calc _ ≤ 2*(‖A t‖*‖w t‖^2) := mul_le_mul_of_nonneg_left bound (by norm_num)
           _ ≤ 2*(K*‖w t‖^2) := by gcongr; exact hK t hs
           _ = _ := by ring)
  intro t ht
  have e0 := zero t ht
  have w0 : w t=0 := norm_eq_zero.mp ((sq_eq_zero_iff).mp e0)
  have eq : (U t).val.2=(V t).val.2 := sub_eq_zero.mp w0
  have a : ((U t).val.2 : Space → Space)=ᵐ[volume] (U t).val.1 := (U t).property
  have b : ((V t).val.2 : Space → Space)=ᵐ[volume] (V t).val.1 := (V t).property
  rw [eq] at a
  exact Measure.eq_of_ae_eq ((eqU t ht) ▸ (eqV t ht) ▸ (a.symm.trans b))
    (regU t ht).1.1.continuous (regV t ht).1.1.continuous

end
end EulerBlowup
