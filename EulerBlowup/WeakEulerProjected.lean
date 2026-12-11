import EulerBlowup.WeakEulerEnergySpace
import EulerBlowup.WeakEulerTests
import EulerBlowup.WeakEulerOrthogonality

/-! The time-integrated weak Euler equation yields the projected evolution in energy norm. -/
namespace EulerBlowup
open Set Filter MeasureTheory Metric Function
open scoped Topology BoundedContinuousFunction
set_option maxHeartbeats 1200000
noncomputable section

theorem weak_euler_paths {α T : ℝ} (hT : 0≤T) {u : Space → ℝ → Space}
    (reg : ∀ t∈Icc 0 T, IsHolderVelocity α (u · t) ∧ MemLp (u · t) 2 volume)
    (ct : ContinuousVelocityOn α (Icc 0 T) u) :
    ∃ (U : ℝ → continuousEnergyField) (D : ℝ → (Space →ᵇ (Space →L[ℝ] Space))),
      Continuous U ∧ Continuous D ∧ ∀ t∈Icc 0 T, ∀ x,
        (U t).val.1 x=u x t ∧ D t x=fderiv ℝ (u · t) x := by
  let U (t : Icc 0 T) : continuousEnergyField :=
    ⟨((displacementOfHolder (reg t t.2).1).val.1,(reg t t.2).2.toLp _),(reg t t.2).2.coeFn_toLp⟩
  let D (t : Icc 0 T) := (displacementOfHolder (reg t t.2).1).val.2.1
  have path (t : Icc 0 T) : Tendsto (fun s : Icc 0 T => (s:ℝ)) (𝓝 t) (𝓝[Icc 0 T] (t:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨continuous_subtype_val.continuousAt,Eventually.of_forall Subtype.property⟩
  have cU : Continuous U := by
    apply continuous_iff_continuousAt.2
    intro t
    apply Metric.tendsto_nhds.mpr
    intro ε he
    filter_upwards [path t (ct t t.2 (ε/2) (half_pos he))] with s h
    change max (dist (U s).val.1 (U t).val.1) (dist (U s).val.2 (U t).val.2) < ε
    apply max_lt
    · exact ((BoundedContinuousFunction.dist_le (half_pos he).le).mpr (fun x =>
        (show dist (u x s) (u x t)≤ε/2 by rw [dist_eq_norm]; exact (h.2.1 x).1))).trans_lt (half_lt_self he)
    · have hh : edist (U s).val.2 (U t).val.2 < ENNReal.ofReal (ε/2) := by
        change edist ((reg s s.2).2.toLp _) ((reg t t.2).2.toLp _) < _
        rw [Lp.edist_toLp_toLp]; exact h.1
      rw [edist_dist] at hh
      exact ((ENNReal.ofReal_lt_ofReal_iff (half_pos he)).mp hh).trans (half_lt_self he)
  have cD : Continuous D := by
    apply continuous_iff_continuousAt.2
    intro t
    apply Metric.tendsto_nhds.mpr
    intro ε he
    filter_upwards [path t (ct t t.2 (ε/2) (half_pos he))] with s h
    exact ((BoundedContinuousFunction.dist_le (half_pos he).le).mpr (fun x =>
      (show dist (fderiv ℝ (u · (s:ℝ)) x) (fderiv ℝ (u · (t:ℝ)) x)≤ε/2 by rw [dist_eq_norm]; exact (h.2.1 x).2))).trans_lt (half_lt_self he)
  refine ⟨IccExtend hT U,IccExtend hT D,cU.comp continuous_projIcc,cD.comp continuous_projIcc,?_⟩
  intro t ht x
  rw [IccExtend_of_mem hT U ht,IccExtend_of_mem hT D ht]
  exact ⟨rfl,rfl⟩

theorem weak_euler_projected_equation {T : ℝ} {u : Space → ℝ → Space}
    (weak : WeakEulerMomentumOn (Icc 0 T) u)
    (reg : ∀ t∈Icc 0 T, ContDiff ℝ 1 (u · t))
    (div : ∀ t∈Icc 0 T, ∀ x, (fderiv ℝ (u · t) x).trace ℝ Space=0)
    (U F : ℝ → continuousEnergyField) (cF : Continuous F)
    (rep : ∀ t∈Icc 0 T, ∀ x, (U t).val.1 x=u x t ∧ (F t).val.1 x=fderiv ℝ (u · t) x (u x t))
    (t : ℝ) (ht : t∈Icc 0 T) :
    (U t).val.2 = (U 0).val.2 - lerayProjectionL2 (∫ s in 0..t, (F s).val.2) := by
  have fint := @Continuous.intervalIntegrable continuousEnergyField inferInstance volume inferInstance F cF 0 t
  letI : @CompleteSpace continuousEnergyField (inferInstance : NormedAddCommGroup continuousEnergyField).toMetricSpace.toUniformSpace := continuousEnergyField_isClosed.completeSpace_coe
  let q : continuousEnergyField := U t-U 0+∫ s in 0..t, F s
  have t0 : (0:ℝ)∈Icc 0 T := ⟨le_rfl,ht.1.trans ht.2⟩
  have value (x) : q.val.1 x=u x t-u x 0+∫ s in 0..t, fderiv ℝ (u · s) x (u x s) := by
    change (U t).val.1 x-(U 0).val.1 x+continuousEnergyField.eval x (∫ s in 0..t, F s)=_
    rw [(rep t ht x).1,(rep 0 t0 x).1]
    apply congrArg (fun y : Space => u x t-u x 0+y)
    refine ((continuousEnergyField.eval x).intervalIntegral_comp_comm fint).symm.trans ?_
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le ht.1]
    exact fun s hs => (rep s ⟨hs.1,hs.2.trans ht.2⟩ x).2
  obtain ⟨p,gp⟩ := exists_potential_of_solenoidal_tests q.val.1.continuous (fun g cg sg dg => by
    simp only [value]
    exact weak 0 t ht.1 (Icc_subset_Icc_right ht.2) g cg sg dg)
  have P : ContDiff ℝ 1 p := contDiff_one_iff_fderiv.mpr ⟨fun x => (gp x).differentiableAt,by
    have e : fderiv ℝ p=(InnerProductSpace.toDual ℝ Space) ∘ q.val.1 := funext fun x => (gp x).hasFDerivAt.fderiv
    rw [e]; exact (InnerProductSpace.toDual ℝ Space).continuous.comp q.val.1.continuous⟩
  have qg : gradient p = (q.val.1 : Space → Space) := funext fun x => (gp x).gradient
  have eq : (q.val.2 : Space → Space)=ᵐ[volume] gradient p := qg.symm ▸ q.property
  have g₂ := (Lp.memLp q.val.2).ae_eq eq
  have proj0 : lerayProjectionL2 q.val.2=0 := by
    rw [show q.val.2=g₂.toLp _ from Lp.ext (eq.trans g₂.coeFn_toLp.symm)]
    exact lerayProjectionL2_gradient P g₂
  have idP s (hs : s∈Icc 0 T) : lerayProjectionL2 (U s).val.2=(U s).val.2 := by
    have e : (U s).val.2=ᵐ[volume] (u · s) := by
      have h : ((U s).val.2 : Space → Space)=ᵐ[volume] (U s).val.1 := (U s).property
      exact h.mono fun x hx => hx.trans (rep s hs x).1
    have l := (Lp.memLp (U s).val.2).ae_eq e
    rw [show (U s).val.2=l.toLp _ from Lp.ext (e.trans l.coeFn_toLp.symm)]
    exact lerayProjectionL2_eq_self_of_divergence_free (reg s hs) l (div s hs)
  change lerayProjectionL2 ((U t).val.2-(U 0).val.2+continuousEnergyField.toL2 (∫ s in 0..t, F s))=0 at proj0
  have swap : continuousEnergyField.toL2 (∫ s in 0..t, F s)=(∫ s in 0..t, (F s).val.2) :=
    (continuousEnergyField.toL2.intervalIntegral_comp_comm fint).symm
  rw [map_add,map_sub,idP t ht,idP 0 t0,swap] at proj0
  change (U t).val.2-(U 0).val.2+lerayProjectionL2 (∫ s in 0..t, (F s).val.2)=0 at proj0
  calc
    _ = ((U t).val.2-(U 0).val.2+lerayProjectionL2 (∫ s in 0..t, (F s).val.2))+((U 0).val.2-lerayProjectionL2 (∫ s in 0..t, (F s).val.2)) := by abel
    _ = _ := by rw [proj0,zero_add]

end
end EulerBlowup
