import EulerBlowup.FlowJacobian
import EulerBlowup.EulerContinuity
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.ProjIcc

/-! Differentiating the integral form of the particle equation in the initial label. -/
namespace EulerBlowup
open MeasureTheory Set Filter Metric
open scoped Topology Interval
noncomputable section

theorem derivative_of_primitive_on_slab {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {T t : ℝ} (ht : t ∈ Icc 0 T) {g : ℝ → E}
    (hc : ContinuousOn g (Icc 0 T)) :
    HasDerivWithinAt (fun s => ∫ v in (0:ℝ)..s, g v) (g t) (Icc 0 T) t := by
  let f := IccExtend (ht.1.trans ht.2) (fun z => g z.1)
  have hf : Continuous f := continuous_IccExtend_iff.mpr (continuousOn_iff_continuous_restrict.mp hc)
  have heq (s) (hs : s ∈ Icc 0 T) : f s = g s := IccExtend_of_mem _ _ hs
  have h := intervalIntegral.integral_hasDerivAt_right (a := 0) (b := t)
    (hf.intervalIntegrable ..) hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
  rw [heq t ht] at h
  apply h.hasDerivWithinAt.congr
  · intro s hs
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hs.1]
    exact fun r hr => (heq r ⟨hr.1,hr.2.trans hs.2⟩).symm
  · apply intervalIntegral.integral_congr
    rw [uIcc_of_le ht.1]
    exact fun r hr => (heq r ⟨hr.1,hr.2.trans ht.2⟩).symm

/-- On a compact time interval the time derivative of the spatial flow derivative is
`Du(F,t) DF`. The hypothesis on the spatial derivatives is joint continuity on the slab. -/
theorem flow_variational_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [ProperSpace E] {u F : E → ℝ → E} {T : ℝ}
    (hi : ∀ x, F x 0 = x)
    (hODE : ∀ x t, t ∈ Icc 0 T → HasDerivWithinAt (F x) (u (F x t) t) (Icc 0 T) t)
    (hu : ∀ x t, t ∈ Icc 0 T → DifferentiableAt ℝ (u · t) (F x t))
    (hF : ∀ x t, t ∈ Icc 0 T → DifferentiableAt ℝ (F · t) x)
    (huc : ∀ x, ContinuousOn (fun s => u (F x s) s) (Icc 0 T))
    (hDc : ContinuousOn (fun p : E × ℝ =>
      (fderiv ℝ (u · p.2) (F p.1 p.2)).comp (fderiv ℝ (F · p.2) p.1)) (univ ×ˢ Icc 0 T))
    (x : E) (t : ℝ) (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun s => fderiv ℝ (F · s) x)
      ((fderiv ℝ (u · t) (F x t)).comp (fderiv ℝ (F · t) x)) (Icc 0 T) t := by
  let G := fun (y : E) s => (fderiv ℝ (u · s) (F y s)).comp (fderiv ℝ (F · s) y)
  have hGC (y : E) : ContinuousOn (G y) (Icc 0 T) :=
    hDc.comp ((continuous_const.prodMk continuous_id).continuousOn) (fun _ hs => ⟨mem_univ _,hs⟩)
  have hinteg (s : ℝ) (hs : s ∈ Icc 0 T) (y : E) :
      F y s = y + ∫ τ in (0:ℝ)..s, u (F y τ) τ := by
    have hsub : Icc 0 s ⊆ Icc 0 T := Icc_subset_Icc_right hs.2
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1
      (fun a ha => (hODE y a (hsub ha)).continuousWithinAt.mono hsub)
      (fun a ha => (hODE y a ⟨ha.1.le,ha.2.le.trans hs.2⟩).hasDerivAt
        (Icc_mem_nhds ha.1 (ha.2.trans_le hs.2)))
      (((huc y).mono hsub).intervalIntegrable_of_Icc hs.1)
    rw [hi] at h
    rw [h]; abel
  have hDF (s : ℝ) (hs : s ∈ Icc 0 T) : fderiv ℝ (F · s) x =
      ContinuousLinearMap.id ℝ E + ∫ τ in (0:ℝ)..s, G x τ := by
    have hsub : [[(0:ℝ),s]] ⊆ Icc 0 T := by rw [uIcc_of_le hs.1]; exact Icc_subset_Icc_right hs.2
    have hsc : closedBall x 1 ×ˢ Icc 0 T ⊆ univ ×ˢ Icc 0 T := prod_mono (subset_univ _) Subset.rfl
    obtain ⟨C,hC⟩ := ((isCompact_closedBall x 1).prod isCompact_Icc).exists_bound_of_continuousOn (hDc.mono hsc)
    have hder := intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F := fun y τ => u (F y τ) τ) (F' := G) (bound := fun _ => C) (a := 0) (b := s)
      (closedBall_mem_nhds x (by norm_num : (0:ℝ)<1)) (μ := volume)
      (Eventually.of_forall fun y => ((huc y).mono (uIoc_subset_uIcc.trans hsub)).aestronglyMeasurable measurableSet_uIoc)
      (((huc x).mono hsub).intervalIntegrable)
      (((hGC x).mono (uIoc_subset_uIcc.trans hsub)).aestronglyMeasurable measurableSet_uIoc)
      (Eventually.of_forall fun τ hτ y hy => hC (y,τ) ⟨hy,hsub (uIoc_subset_uIcc hτ)⟩)
      intervalIntegrable_const
      (Eventually.of_forall fun τ hτ y _ => by
        have hy := hsub (uIoc_subset_uIcc hτ)
        exact (hu y τ hy).hasFDerivAt.comp y (hF y τ hy).hasFDerivAt)
    have heq : (F · s) = fun y => y + ∫ τ in (0:ℝ)..s, u (F y τ) τ := funext (hinteg s hs)
    rw [heq]
    exact ((hasFDerivAt_id x).add hder).fderiv
  exact ((derivative_of_primitive_on_slab ht (hGC x)).const_add (ContinuousLinearMap.id ℝ E)).congr
    (fun s hs => hDF s hs) (hDF t ht)

/-- An incompressible velocity with a differentiable particle flow preserves the
three-dimensional Jacobian on each closed time interval of classical existence. -/
theorem cartesianFlow_jacobian_one {I : Set ℝ} {α T : ℝ} {u₀ : Space → Space}
    {u F : Space → ℝ → Space} {p : Space → ℝ → ℝ} (hEuler : ClassicalEulerOn α I u₀ u p)
    (hI : Icc 0 T ⊆ I) (hi : ∀ x, F x 0 = x)
    (hODE : ∀ x t, t ∈ Icc 0 T → HasDerivWithinAt (F x) (u (F x t) t) (Icc 0 T) t)
    (hF : ∀ x t, t ∈ Icc 0 T → DifferentiableAt ℝ (F · t) x)
    (hcF : ContinuousOn (fun q : Space × ℝ => F q.1 q.2) (univ ×ˢ Icc 0 T))
    (hcDF : ContinuousOn (fun q : Space × ℝ => fderiv ℝ (F · q.2) q.1) (univ ×ˢ Icc 0 T))
    (x : Space) (t : ℝ) (ht : t ∈ Icc 0 T) : LinearMap.det (fderiv ℝ (F · t) x).toLinearMap = 1 := by
  have hparam := hcF.prodMk (continuous_snd.continuousOn)
  have hmem : MapsTo (fun q : Space × ℝ => (F q.1 q.2, q.2)) (univ ×ˢ Icc 0 T) (univ ×ˢ I) :=
    fun _ h => ⟨mem_univ _,hI h.2⟩
  obtain ⟨hvel,hDvel⟩ := hEuler.joint_continuity
  have huc (y : Space) : ContinuousOn (fun s => u (F y s) s) (Icc 0 T) :=
    (hvel.comp hparam hmem).comp (continuous_const.prodMk continuous_id).continuousOn (fun _ h => ⟨mem_univ _,h⟩)
  have hDc := (hDvel.comp hparam hmem).clm_comp hcDF
  apply jacobian_eq_one_of_variational_eq (convex_Icc ..) (left_mem_Icc.mpr (ht.1.trans ht.2))
    (D := fun s => fderiv ℝ (F · s) x) (B := fun s => fderiv ℝ (u · s) (F x s)) _ _ _ ht
  · exact fun s hs => flow_variational_eq hi hODE
      (fun y r hr => ((hEuler.space_regular r (hI hr)).1.1.differentiable one_ne_zero _)) hF huc hDc x s hs
  · exact fun s hs => hEuler.divergence_free s (hI hs) (F x s)
  · have hzero : (F · 0) = id := funext hi
    change fderiv ℝ (F · 0) x = _
    rw [hzero]; exact fderiv_id

end
end EulerBlowup
