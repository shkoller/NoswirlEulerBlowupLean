import EulerBlowup.InverseLabelTime
import EulerBlowup.BiotSavartRecovery

/-! Exact-exponent regularity of a symmetric Euler solution for the prescribed
datum, starting with a velocity at a possibly smaller positive exponent. -/
namespace EulerBlowup
open Set Filter Metric MeasureTheory
open scoped Topology
noncomputable section
local notation "Plane" => ℝ × ℝ

/-- Cartesian curl equals the explicit datum evaluated at the backwards labels,
including in the lower half space and on the axis. -/
theorem physical_curl_eq_transportedDatum {α γ b c : ℝ} (χ : RingCutoff)
    (hp : 0<α) (hα : α<1/3) (hγ : 0<γ) (hc : 0<c)
    {I : Set ℝ} {u : Space → ℝ → Space} {p : Space → ℝ → ℝ} {φ : Plane → ℝ → Plane}
    (he : ClassicalEulerOn γ I (initialVelocity α χ) u p) (hn : NoSwirlOn I u)
    (hf : IsMeridionalFlowOn I u φ) (hI : Icc 0 b ⊆ I)
    (hP : ContinuousOn (fun q : Space × ℝ => gradient (p · q.2) q.1) (univ ×ˢ Icc 0 b))
    {t : ℝ} (ht:t∈Icc 0 b) (hA : MeridionalInverseBounds c (inverseLabelFlow φ · t)) :
    velocityCurl (u · t) = transportedDatumVorticity α χ (inverseLabelFlow φ · t) := by
  rw [noSwirl_velocityCurl hn (hI ht) ((he.space_regular t (hI ht)).1.1.differentiable one_ne_zero)]
  have inv := (meridionalFlow_inverse he hγ hf ht.1 ((Icc_subset_Icc_right ht.2).trans hI)).2.1
  funext x
  let r := cylindricalRadius x
  let y := inverseLabelFlow φ (r,x 2) t
  rw [transportedDatumVorticity_apply,azimuthalVorticity,←azimuthalMap_apply]
  change (meridionalCurl (u · t) (r,x 2)/r) • azimuthalMap x =
    (initialVorticity α χ y.1 y.2/y.1) • azimuthalMap x
  by_cases hr : r=0
  · have hz : azimuthalMap x=0 := norm_eq_zero.mp ((norm_azimuthalMap_apply x).trans hr)
    simp [hz]
  · have pR : 0<r := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hr)
    have hY : 0<y.1 := (div_pos pR hc).trans_le (hA.radial_lower r (x 2) pR.le)
    have h := meridionalCurl_transport he hn hf hI hP y hY ht
    have eq : φ y t=(r,x 2) := inv _
    rw [eq,meridionalCurl_initial χ hp hα y hY] at h
    rw [h]
    congr 1
    field_simp

/-- Regularity and strong time continuity at α for the physical velocity on
every closed slab. The given Euler solution need only have exponent γ. -/
theorem euler_upgrades_holder_on_slab {α γ b : ℝ} (χ : RingCutoff)
    (hp : 0<α) (hα : α<1/3) (hγ : 0<γ)
    {I : Set ℝ} {u : Space → ℝ → Space} {p : Space → ℝ → ℝ} {φ : Plane → ℝ → Plane}
    (he : ClassicalEulerOn γ I (initialVelocity α χ) u p) (hn : NoSwirlOn I u)
    (hf : IsMeridionalFlowOn I u φ) (hI : Icc 0 b ⊆ I)
    (hplane : ∀ s∈Icc 0 b, ∀ r : ℝ, u (meridionalEmbedding (r,0)) s 2 = 0)
    (hP : ContinuousOn (fun q : Space × ℝ => gradient (p · q.2) q.1) (univ ×ˢ Icc 0 b)) :
    ClassicalEulerOn α (Icc 0 b) (initialVelocity α χ) u p := by
  let S := Icc 0 b
  let A := inverseLabelFlow φ
  let W := fun t => transportedDatumVorticity α χ (A · t)
  let v := fun x t => (4*Real.pi)⁻¹ • ∫ y, biotIntegrand (W t) x y
  obtain ⟨c,hc,hA⟩ := meridionalFlow_inverseBounds he hγ hn hf hI hplane
  have cpos := zero_lt_one.trans_le hc
  have dA := meridionalFlow_inverse_derivative_time_continuous he hγ hf hI
  have path : ContinuousVelocityOn α S v := transportedDatum_biotSavart_continuousVelocityOn χ hp hα cpos hA dA
  obtain ⟨H,hH,hh⟩ := transportedDatumVorticity_holder χ hp hα cpos
  have hcont t (ht:t∈S) : Continuous (W t) := transportedDatumVorticity_continuous χ hp hα cpos (hA t ht)
  have hcompact t (ht:t∈S) : HasCompactSupport (W t) := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall _ _) ((subset_tsupport _).trans (transportedDatumVorticity_tsupport_subset χ hp hα cpos (hA t ht)))
  have eq t (ht:t∈S) : (u · t)=(v · t) := by
    let q := fun r z => meridionalCurl (u · t) (r,z)
    have hcurl : velocityCurl (u · t) = azimuthalVorticity q :=
      noSwirl_velocityCurl hn (hI ht) ((he.space_regular t (hI ht)).1.1.differentiable one_ne_zero)
    have eqW : azimuthalVorticity q = W t := hcurl.symm.trans (physical_curl_eq_transportedDatum χ hp hα hγ cpos he hn hf hI hP ht (hA _ ht))
    have rep := biotSavart_recovery hp (by linarith : α<1) (he.space_regular t (hI ht)).1.1
      (he.space_regular t (hI ht)).2 (he.divergence_free t (hI ht)) hcurl
      (eqW.symm ▸ hcont t ht) (eqW.symm ▸ hcompact t ht) hH (eqW.symm ▸ hh (hA t ht))
    rwa [eqW] at rep
  refine ⟨he.initial,?_,?_,fun s hs => he.pressure_differentiable s (hI hs),
    fun s hs => he.divergence_free s (hI hs),fun s hs x => (he.euler s (hI hs) x).mono hI⟩
  · intro t ht
    refine ⟨?_,(he.space_regular t (hI ht)).2⟩
    rw [eq t ht]
    exact biotSavart_holderVelocity hp (by linarith) (hcont t ht) (hcompact t ht) hH (hh (hA t ht))
  · intro t ht ε hε
    filter_upwards [self_mem_nhdsWithin,path t ht ε hε] with s hs h
    simpa only [eq s hs,eq t ht,congrFun (eq s hs),congrFun (eq t ht)] using h

end
end EulerBlowup
