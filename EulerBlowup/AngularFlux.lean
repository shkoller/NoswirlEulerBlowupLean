import EulerBlowup.AngularTransport
import EulerBlowup.VerticalPair
import EulerBlowup.FlowSeparation

/-! The measure of labels with r>4z from the signed time integral of the Euler velocity. -/
namespace EulerBlowup
open Set MeasureTheory Filter
noncomputable section
local notation "Plane" => ℝ × ℝ

/-- Before bounding any velocity component, integrate the signed Euler equation
in the two variables time and label. This controls all labels reaching r>4z. -/
theorem angular_exit_mass_and_euler_flux_integrable {α t : ℝ} (χ : RingCutoff) (hp : 0 < α) (hα : α < 1/3)
    (n : ℕ) {φ : Plane → ℝ → Plane} {I : Set ℝ} {u₀ : Space → Space}
    {u : Space → ℝ → Space} {p : Space → ℝ → ℝ} (he : ClassicalEulerOn α I u₀ u p)
    (hf : IsMeridionalFlowOn I u φ) (hI : Icc 0 t ⊆ I) (ht : 0 ≤ t)
    (hz : ∀ y ∈ upperRing α χ n, ∀ s ∈ Icc 0 t, 0 < (φ y s).2) :
    let μ := ringMeasure α χ n
    let U := fun y s => u (meridionalEmbedding (φ y s)) s
    IntervalIntegrable (fun s => ∫ y, angularMultiplier ((φ y s).1/(φ y s).2) *
      ((U y s 0*(φ y s).2 - (φ y s).1*U y s 2)/(φ y s).2^2) ∂μ) volume 0 t ∧
    μ.real {y | 4*(φ y t).2 < (φ y t).1} ≤ ∫ s in (0:ℝ)..t, ∫ y,
      angularMultiplier ((φ y s).1/(φ y s).2) *
      ((U y s 0*(φ y s).2 - (φ y s).1*U y s 2)/(φ y s).2^2) ∂μ := by
  let μ := ringMeasure α χ n
  letI := ringMeasure_isFiniteMeasure α χ n hp hα
  let A := upperRing α χ n
  let K := A ×ˢ Icc 0 t
  let Z := fun q : Plane × ℝ => (φ q.1 q.2).2
  let R := fun q : Plane × ℝ => (φ q.1 q.2).1
  let U := fun q : Plane × ℝ => u (meridionalEmbedding (φ q.1 q.2)) q.2
  let flux := fun q : Plane × ℝ => angularMultiplier (R q/Z q) * ((U q 0*Z q-R q*U q 2)/(Z q)^2)
  have hK : IsCompact K := (isCompact_upperRing χ n hp hα).prod isCompact_Icc
  have hcφ := (meridionalFlow_joint_continuous he hf hI).mono (prod_mono (subset_univ A) Subset.rfl)
  have hu : ContinuousOn U K := he.joint_continuity.1.comp
    ((meridionalEmbedding.continuous.comp_continuousOn hcφ).prodMk continuous_snd.continuousOn)
    (fun q hq => ⟨mem_univ _,hI hq.2⟩)
  have hcu (i : Fin 3) := (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn hu
  have h0 (q : Plane × ℝ) (hq : q ∈ K) : Z q ≠ 0 := (hz _ hq.1 _ hq.2).ne'
  have hc : ContinuousOn flux K := (angularMultiplier_continuous.comp_continuousOn
    (hcφ.fst.div hcφ.snd h0)).mul ((((hcu 0).mul hcφ.snd).sub (hcφ.fst.mul (hcu 2))).div
      (hcφ.snd.pow 2) (fun q hq => pow_ne_zero 2 (h0 q hq)))
  have hi := hc.integrableOn_compact (μ := μ.prod volume) hK
  have hm : μ.restrict A = μ := Measure.restrict_eq_self_of_ae_mem (ringMeasure_ae_mem_upperRing α χ n)
  change Integrable flux ((μ.prod volume).restrict (A ×ˢ Icc 0 t)) at hi
  rw [← Measure.prod_restrict,hm,Measure.restrict_congr_set Ioc_ae_eq_Icc.symm] at hi
  let D := {y : Plane | 4*(φ y t).2 < (φ y t).1}
  have hs := (hf.2.1 t (hI (right_mem_Icc.mpr ht))).continuous
  have hD : MeasurableSet D := measurableSet_lt (measurable_const.mul hs.snd.measurable) hs.fst.measurable
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mpr hi.integral_prod_right,?_⟩
  change μ.real D ≤ ∫ s in (0:ℝ)..t, ∫ y, flux (y,s) ∂μ
  rw [intervalIntegral.integral_of_le ht,← integral_prod_symm _ hi,integral_prod _ hi]
  calc
    _ = ∫ y, D.indicator (fun _ => (1:ℝ)) y ∂μ := by simp [integral_indicator_const _ hD]
    _ ≤ _ := by
      apply integral_mono_ae ((integrable_const (μ := μ) (1:ℝ)).indicator hD) hi.integral_prod_left
      filter_upwards [ringMeasure_ae_mem_upperRing α χ n] with y hy
      have hflow := angular_flow_integral χ hp hα n he hf hI ht hy (hz y hy)
      change (∫ s in (0:ℝ)..t, flux (y,s)) = angularPrimitive ((φ y t).1/(φ y t).2) at hflow
      rw [intervalIntegral.integral_of_le ht] at hflow
      change (D.indicator _ y) ≤ ∫ s in Ioc (0:ℝ) t, flux (y,s)
      rw [show (∫ s in Ioc (0:ℝ) t, flux (y,s)) = _ from hflow]
      by_cases hd : y ∈ D
      · have hr : 4 ≤ (φ y t).1/(φ y t).2 := (le_div_iff₀ (hz y hy t (right_mem_Icc.mpr ht))).2 (le_of_lt hd)
        simp [hd,angularPrimitive_one hr]
      · simp [hd,angularPrimitive_nonneg]

theorem angular_exit_mass_le_euler_flux {α t : ℝ} (χ : RingCutoff) (hp : 0 < α) (hα : α < 1/3)
    (n : ℕ) {φ : Plane → ℝ → Plane} {I : Set ℝ} {u₀ : Space → Space}
    {u : Space → ℝ → Space} {p : Space → ℝ → ℝ} (he : ClassicalEulerOn α I u₀ u p)
    (hf : IsMeridionalFlowOn I u φ) (hI : Icc 0 t ⊆ I) (ht : 0 ≤ t)
    (hz : ∀ y ∈ upperRing α χ n, ∀ s ∈ Icc 0 t, 0 < (φ y s).2) :
    let μ := ringMeasure α χ n
    let U := fun y s => u (meridionalEmbedding (φ y s)) s
    μ.real {y | 4*(φ y t).2 < (φ y t).1} ≤ ∫ s in (0:ℝ)..t, ∫ y,
      angularMultiplier ((φ y s).1/(φ y s).2) *
      ((U y s 0*(φ y s).2 - (φ y s).1*U y s 2)/(φ y s).2^2) ∂μ :=
  (angular_exit_mass_and_euler_flux_integrable χ hp hα n he hf hI ht hz).2

end
end EulerBlowup
