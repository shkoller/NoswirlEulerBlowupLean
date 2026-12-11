import EulerBlowup.GreenTailStrain
import EulerBlowup.EulerRingClocks

/-! Partial axial compression over time-dependent subsets of the coarser labels. -/
namespace EulerBlowup
open MeasureTheory Set Filter
noncomputable section
local notation "Plane" => ℝ × ℝ

/-- Positive half-strain of the first n vortex rings on prescribed sets
of transported labels. The sets are evaluated anew at the integration time. -/
def coarseHalfStrain (α : ℝ) (χ : RingCutoff) (φ : Plane → ℝ → Plane) (n : ℕ)
    (D : ℝ → Set Plane) (t : ℝ) : ℝ :=
  ∑ i ∈ Finset.range n, ∫ Y in D t, halfAxialKernel (φ Y t) ∂ringMeasure α χ i

theorem coarseHalfStrain_bounds {α : ℝ} (χ : RingCutoff) (hp : 0<α) (hα : α<1/3) (n : ℕ)
    (φ : Plane → ℝ → Plane) (D : ℝ → Set Plane) (t : ℝ) (hc : Continuous (φ · t))
    (hpos : ∀ i, ∀ Y ∈ upperRing α χ i, 0 < (φ Y t).2) :
    0 ≤ coarseHalfStrain α χ φ n D t ∧ coarseHalfStrain α χ φ n D t ≤
      ∑ i ∈ Finset.range n, (-labelStrain (ringMeasure α χ) φ i t/2) := by
  have K (i : ℕ) : Integrable (fun Y => halfAxialKernel (φ Y t)) (ringMeasure α χ i) := by
    simpa only [halfAxialKernel_eq_axialKernel,div_eq_mul_inv] using
      (transportedRing_label_kernel_integrable χ hp hα i hc.continuousOn (hpos i)).mul_const ((2:ℝ)⁻¹)
  have H (i : ℕ) : ∀ᵐ Y ∂ringMeasure α χ i, 0≤halfAxialKernel (φ Y t) := by
    filter_upwards [ringMeasure_ae_mem_upperRing α χ i] with Y hY
    have hz := hpos i Y hY
    rw [halfAxialKernel_eq_axialKernel]; unfold axialKernel; positivity
  constructor
  · exact Finset.sum_nonneg fun i _ => integral_nonneg_of_ae (ae_restrict_of_ae (H i))
  · apply Finset.sum_le_sum
    intro i hi
    apply (setIntegral_le_integral (K i) (H i)).trans_eq
    simp only [halfAxialKernel_eq_axialKernel,integral_div,labelStrain,neg_neg]

/-- The exterior strain, integrated over any moving set with a measurable
space-time graph, is bounded by the accumulated coarser-ring compression. -/
theorem integral_coarseHalfStrain_le {α b : ℝ} (χ : RingCutoff) (hp : 0<α) (hα : α<1/3)
    (φ : Plane → ℝ → Plane) (n : ℕ) {I : Set ℝ} {u₀ : Space → Space} {u : Space → ℝ → Space}
    {p : Space → ℝ → ℝ} (he : ClassicalEulerOn α I u₀ u p) (hf : IsMeridionalFlowOn I u φ)
    (hI : Icc 0 b ⊆ I) (D : ℝ → Set Plane) (hD : MeasurableSet {z : ℝ × Plane | z.2 ∈ D z.1 ∧ z.1 ∈ Icc 0 b})
    (hpos : ∀ Y : Plane, 0 < Y.1 → 0 < Y.2 → ∀ t ∈ Icc 0 b, 0 < (φ Y t).2) {s : ℝ} (hs : s ∈ Icc 0 b) :
    IntervalIntegrable (coarseHalfStrain α χ φ n D) volume 0 s ∧
    (∫ t in (0:ℝ)..s, coarseHalfStrain α χ φ n D t) ≤ -Real.log (ringClock (labelStrain (ringMeasure α χ) φ) n s) := by
  classical
  let K := Icc (0:ℝ) b
  let W := labelStrain (ringMeasure α χ) φ
  let T := fun t => ∑ i ∈ Finset.range n, (-W i t/2)
  have H (t : ℝ) (ht : t ∈ K) := coarseHalfStrain_bounds χ hp hα n φ D t (hf.2.1 t (hI ht)).continuous
    (fun _ y hy => hpos y hy.1 hy.2.1 t ht)
  have hW (i : ℕ) : ContinuousOn (W i) K := (labelStrain_continuousOn_interval χ hp hα i
    (meridionalFlow_joint_continuous he hf hI) hpos).2
  let A : Set (ℝ × Plane) := {z | z.2 ∈ D z.1 ∧ z.1 ∈ K}
  let B := K ×ˢ (univ : Set Plane)
  let Φ := B.piecewise (fun z : ℝ × Plane => φ z.2 z.1) (fun _ => 0)
  have hΦ : Measurable Φ := ((meridionalFlow_joint_continuous he hf hI).comp (continuous_snd.prodMk continuous_fst).continuousOn
    (fun z (h:z∈B) => ⟨mem_univ _,h.1⟩)).measurable_piecewise continuousOn_const (measurableSet_Icc.prod MeasurableSet.univ)
  have hk : Measurable halfAxialKernel := by
    exact (((measurable_fst.pow_const 2).const_mul (3/2:ℝ)).mul measurable_snd).div (continuous_meridionalRadius.measurable.pow_const 5)
  let g := fun z => A.indicator (fun z => halfAxialKernel (Φ z)) z
  have hg : Measurable g := (hk.comp hΦ).indicator hD
  have hi (i : ℕ) : Measurable (fun t : ℝ => ∫ y : Plane, g (t,y) ∂ringMeasure α χ i) := by
    letI := ringMeasure_isFiniteMeasure α χ i hp hα
    exact hg.stronglyMeasurable.integral_prod_right'.measurable
  have hmeas : AEStronglyMeasurable (coarseHalfStrain α χ φ n D) (volume.restrict K) := by
    apply (Finset.measurable_sum (Finset.range n) (fun i _ => hi i)).aestronglyMeasurable.congr
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := (0:ℝ)) (b := b))] with t ht
    apply Finset.sum_congr rfl
    intro i hi'
    have hDt : MeasurableSet (D t) := by
      have hm := hD.preimage (measurable_const.prodMk (measurable_id : Measurable (id : Plane → Plane)) (f := fun _ => t))
      change MeasurableSet {y : Plane | y ∈ D t ∧ t ∈ Icc 0 b} at hm
      have eq : {y : Plane | y ∈ D t ∧ t ∈ Icc 0 b} = D t := Set.ext fun y => ⟨And.left,fun hy => ⟨hy,ht⟩⟩
      rwa [eq] at hm
    rw [←integral_indicator hDt]
    apply integral_congr_ae (ae_of_all _ ?_)
    intro y
    by_cases hy : y ∈ D t
    · simp [g, A,Φ,show (t,y)∈A from ⟨hy,ht⟩,show (t,y)∈B from ⟨ht,mem_univ _⟩,hy]
    · simp [g,A,hy,ht]
  have hsub : Icc 0 s ⊆ K := Icc_subset_Icc_right hs.2
  have hc : ContinuousOn T K := continuousOn_finset_sum _ fun i _ => (hW i).neg.div_const 2
  have hTi : IntervalIntegrable T volume 0 s := (hc.mono hsub).intervalIntegrable_of_Icc hs.1
  have hFi : IntervalIntegrable (coarseHalfStrain α χ φ n D) volume 0 s := by
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mpr
    apply ((intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mp hTi).mono' (hmeas.mono_measure (Measure.restrict_mono_set _ hsub))
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := (0:ℝ)) (b := s))] with t ht
    rw [Real.norm_eq_abs,abs_of_nonneg (H t (hsub ht)).1];exact (H t (hsub ht)).2
  refine ⟨hFi,(intervalIntegral.integral_mono_on hs.1 hFi hTi (fun t ht => (H t (hsub ht)).2)).trans_eq ?_⟩
  dsimp only [T]
  rw [intervalIntegral.integral_finset_sum (fun i _ => (((hW i).mono hsub).neg.div_const 2).intervalIntegrable_of_Icc hs.1)]
  simp only [intervalIntegral.integral_div,intervalIntegral.integral_neg,neg_div,Finset.sum_neg_distrib,
    ← Finset.sum_div,ringClock,Real.log_exp,W]

end
end EulerBlowup
