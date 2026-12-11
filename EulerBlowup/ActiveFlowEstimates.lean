import EulerBlowup.NarrowCylinder
import EulerBlowup.LabelContinuity

/-! The two remaining dynamical bounds for the mass estimate of Section 6a. -/
namespace EulerBlowup
open Set MeasureTheory Filter
noncomputable section
local notation "Plane" => ℝ × ℝ
local notation "Q" => SProd.sprod (Ioi (0:ℝ)) (Ioi (0:ℝ))

/-- For an injective flow preserving cylindrical volume and the positive quadrant,
the mass premise of the clock argument reduces to the axial average and angular bounds. -/
theorem LabelEstimates.of_axial_and_angular_bounds {α : ℝ} (χ : RingCutoff)
    (hp : 0 < α) (hα : α < 1/3) (T : WithTop ℝ) (τ : ℕ → WithTop ℝ) (φ : Plane → ℝ → Plane)
    (hc : ∀ b : ℝ, (b : WithTop ℝ) < T → ContinuousOn (fun p : Plane × ℝ => φ p.1 p.2) (univ ×ˢ Icc 0 b))
    (hpos : ∀ s : ℝ, 0 ≤ s → (s : WithTop ℝ) < T → MapsTo (φ · s) Q Q)
    (hd : ∀ s : ℝ, 0 ≤ s → (s : WithTop ℝ) < T → Differentiable ℝ (φ · s))
    (hinj : ∀ s : ℝ, 0 ≤ s → (s : WithTop ℝ) < T → InjOn (φ · s) Q)
    (hj : ∀ s : ℝ, 0 ≤ s → (s : WithTop ℝ) < T → ∀ y ∈ Q,
      (φ y s).1 * LinearMap.det (fderiv ℝ (φ · s) y).toLinearMap = y.1)
    (hb : ∀ n (s : ℝ), 0 ≤ s → (s : WithTop ℝ) < T →
      stageLeft τ n < (s : WithTop ℝ) → (s : WithTop ℝ) < τ n →
      let μ := ringMeasure α χ n
      let J := ringClock (labelStrain (ringMeasure α χ) φ) n s
      (∫ y, (φ y s).2 ∂μ) ≤ 6 * initialZ α n * J^2 * μ.real univ ∧
      μ.real {y | 4*(φ y s).2 < (φ y s).1} ≤ μ.real univ/4) :
    LabelEstimates α T τ (ringMeasure α χ) φ := by
  have hr (n : ℕ) (b : ℝ) (hT : (b : WithTop ℝ) < T) := labelStrain_continuousOn_interval χ hp hα n
    (hc b hT) (fun y hr hz s hs => (hpos s hs.1 ((WithTop.coe_le_coe.mpr hs.2).trans_lt hT) ⟨hr,hz⟩).2)
  apply LabelEstimates.of_flow_estimates hp hα χ φ T τ
  · intro n s hs ht
    exact (ringMeasure_ae_mem_upperRing α χ n).mono (fun y hy => (hpos s hs ht ⟨hy.1,hy.2.1⟩).2.le)
  · exact fun n s hs ht => (hr n s ht).1 s (right_mem_Icc.mpr hs)
  · exact fun n b ht => (hr n b ht).2.mono Ico_subset_Icc_self
  · exact fun s hs ht => (hd s hs ht).continuous.measurable
  · intro n s hs ht hl hr'
    have hJ := ringClock_pos (labelStrain (ringMeasure α χ) φ) n s
    have hsub : upperRing α χ n ⊆ Q := fun _ hy => ⟨hy.1,hy.2.1⟩
    obtain ⟨height,angle⟩ := hb n s hs ht hl hr'
    refine ⟨integrable_continuous_ringMeasure χ hp hα n (hd s hs ht).continuous.snd,height,angle,?_⟩
    rw [narrow_cylinder_integral (initialR_pos α hp hα n) hJ]
    exact narrow_cylinder_mass χ hp hα n (hd s hs ht).continuous.measurable hJ
      (fun y _ => hd s hs ht y) ((hinj s hs ht).mono hsub)
      (fun _ hy => hpos s hs ht (hsub hy)) (fun y hy => hj s hs ht y (hsub hy))

end
end EulerBlowup
