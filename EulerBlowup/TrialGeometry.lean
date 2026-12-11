import EulerBlowup.EulerRingClocks
import EulerBlowup.ActiveFlowEstimates
import EulerBlowup.StageDuration

/-! Extending the estimates from the capped trial interval to the actual first threshold. -/
namespace EulerBlowup
open Set MeasureTheory
noncomputable section
local notation "Plane" => ℝ × ℝ
local notation "Q" => SProd.sprod (Ioi (0:ℝ)) (Ioi (0:ℝ))

/-- The time added at the start of the interval in the definition of T₁. -/
def trialDuration (α : ℝ) (n : ℕ) : ℝ :=
  ((10:ℝ)^22 * (lambda α * (2^(n+1)-1)))^8 * Real.exp (-(beta α * lambda α * (2^n-1)))

private theorem previous_clock_le {α : ℝ} {T : WithTop ℝ} {J : ℝ → ℝ} {W : ℕ → ℝ → ℝ}
    (H : ThresholdClocks T J (fun n => ringClock W (n+1)))
    (hlpos : 0 < lambda α)
    (hcont : ∀ i (s : ℝ), (s : WithTop ℝ) < T → ContinuousOn (W i) (Icc 0 s))
    (hneg : ∀ i (s : ℝ), 0 ≤ s → (s : WithTop ℝ) < T → W i s ≤ 0)
    (n : ℕ) (s : ℝ) (hT : (s : WithTop ℝ) < T)
    (hl : stageLeft (thresholdStop α T (fun n => ringClock W (n+1))) n < (s : WithTop ℝ))
    (hr : (s : WithTop ℝ) < thresholdStop α T (fun n => ringClock W (n+1)) n) :
    ringClock W n s ≤ Real.exp (-lambda α*((2:ℝ)^n-1)) := by
  cases n with
  | zero => simp
  | succ n =>
    obtain ⟨a,ha,hea,hvalue⟩ := H.previous_clock_at_stop hlpos (hl.trans hr)
    have has : a ≤ s := WithTop.coe_le_coe.mp (hea ▸ hl.le)
    have he : Real.exp (-lambda α * ((2:ℝ)^(n+1)-1)) = ringClock W (n+1) a := by
      apply Real.log_injOn_pos (Real.exp_pos _) (ringClock_pos ..)
      rw [Real.log_exp]
      linarith
    rw [he]
    exact ringClock_le_earlier ha has (fun i _ => hcont i s hT)
      (fun i _ x hx => hneg i x (ha.trans hx.1) ((WithTop.coe_le_coe.mpr hx.2).trans_lt hT))

/-- A lower bound on the good labels for this single index determines its
duration. It can therefore be applied before starting the next index. -/
theorem stop_le_of_capped_ring_mass {α : ℝ} (χ : RingCutoff) (hp : 0 < α) (hα : α < 1/3)
    {T : WithTop ℝ} (φ : Plane → ℝ → Plane)
    (H : ThresholdClocks T (meridionalClock φ) (nextLabelClock α χ φ))
    (hc : ∀ b : ℝ, (b : WithTop ℝ) < T →
      ContinuousOn (fun p : Plane × ℝ => φ p.1 p.2) (univ ×ˢ Icc 0 b))
    (hpos : ∀ s : ℝ, 0 ≤ s → (s : WithTop ℝ) < T → MapsTo (φ · s) Q Q)
    (n : ℕ) {σ : ℝ} (hσ₀ : 0 ≤ σ) (hσT : (σ : WithTop ℝ) < T)
    (hσ : (σ : WithTop ℝ) = stageLeft (thresholdStop α T (nextLabelClock α χ φ)) n)
    (htrial : ∀ x : ℝ, σ < x → (x : WithTop ℝ) < thresholdStop α T (nextLabelClock α χ φ) n →
      x < σ + trialDuration α n → let J := ringClock (labelStrain (ringMeasure α χ) φ) n x
      initialR α n^(1+α)*initialZ α n/64 ≤
        (ringMeasure α χ n).real (activeLabels φ x (initialR α n) (initialZ α n) J)) :
    thresholdStop α T (nextLabelClock α χ φ) n ≤ ↑(σ + trialDuration α n) := by
  let W := labelStrain (ringMeasure α χ) φ
  let c := nextLabelClock α χ φ
  let τ := thresholdStop α T c
  have hup (i : ℕ) (s : ℝ) (hs : 0 ≤ s) (ht : (s : WithTop ℝ) < T) :
      ∀ᵐ y ∂ringMeasure α χ i, 0 ≤ (φ y s).2 :=
    (ringMeasure_ae_mem_upperRing α χ i).mono (fun _ hy => (hpos s hs ht ⟨hy.1,hy.2.1⟩).2.le)
  have hreg (i : ℕ) (b : ℝ) (ht : (b : WithTop ℝ) < T) := labelStrain_continuousOn_interval χ hp hα i
    (hc b ht) (fun y hr hz s hs => (hpos s hs.1 ((WithTop.coe_le_coe.mpr hs.2).trans_lt ht) ⟨hr,hz⟩).2)
  have hneg (i : ℕ) (s : ℝ) (hs : 0 ≤ s) (ht : (s : WithTop ℝ) < T) : W i s ≤ 0 := by
    apply neg_nonpos.mpr (integral_nonneg_of_ae ?_)
    filter_upwards [hup i s hs ht] with y hy
    unfold axialKernel
    positivity
  have hcs (s : ℝ) (hs : 0 ≤ s) (ht : (s : WithTop ℝ) < T) : Continuous (φ · s) := by
    rw [← continuousOn_univ]
    exact (hc s ht).comp (continuous_id.prodMk continuous_const).continuousOn
      (fun _ hy => ⟨hy,right_mem_Icc.mpr hs⟩)
  have hstart : 0 ≤ -Real.log (c n σ) := by
    apply neg_nonneg.mpr (Real.log_nonpos (ringClock_pos ..).le ?_)
    rw [← ringClock_initial W (n+1)]
    exact ringClock_le_earlier (le_refl 0) hσ₀ (fun i _ => (hreg i σ hσT).2)
      (fun i _ r hr => hneg i r hr.1 ((WithTop.coe_le_coe.mpr hr.2).trans_lt hσT))
  show τ n ≤ ((σ + trialDuration α n : ℝ) : WithTop ℝ)
  apply H.stop_le_cap hp hα n σ hσ₀ (ringClock_initial ..) hstart
  dsimp only
  intro x hx hxr
  have hxT := hxr.trans_le (thresholdStop_le n)
  have hxpos := hσ₀.trans_lt hx.1
  have hxl : stageLeft τ n < (x : WithTop ℝ) := hσ ▸ WithTop.coe_lt_coe.mpr hx.1
  letI := ringMeasure_isFiniteMeasure α χ n hp hα
  have hm := htrial x hx.1 hxr hx.2
  have hk := axial_strain_lower_of_good_labels (ringMeasure α χ n) (fun y => (φ y x).1)
    (fun y => (φ y x).2) (activeLabels_measurable (hcs x hxpos.le hxT).measurable ..)
    (initialR_pos α hp hα n) (initialZ_pos α n) (ringClock_pos W n x)
    (hup n x hxpos.le hxT) ((hreg n x hxT).1 x (right_mem_Icc.mpr hxpos.le)) (fun _ h => h) hm
  have hprev := previous_clock_le (W := W) H (lambda_pos α hp hα) (fun i b hb => (hreg i b hb).2)
    hneg n x hxT hxl hxr
  have hscale := initial_scales_strain_lower hp hα n (ringClock_pos W n x) hprev
  obtain ⟨b',hxb,hb⟩ := exists_between hxT
  obtain ⟨b,rfl⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt hb)
  have hder := ringClock_hasDerivAt (W := W) (k := n+1)
    (fun i _ => (hreg i b hb).2.mono Ico_subset_Icc_self) ⟨hxpos,WithTop.coe_lt_coe.mp hxb⟩
  have hlog := (hder.log (ringClock_pos ..).ne').neg
  refine ⟨_,hlog,?_⟩
  rw [mul_div_cancel_left₀ _ (ringClock_pos ..).ne', Finset.sum_range_succ]
  have hsum := Finset.sum_nonpos (s := Finset.range n) (fun i _ => hneg i x hxpos.le hxT)
  have hweight := mul_le_mul_of_nonneg_left hscale (by norm_num : 0 ≤ (10:ℝ)^(-14:ℤ))
  rw [mul_assoc ((10:ℝ)^22) (lambda α)] at hweight
  simp only [mul_div_assoc] at hk ⊢
  have heW : W n x = -(∫ y, axialKernel (φ y x).1 (φ y x).2 ∂ringMeasure α χ n) := rfl
  linarith only [heW,hk,hweight,hsum]

/-- The active-label mass need only be proved before the cap. In particular,
no control on the set of good labels beyond the trial interval is assumed. -/
theorem LabelEstimates.of_capped_mass {α : ℝ} (χ : RingCutoff) (hp : 0 < α) (hα : α < 1/3)
    {T : WithTop ℝ} (hT : 0 ≤ T) (φ : Plane → ℝ → Plane)
    (H : ThresholdClocks T (meridionalClock φ) (nextLabelClock α χ φ))
    (hc : ∀ b : ℝ, (b : WithTop ℝ) < T →
      ContinuousOn (fun p : Plane × ℝ => φ p.1 p.2) (univ ×ˢ Icc 0 b))
    (hpos : ∀ s : ℝ, 0 ≤ s → (s : WithTop ℝ) < T → MapsTo (φ · s) Q Q)
    (htrial : ∀ n (σ s : ℝ),
      stageLeft (thresholdStop α T (nextLabelClock α χ φ)) n = (σ : WithTop ℝ) → σ < s →
      (s : WithTop ℝ) < thresholdStop α T (nextLabelClock α χ φ) n → s < σ + trialDuration α n →
      let J := ringClock (labelStrain (ringMeasure α χ) φ) n s
      initialR α n^(1+α)*initialZ α n/64 ≤
        (ringMeasure α χ n).real (activeLabels φ s (initialR α n) (initialZ α n) J)) :
    LabelEstimates α T (thresholdStop α T (nextLabelClock α χ φ)) (ringMeasure α χ) φ := by
  let W := labelStrain (ringMeasure α χ) φ
  let c := nextLabelClock α χ φ
  let τ := thresholdStop α T c
  have hup (i : ℕ) (s : ℝ) (hs : 0 ≤ s) (ht : (s : WithTop ℝ) < T) :
      ∀ᵐ y ∂ringMeasure α χ i, 0 ≤ (φ y s).2 :=
    (ringMeasure_ae_mem_upperRing α χ i).mono (fun _ hy => (hpos s hs ht ⟨hy.1,hy.2.1⟩).2.le)
  have hreg (i : ℕ) (b : ℝ) (ht : (b : WithTop ℝ) < T) := labelStrain_continuousOn_interval χ hp hα i
    (hc b ht) (fun y hr hz s hs => (hpos s hs.1 ((WithTop.coe_le_coe.mpr hs.2).trans_lt ht) ⟨hr,hz⟩).2)
  have hneg (i : ℕ) (s : ℝ) (hs : 0 ≤ s) (ht : (s : WithTop ℝ) < T) : W i s ≤ 0 := by
    apply neg_nonpos.mpr (integral_nonneg_of_ae ?_)
    filter_upwards [hup i s hs ht] with y hy
    unfold axialKernel
    positivity
  have hcs (s : ℝ) (hs : 0 ≤ s) (ht : (s : WithTop ℝ) < T) : Continuous (φ · s) := by
    rw [← continuousOn_univ]
    exact (hc s ht).comp (continuous_id.prodMk continuous_const).continuousOn
      (fun _ hy => ⟨hy,right_mem_Icc.mpr hs⟩)
  refine ⟨hup,fun i s hs ht => (hreg i s ht).1 s (right_mem_Icc.mpr hs),
    fun i b ht => (hreg i b ht).2.mono Ico_subset_Icc_self,?_⟩
  intro n s hs ht hl hr
  have hl₀ : (0 : WithTop ℝ) ≤ stageLeft τ n := by
    cases n with
    | zero => exact le_rfl
    | succ i => exact thresholdStop_nonneg hT i
  obtain ⟨σ,hσ⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt hl)
  have hσ₀ : 0 ≤ σ := WithTop.coe_le_coe.mp (hσ ▸ hl₀)
  have hσs : σ < s := WithTop.coe_lt_coe.mp (hσ ▸ hl)
  have hσT := (WithTop.coe_lt_coe.mpr hσs).trans ht
  have hcap := stop_le_of_capped_ring_mass χ hp hα φ H hc hpos n hσ₀ hσT hσ
    (fun x => htrial n σ x hσ.symm)
  exact ⟨activeLabels_measurable (hcs s hs ht).measurable ..,
    htrial n σ s hσ.symm hσs hr (WithTop.coe_lt_coe.mp (hr.trans_le hcap))⟩

end
end EulerBlowup
