import EulerBlowup.AxialKernel
import EulerBlowup.Endpoint
import EulerBlowup.Strain
import EulerBlowup.UniformSlope

/-! # From the active set of labels to the lifetime bound

The input measure for index `n` is the initial upper-ring vorticity measure
for manuscript index `j = n+1`. Its identification with transported Euler
vorticity and the good-label estimate are upstream analytic obligations.
-/

namespace EulerBlowup

open Set MeasureTheory

noncomputable def labelStrain {Y : Type*} [MeasurableSpace Y]
    (μ : ℕ → Measure Y) (φ : Y → ℝ → ℝ × ℝ) (n : ℕ) (s : ℝ) : ℝ :=
  -(∫ y, axialKernel (φ y s).1 (φ y s).2 ∂μ n)

/-- The set from Step 6a at time `s`, with `J` equal to `J_j(s)`. -/
def activeLabels {Y : Type*} (φ : Y → ℝ → ℝ × ℝ) (s R Z J : ℝ) : Set Y :=
  {y | 0 < (φ y s).2 ∧ R/(32*J) ≤ (φ y s).1 ∧
    (φ y s).1 ≤ 4*(φ y s).2 ∧ (φ y s).2 ≤ 24*Z*J^2}

/-- Inputs to Steps 6a and 6c, in addition to the stopping-clock identities.
All clocks in the geometric premises are computed from the label integrals.
For positive times, continuity of the strains is needed only locally before
the maximal time. -/
structure LabelEstimates {Y : Type*} [MeasurableSpace Y]
    (α : ℝ) (T : WithTop ℝ) (τ : ℕ → WithTop ℝ)
    (μ : ℕ → Measure Y) (φ : Y → ℝ → ℝ × ℝ) : Prop where
  upper : ∀ n (s : ℝ), 0 ≤ s → (s : WithTop ℝ) < T → ∀ᵐ y ∂μ n, 0 ≤ (φ y s).2
  integrable : ∀ n (s : ℝ), 0 ≤ s → (s : WithTop ℝ) < T →
    Integrable (fun y => axialKernel (φ y s).1 (φ y s).2) (μ n)
  strain_continuous : ∀ i (b : ℝ), (b : WithTop ℝ) < T →
    ContinuousOn (labelStrain μ φ i) (Ico 0 b)
  geometry : ∀ n (s : ℝ), 0 ≤ s → (s : WithTop ℝ) < T →
    stageLeft τ n < (s : WithTop ℝ) → (s : WithTop ℝ) < τ n →
    let W := labelStrain μ φ
    let J := ringClock W n s
    let good := activeLabels φ s (initialR α n) (initialZ α n) J
    MeasurableSet good ∧
      initialR α n ^ (1+α) * initialZ α n / 64 ≤ (μ n).real good

/-- The scalar conclusion of Proposition 6.3 under the explicit geometric
and stopping hypotheses. In particular the uniform constant, the clock
slope, the finite subdivision, and finite lifetime are all conclusions. -/
theorem lifetime_of_active_labels {Y : Type*} [MeasurableSpace Y]
    (μ : ℕ → Measure Y) [∀ n, IsFiniteMeasure (μ n)] (φ : Y → ℝ → ℝ × ℝ)
    {α β₀ : ℝ} {T : WithTop ℝ} {J : ℝ → ℝ}
    (hα₀ : 0 < α) (hα : α < 1/3) (hβpos : 0 < β₀) (hβ₀ : β₀ < beta α / 2)
    (P : StoppingClocks α β₀ T J)
    (hclock : P.clock = fun n => ringClock (labelStrain μ φ) (n+1))
    (H : LabelEstimates α T P.right μ φ)
    (clock_bounds : ∀ n (s : ℝ), 0 ≤ s → (s : WithTop ℝ) < T →
      stageLeft P.right n < (s : WithTop ℝ) → (s : WithTop ℝ) < P.right n →
      ringClock (labelStrain μ φ) n s ≤ Real.exp (-lambda α * ((2:ℝ)^n-1)) ∧
      -Real.log (ringClock (labelStrain μ φ) (n+1) s) ≤ lambda α * ((2:ℝ)^(n+1)-1)) :
    ∃ C : ℝ, 0 < C ∧
      (∀ t : ℝ, 0 ≤ t → (t : WithTop ℝ) < T →
        0 < J t ^ β₀ ∧ J t ^ β₀ ≤ 1 - β₀ * C / 2 * t) ∧
      T ≤ ((2/(β₀*C) : ℝ) : WithTop ℝ) ∧ T ≠ ⊤ := by
  obtain ⟨C, hC, hslope⟩ := exists_uniform_clock_slope hα₀ hα hβpos hβ₀
  let W := labelStrain μ φ
  suffices h : ∀ n (s : ℝ), 0 ≤ s → (s : WithTop ℝ) < T →
      stageLeft P.right n < (s : WithTop ℝ) → (s : WithTop ℝ) < P.right n →
      deriv (fun t => P.clock n t ^ β₀) s ≤ -(β₀ * C / 2) by
    let stages : StoppingStages α β₀ C T J := { toStoppingClocks := P, slope := h }
    exact ⟨C, hC, fun _ hs ht => stages.true_clock_bound hα₀ hα hβpos.le hs ht,
      stages.lifetime_le hα₀ hα hβpos hC⟩
  intro n s hs ht hl hr
  have hleft : (0 : WithTop ℝ) ≤ stageLeft P.right n := by
    cases n with
    | zero => exact le_rfl
    | succ n => exact P.right_nonneg.trans (P.right_mono (Nat.zero_le n))
  have hspos : 0 < s := WithTop.coe_lt_coe.mp (hleft.trans_lt hl)
  obtain ⟨b', hsb, hb'⟩ := exists_between ht
  obtain ⟨b, rfl⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt hb')
  have hd := ringClock_hasDerivAt (k := n+1)
    (fun i _ => H.strain_continuous i b hb') ⟨hspos, WithTop.coe_lt_coe.mp hsb⟩
  obtain ⟨hg, hm⟩ := H.geometry n s hs ht hl hr
  obtain ⟨hprev, hnext⟩ := clock_bounds n s hs ht hl hr
  have hk := axial_strain_lower_of_good_labels (μ n) (fun y => (φ y s).1) (fun y => (φ y s).2)
    hg (initialR_pos α hα₀ hα n) (initialZ_pos α n) (ringClock_pos W n s)
    (H.upper n s hs ht) (H.integrable n s hs ht) (fun _ hy => hy) hm
  have hz := initial_scales_strain_lower hα₀ hα n (ringClock_pos W n s) hprev
  have hneg (i : ℕ) : W i s ≤ 0 := by
    apply neg_nonpos.mpr
    apply integral_nonneg_of_ae
    filter_upwards [H.upper i s hs ht] with y hy
    unfold axialKernel
    positivity
  have hsum : (∑ i ∈ Finset.range n, W i s) ≤ 0 := Finset.sum_nonpos fun i _ => hneg i
  rw [hclock]
  apply hslope n (ringClock W (n+1)) s (W n s) (ringClock_pos ..) hd.differentiableAt hnext
  · change _ ≤ -(-(∫ y, axialKernel (φ y s).1 (φ y s).2 ∂μ n))
    rw [neg_neg]
    apply le_trans _ hk
    simpa only [mul_div_assoc] using
      mul_le_mul_of_nonneg_left hz (by norm_num : 0 ≤ (10:ℝ)^(-14:ℤ))
  · change deriv (ringClock W (n+1)) s / ringClock W (n+1) s ≤ W n s / 2
    rw [hd.deriv, mul_div_cancel_left₀ _ (ringClock_pos W (n+1) s).ne',
      Finset.sum_range_succ]
    linarith

end EulerBlowup
