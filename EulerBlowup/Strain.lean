import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Vortex ring clocks from the axial strains

`W i` denotes the strain of the manuscript's vortex ring of index `i+1`.
Thus `ringClock W k` sums exactly `k` strains and denotes `J_{k+1}`.
-/

namespace EulerBlowup

open Set MeasureTheory
open scoped Interval

noncomputable def ringClock (W : ℕ → ℝ → ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  Real.exp ((∑ i ∈ Finset.range k, ∫ s in 0..t, W i s) / 2)

@[simp] theorem ringClock_initial (W : ℕ → ℝ → ℝ) (k : ℕ) :
    ringClock W k 0 = 1 := by simp [ringClock]

@[simp] theorem ringClock_empty (W : ℕ → ℝ → ℝ) (t : ℝ) :
    ringClock W 0 t = 1 := by simp [ringClock]

theorem ringClock_pos (W : ℕ → ℝ → ℝ) (k : ℕ) (t : ℝ) : 0 < ringClock W k t :=
  Real.exp_pos _

theorem log_adjacent_ringClock (W : ℕ → ℝ → ℝ) (k : ℕ) (t : ℝ) :
    Real.log (ringClock W (k+1) t / ringClock W k t) = (∫ s in 0..t, W k s) / 2 := by
  rw [Real.log_div (ringClock_pos ..).ne' (ringClock_pos ..).ne']
  simp only [ringClock, Real.log_exp, Finset.sum_range_succ]
  ring

theorem ringClock_succ_le {W : ℕ → ℝ → ℝ} {k : ℕ} {t : ℝ} (ht : 0 ≤ t)
    (hW : ∀ s ∈ Icc 0 t, W k s ≤ 0) : ringClock W (k+1) t ≤ ringClock W k t := by
  have h := intervalIntegral.integral_nonneg (μ := volume) ht
    (fun s hs => neg_nonneg.mpr (hW s hs))
  rw [intervalIntegral.integral_neg, neg_nonneg] at h
  simp only [ringClock, Finset.sum_range_succ, Real.exp_le_exp]
  linarith

/-- If all the inducing axial strains are nonpositive, the ring clock is
nonincreasing in time on each compact interval of classical existence. -/
theorem ringClock_le_earlier {W : ℕ → ℝ → ℝ} {k : ℕ} {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) (hc : ∀ i < k, ContinuousOn (W i) (Icc 0 t))
    (hW : ∀ i < k, ∀ x ∈ Icc s t, W i x ≤ 0) : ringClock W k t ≤ ringClock W k s := by
  apply Real.exp_le_exp.mpr
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply Finset.sum_le_sum
  intro i hi
  have hci := hc i (Finset.mem_range.mp hi)
  have hcs := hci.mono (Icc_subset_Icc le_rfl hst)
  have hct := hci.mono (Icc_subset_Icc hs le_rfl)
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcs.intervalIntegrable_of_Icc hs) (hct.intervalIntegrable_of_Icc hst)]
  have hn := intervalIntegral.integral_nonneg (μ := volume) hst
    (fun x hx => neg_nonneg.mpr (hW i (Finset.mem_range.mp hi) x hx))
  rw [intervalIntegral.integral_neg] at hn
  linarith

private theorem strainIntegral_hasDerivAt {f : ℝ → ℝ} {T t : ℝ}
    (hf : ContinuousOn f (Ico 0 T)) (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun u => ∫ s in 0..u, f s) (f t) t := by
  have hopen : ContinuousOn f (Ioo 0 T) := hf.mono Ioo_subset_Ico_self
  have hclosed : ContinuousOn f (Icc 0 t) :=
    hf.mono fun _ hx => ⟨hx.1, hx.2.trans_lt ht.2⟩
  exact intervalIntegral.integral_hasDerivAt_right
    (hclosed.intervalIntegrable_of_Icc ht.1.le)
    (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo hopen _ ht)
    (hopen.continuousAt (isOpen_Ioo.mem_nhds ht))

/-- Equation `eq:adjacent-clock-rate`, at each positive interior time. -/
theorem log_adjacent_ringClock_hasDerivAt {W : ℕ → ℝ → ℝ} {k : ℕ} {T t : ℝ}
    (hw : ContinuousOn (W k) (Ico 0 T)) (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun u => Real.log (ringClock W (k+1) u / ringClock W k u)) (W k t / 2) t := by
  simp only [log_adjacent_ringClock]
  exact (strainIntegral_hasDerivAt hw ht).div_const 2

/-- Equation `eq:ring-clock-rate` in derivative form. -/
theorem ringClock_hasDerivAt {W : ℕ → ℝ → ℝ} {k : ℕ} {T t : ℝ}
    (hw : ∀ i < k, ContinuousOn (W i) (Ico 0 T)) (ht : t ∈ Ioo 0 T) :
    HasDerivAt (ringClock W k) (ringClock W k t * ((∑ i ∈ Finset.range k, W i t) / 2)) t := by
  exact ((HasDerivAt.fun_sum fun i hi =>
    strainIntegral_hasDerivAt (hw i (Finset.mem_range.mp hi)) ht).div_const 2).exp

end EulerBlowup
