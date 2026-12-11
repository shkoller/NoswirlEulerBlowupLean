import EulerBlowup.NewtonKernelTaylor

/-! Smooth near and far cutoff functions for the Newtonian gradient kernel. -/

namespace EulerBlowup

open Set Filter Metric
open scoped Topology ContDiff

noncomputable section

private def schauderBump : ContDiffBump (0 : Space) := ⟨1, 2, by norm_num, by norm_num⟩

/-- A smooth radial cutoff function equal to one on the unit ball and zero
at distance two and beyond. -/
def schauderCutoff : Space → ℝ := schauderBump

theorem schauderCutoff_contDiff : ContDiff ℝ ∞ schauderCutoff := schauderBump.contDiff

theorem schauderCutoff_nonneg (z : Space) : 0 ≤ schauderCutoff z := schauderBump.nonneg' z

theorem schauderCutoff_le_one (z : Space) : schauderCutoff z ≤ 1 := schauderBump.le_one

theorem schauderCutoff_eq_one {z : Space} (hz : ‖z‖ ≤ 1) : schauderCutoff z = 1 :=
  schauderBump.one_of_mem_closedBall (by simpa [dist_zero_right] using hz)

theorem schauderCutoff_eq_zero {z : Space} (hz : 2 ≤ ‖z‖) : schauderCutoff z = 0 :=
  schauderBump.zero_of_le_dist (by simpa [dist_zero_right] using hz)

theorem newtonGradientKernel_contDiffAt_ne {n : WithTop ℕ∞} {z : Space} (hz : z ≠ 0) :
    ContDiffAt ℝ n newtonGradientKernel z :=
  (((contDiffAt_norm ℝ hz).pow 3).inv (pow_ne_zero 3 (norm_ne_zero_iff.mpr hz))).smul contDiffAt_id

theorem newtonGradientKernel_homogeneous {t : ℝ} (ht : 0 < t) (z : Space) :
    newtonGradientKernel (t • z) = (t ^ 2)⁻¹ • newtonGradientKernel z := by
  unfold newtonGradientKernel
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht, smul_smul, smul_smul, mul_pow, mul_inv]
  congr 1
  have ht' : t ≠ 0 := ht.ne'
  field_simp

/-- The annular kernel obtained by subtracting the cutoff function evaluated
at twice the radius. -/
def schauderAnnulusKernel (z : Space) : Space :=
  (schauderCutoff z - schauderCutoff ((2 : ℝ) • z)) • newtonGradientKernel z

/-- The part of the gradient kernel away from the singularity. -/
def schauderFarKernel (z : Space) : Space :=
  (1 - schauderCutoff z) • newtonGradientKernel z

theorem schauderAnnulusKernel_contDiff : ContDiff ℝ ∞ schauderAnnulusKernel := by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  rcases eq_or_ne z 0 with rfl | hz
  · apply ContDiffAt.congr_of_eventuallyEq (f := fun _ : Space => (0 : Space)) contDiffAt_const
    filter_upwards [ball_mem_nhds (0 : Space) (by norm_num : (0 : ℝ) < 1/2)] with w hw
    have h : ‖w‖ < 1/2 := by simpa [dist_zero_right] using hw
    have h₂ : ‖(2 : ℝ) • w‖ ≤ 1 := by rw [norm_smul]; norm_num; linarith
    simp only [schauderAnnulusKernel, schauderCutoff_eq_one (by linarith : ‖w‖ ≤ 1),
      schauderCutoff_eq_one h₂, sub_self, zero_smul]
  · have h := (schauderCutoff_contDiff.comp (contDiff_id.const_smul (2 : ℝ))).contDiffAt (x := z)
    exact (schauderCutoff_contDiff.contDiffAt.sub h).smul (newtonGradientKernel_contDiffAt_ne hz)

theorem schauderAnnulusKernel_hasCompactSupport : HasCompactSupport schauderAnnulusKernel := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Space) 2) ?_
  intro z hz
  by_contra hn
  have hh : 2 ≤ ‖z‖ := (not_le.mp (by simpa [dist_zero_right] using hn)).le
  have h₂ : 2 ≤ ‖(2 : ℝ) • z‖ := by rw [norm_smul]; norm_num; linarith
  exact hz (by simp only [schauderAnnulusKernel, schauderCutoff_eq_zero hh,
    schauderCutoff_eq_zero h₂, sub_self, zero_smul])

theorem schauderFarKernel_contDiff : ContDiff ℝ ∞ schauderFarKernel := by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  rcases eq_or_ne z 0 with rfl | hz
  · apply ContDiffAt.congr_of_eventuallyEq (f := fun _ : Space => (0 : Space)) contDiffAt_const
    filter_upwards [ball_mem_nhds (0 : Space) (by norm_num : (0 : ℝ) < 1)] with w hw
    have h : ‖w‖ < 1 := by simpa [dist_zero_right] using hw
    simp only [schauderFarKernel, schauderCutoff_eq_one h.le, sub_self, zero_smul]
  · exact (contDiffAt_const.sub schauderCutoff_contDiff.contDiffAt).smul
      (newtonGradientKernel_contDiffAt_ne hz)

theorem schauderFarKernel_eventuallyEq {z : Space} (hz : 2 < ‖z‖) :
    schauderFarKernel =ᶠ[𝓝 z] newtonGradientKernel := by
  filter_upwards [continuous_norm.continuousAt.eventually_const_lt hz] with w hw
  simp only [schauderFarKernel, schauderCutoff_eq_zero hw.le, sub_zero, one_smul]

/-- The annular kernel at scale `2⁻ⁿ`, with the homogeneity of the
Newtonian gradient kernel. -/
def schauderDyadicKernel (n : ℕ) (z : Space) : Space :=
  ((2 : ℝ) ^ n) ^ 2 • schauderAnnulusKernel (((2 : ℝ) ^ n) • z)

theorem schauderDyadicKernel_eq (n : ℕ) (z : Space) :
    schauderDyadicKernel n z =
      (schauderCutoff (((2 : ℝ) ^ n) • z) - schauderCutoff (((2 : ℝ) ^ (n + 1)) • z)) •
        newtonGradientKernel z := by
  have ht : 0 < (2 : ℝ)^n := by positivity
  simp only [schauderDyadicKernel, schauderAnnulusKernel,
    newtonGradientKernel_homogeneous ht, smul_smul, pow_succ _ n, mul_comm (2 : ℝ)]
  congr 1
  field_simp

theorem schauderDyadicKernel_contDiff (n : ℕ) : ContDiff ℝ ∞ (schauderDyadicKernel n) :=
  (schauderAnnulusKernel_contDiff.comp (contDiff_id.const_smul _)).const_smul _

theorem schauderDyadicKernel_hasCompactSupport (n : ℕ) : HasCompactSupport (schauderDyadicKernel n) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Space) 2) ?_
  intro z hz
  by_contra hn
  have h : 2 ≤ ‖z‖ := (not_le.mp (by simpa [dist_zero_right] using hn)).le
  have hscale (m : ℕ) : 2 ≤ ‖((2 : ℝ) ^ m) • z‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact h.trans (le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ (by norm_num)))
  exact hz (by simp only [schauderDyadicKernel_eq, schauderCutoff_eq_zero (hscale n),
    schauderCutoff_eq_zero (hscale (n+1)), sub_self, zero_smul])

theorem schauderFar_add_dyadicPartial (N : ℕ) (z : Space) :
    schauderFarKernel z + (∑ n ∈ Finset.range N, schauderDyadicKernel n z) =
      (1 - schauderCutoff (((2 : ℝ) ^ N) • z)) • newtonGradientKernel z := by
  induction N with
  | zero => simp [schauderFarKernel]
  | succ N hN =>
    rw [Finset.sum_range_succ, ← add_assoc, hN, schauderDyadicKernel_eq, ← add_smul]
    congr 1
    ring

end

end EulerBlowup
