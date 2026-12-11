import EulerBlowup.CartesianDerivative
import EulerBlowup.VorticitySize

/-! The two distance regimes in Section 3 give a Hölder constant expressed
directly in terms of the prescribed cutoff. -/

namespace EulerBlowup

private theorem holder_near_endpoint {α : ℝ} (χ : RingCutoff) (hα₀ : 0 < α)
    (hα : α < 1/3) (x y : Space) (hd : 0 < ‖x-y‖)
    (hxy : ‖x-y‖ ≤ cylindricalRadius x / 2) :
    ‖cartesianInitialVorticity α χ x - cartesianInitialVorticity α χ y‖ ≤
      (2 + 4 * χ.derivSup) * ‖x-y‖ ^ α := by
  let S := Metric.closedBall x (cylindricalRadius x / 2)
  have hr : 0 < cylindricalRadius x / 2 := hd.trans_le hxy
  have hcut : 0 ≤ 2 + 4 * χ.derivSup := by linarith [χ.derivSup_nonneg]
  have lower (z : Space) (hz : z ∈ S) : cylindricalRadius x / 2 ≤ cylindricalRadius z := by
    change dist z x ≤ cylindricalRadius x / 2 at hz
    rw [dist_comm, dist_eq_norm] at hz
    linarith [cylindricalRadius_sub_le x z]
  have hdiff (z : Space) (hz : z ∈ S) : DifferentiableAt ℝ (cartesianInitialVorticity α χ) z :=
    (contDiffAt_cartesianInitialVorticity χ hα₀ hα (hr.trans_le (lower z hz))).differentiableAt
      (by simp)
  have hgrad (z : Space) (hz : z ∈ S) : ‖fderiv ℝ (cartesianInitialVorticity α χ) z‖ ≤
      (2 + 4 * χ.derivSup) * (cylindricalRadius x / 2) ^ (α-1) :=
    (norm_fderiv_cartesianInitialVorticity_le α χ hα₀ hα (hr.trans_le (lower z hz))).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hr (lower z hz) (by linarith)) hcut)
  have hx : x ∈ S := Metric.mem_closedBall_self hr.le
  have hy : y ∈ S := by simpa only [S, Metric.mem_closedBall, dist_comm y x, dist_eq_norm] using hxy
  have hm := (convex_closedBall x (cylindricalRadius x / 2)).norm_image_sub_le_of_norm_fderiv_le
    hdiff hgrad hy hx
  have hp := Real.rpow_le_rpow_of_nonpos hd hxy (by linarith : α-1 ≤ 0)
  calc
    _ ≤ _ := hm
    _ ≤ (2 + 4 * χ.derivSup) * ‖x-y‖ ^ (α-1) * ‖x-y‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp hcut) hd.le
    _ = _ := by rw [mul_assoc, ← Real.rpow_add_one hd.ne']; ring_nf

theorem cartesianInitialVorticity_holder_explicit {α : ℝ} (χ : RingCutoff)
    (hα₀ : 0 < α) (hα : α < 1/3) (x y : Space) :
    ‖cartesianInitialVorticity α χ x - cartesianInitialVorticity α χ y‖ ≤
      max (2 + 4 * χ.derivSup) (2 ^ (1+α)) * ‖x-y‖ ^ α := by
  by_cases heq : x = y
  · subst y
    simp [Real.zero_rpow hα₀.ne']
  have hd : 0 < ‖x-y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr heq)
  have hpow := Real.rpow_nonneg (norm_nonneg (x-y)) α
  by_cases hx : ‖x-y‖ ≤ cylindricalRadius x / 2
  · exact (holder_near_endpoint χ hα₀ hα x y hd hx).trans (mul_le_mul_of_nonneg_right
      (le_max_left _ _) hpow)
  by_cases hy : ‖x-y‖ ≤ cylindricalRadius y / 2
  · rw [norm_sub_rev] at hy hd
    have h := holder_near_endpoint χ hα₀ hα y x hd hy
    rw [norm_sub_rev, norm_sub_rev y x] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hpow)
  · have hfar : max (cylindricalRadius x) (cylindricalRadius y) ≤ 2 * ‖x-y‖ :=
      max_le (by linarith [lt_of_not_ge hx]) (by linarith [lt_of_not_ge hy])
    exact (cartesianInitialVorticity_far χ hα₀ hα x y hfar).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hpow)

end EulerBlowup
