import EulerBlowup.Cartesian
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Group.Bounded

/-! A second-order Taylor remainder bound for the Newtonian gradient kernel. -/

namespace EulerBlowup

open Set

noncomputable section

/-- The gradient kernel used in the three-dimensional Biot–Savart law. -/
def newtonGradientKernel (x : Space) : Space := (‖x‖ ^ 3)⁻¹ • x

private theorem newtonGradientKernel_contDiffAt {n : WithTop ℕ∞} {x : Space} (hx : x ≠ 0) :
    ContDiffAt ℝ n newtonGradientKernel x := by
  have hn : ContDiffAt ℝ n (fun z : Space => ‖z‖) x := contDiffAt_norm ℝ hx
  exact ((hn.pow 3).inv (pow_ne_zero 3 (norm_ne_zero_iff.mpr hx))).smul contDiffAt_id

private theorem newtonGradientKernel_smul {t : ℝ} (ht : 0 < t) (x : Space) :
    newtonGradientKernel (t • x) = (t ^ 2)⁻¹ • newtonGradientKernel x := by
  unfold newtonGradientKernel
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht, smul_smul, smul_smul]
  congr 1
  calc
    ((t * ‖x‖) ^ 3)⁻¹ * t = ((t ^ 3)⁻¹ * t) * (‖x‖ ^ 3)⁻¹ := by
      rw [mul_pow, mul_inv]
      ring
    _ = (t ^ 2)⁻¹ * (‖x‖ ^ 3)⁻¹ := by
      congr 1
      field_simp

private theorem fderiv_newtonGradientKernel_smul {t : ℝ} (ht : 0 < t) (x y : Space) :
    fderiv ℝ newtonGradientKernel (t • x) (t • y) =
      (t ^ 2)⁻¹ • fderiv ℝ newtonGradientKernel x y := by
  have hfun : (fun w => newtonGradientKernel (t • w)) = (t ^ 2)⁻¹ • newtonGradientKernel :=
    funext (newtonGradientKernel_smul ht)
  have hlin : t • fderiv ℝ newtonGradientKernel (t • x) =
      (t ^ 2)⁻¹ • fderiv ℝ newtonGradientKernel x := by
    rw [← fderiv_comp_smul, hfun, fderiv_const_smul_field, Pi.smul_apply]
  rw [map_smul]
  exact congrArg (fun d : Space →L[ℝ] Space => d y) hlin

private theorem unit_taylor_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ x y : Space, ‖x‖ = 1 → ‖y‖ ≤ 1 / 2 →
    ‖newtonGradientKernel (x - y) - newtonGradientKernel x + fderiv ℝ newtonGradientKernel x y‖ ≤
      C * ‖y‖ ^ 2 := by
  let D := fderiv ℝ newtonGradientKernel
  let DD := fderiv ℝ D
  let A : Set Space := {z | 1 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 3 / 2}
  have hcompact : IsCompact A := by
    apply (isCompact_closedBall (0 : Space) (3 / 2)).of_isClosed_subset
    · exact (isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)
    · intro z hz
      simpa only [Metric.mem_closedBall, dist_zero_right] using hz.2
  have hne {z : Space} (hz : z ∈ A) : z ≠ 0 := by
    apply norm_ne_zero_iff.mp
    exact (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) hz.1).ne'
  have hsmoothD {z : Space} (hz : z ∈ A) : ContDiffAt ℝ 2 D z :=
    (newtonGradientKernel_contDiffAt (n := 3) (hne hz)).fderiv_right (by norm_num)
  have hcontinuousDD : ContinuousOn DD A := fun z hz =>
    ((hsmoothD hz).fderiv_right (m := 1) (by norm_num)).continuousAt.continuousWithinAt
  obtain ⟨M, hM⟩ := hcompact.exists_bound_of_continuousOn (f := DD) hcontinuousDD
  let C := max M 0
  have hC : 0 ≤ C := le_max_right _ _
  have hDD (z : Space) (hz : z ∈ A) : ‖DD z‖ ≤ C := (hM z hz).trans (le_max_left _ _)
  refine ⟨C, hC, fun x y hx hy => ?_⟩
  let B := Metric.closedBall x ‖y‖
  have hBnorm {z : Space} (hz : z ∈ B) : ‖z - x‖ ≤ ‖y‖ := by
    simpa only [B, Metric.mem_closedBall, dist_eq_norm] using hz
  have hBA : B ⊆ A := by
    intro z hz
    have hnear := (hBnorm hz).trans hy
    have hlower := norm_sub_norm_le x z
    rw [norm_sub_rev, hx] at hlower
    have hupper := norm_sub_norm_le z x
    rw [hx] at hupper
    exact ⟨by linarith, by linarith⟩
  have hxB : x ∈ B := Metric.mem_closedBall_self (norm_nonneg _)
  have hyB : x - y ∈ B := by
    have hd : (x - y) - x = -y := by abel
    rw [Metric.mem_closedBall, dist_eq_norm, hd, norm_neg]
  have hconvex : Convex ℝ B := convex_closedBall _ _
  have hD (z : Space) (hz : z ∈ B) : ‖D z - D x‖ ≤ C * ‖y‖ := by
    apply le_trans (hconvex.norm_image_sub_le_of_norm_fderiv_le
      (fun w hw => (hsmoothD (hBA hw)).differentiableAt (by norm_num))
      (fun w hw => hDD w (hBA hw)) hxB hz)
    exact mul_le_mul_of_nonneg_left (hBnorm hz) hC
  let g := fun z => newtonGradientKernel z - D x z
  have hg (z : Space) (hz : z ∈ B) : HasFDerivAt g (D z - D x) z :=
    ((newtonGradientKernel_contDiffAt (n := 1) (hne (hBA hz))).differentiableAt one_ne_zero).hasFDerivAt.sub
      (D x).hasFDerivAt
  have h := hconvex.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z hz => (hg z hz).hasFDerivWithinAt) hD hxB hyB
  have hgsub : g (x - y) - g x =
      newtonGradientKernel (x - y) - newtonGradientKernel x + D x y := by
    dsimp only [g]
    rw [map_sub]
    abel
  have hdist : ‖(x - y) - x‖ = ‖y‖ := by
    rw [show (x - y) - x = -y by abel, norm_neg]
  rw [hgsub, hdist] at h
  calc
    _ ≤ (C * ‖y‖) * ‖y‖ := h
    _ = C * ‖y‖ ^ 2 := by ring

/-- The quadratic Taylor remainder, uniform over every displacement with
`2 * ‖y‖ ≤ ‖x‖` and every nonzero base point. -/
theorem newtonGradientKernel_taylor_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ x y : Space,
    0 < ‖x‖ → 2 * ‖y‖ ≤ ‖x‖ →
    ‖newtonGradientKernel (x - y) - newtonGradientKernel x + fderiv ℝ newtonGradientKernel x y‖ ≤
      C * (‖x‖ ^ 4)⁻¹ * ‖y‖ ^ 2 := by
  obtain ⟨C, hC, h⟩ := unit_taylor_bound
  refine ⟨C, hC, fun x y hx hy => ?_⟩
  let t := ‖x‖
  let u := t⁻¹ • x
  let v := t⁻¹ • y
  have ht : 0 < t := hx
  have hu : ‖u‖ = 1 := by
    change ‖t⁻¹ • x‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht)]
    exact inv_mul_cancel₀ ht.ne'
  have hv : ‖v‖ = ‖y‖ / t := by
    change ‖t⁻¹ • y‖ = ‖y‖ / t
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht), div_eq_mul_inv, mul_comm]
  have hvsmall : ‖v‖ ≤ 1 / 2 := by
    rw [hv, div_le_iff₀ ht]
    change 2 * ‖y‖ ≤ t at hy
    linarith
  have hxu : t • u = x := smul_inv_smul₀ ht.ne' _
  have hyv : t • v = y := smul_inv_smul₀ ht.ne' _
  have heq : newtonGradientKernel (x - y) - newtonGradientKernel x + fderiv ℝ newtonGradientKernel x y =
      (t ^ 2)⁻¹ • (newtonGradientKernel (u - v) - newtonGradientKernel u + fderiv ℝ newtonGradientKernel u v) := by
    rw [← hxu, ← hyv, ← smul_sub t, newtonGradientKernel_smul ht, newtonGradientKernel_smul ht,
      fderiv_newtonGradientKernel_smul ht, smul_add, smul_sub]
  have hinv : 0 ≤ (t ^ 2)⁻¹ := by positivity
  rw [heq, norm_smul, Real.norm_eq_abs, abs_of_nonneg hinv]
  calc
    _ ≤ (t ^ 2)⁻¹ * (C * ‖v‖ ^ 2) := mul_le_mul_of_nonneg_left (h u v hu hvsmall) hinv
    _ = C * (‖x‖ ^ 4)⁻¹ * ‖y‖ ^ 2 := by
      rw [hv]
      change (t ^ 2)⁻¹ * (C * (‖y‖ / t) ^ 2) = C * (t ^ 4)⁻¹ * ‖y‖ ^ 2
      field_simp

end

end EulerBlowup
