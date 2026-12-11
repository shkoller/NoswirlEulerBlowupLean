import EulerBlowup.Scales
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Uniform exponential error estimate of Section 6, Step 1. -/
namespace EulerBlowup
open Real
noncomputable section

private theorem log_ten_le : log 10 ≤ 7/3 := by
  have he : (2.7:ℝ) ≤ exp 1 := by linarith [exp_one_gt_d9]
  have h7 : (10:ℝ)^3 ≤ exp 7 := by
    calc _ ≤ (2.7:ℝ)^7 := by norm_num
         _ ≤ (exp 1)^7 := pow_le_pow_left₀ (by norm_num) he _
         _ = _ := by rw [←exp_nat_mul];norm_num
  have H := (log_le_iff_le_exp (by norm_num : 0<(10:ℝ)^3)).mpr h7
  rw [log_pow] at H
  push_cast at H; linarith

theorem exponential_error_absorption {b : ℝ} (hb : 76800 ≤ b) :
    (10:ℝ)^1100*b^150*exp (-b/3) < exp (-21000) ∧
      exp (-21000:ℝ) < exp (-110:ℝ) ∧ exp (-110:ℝ) < (10:ℝ)^(-40:ℤ) := by
  have hb₀ : 0 < b := by linarith
  have h₀ : log 76800 ≤ 12 := by
    apply (log_le_iff_le_exp (by norm_num)).2
    calc _ ≤ (2.7:ℝ)^12 := by norm_num
         _ ≤ (exp 1)^12 := pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) _
         _ = _ := by rw [←exp_nat_mul]; norm_num
  have hb' := log_le_sub_one_of_pos (by positivity : 0 < b/76800)
  rw [log_div hb₀.ne' (by norm_num)] at hb'
  constructor
  · apply (log_lt_iff_lt_exp (by positivity)).1
    rw [log_mul (by positivity) (exp_pos _).ne',log_exp,log_mul (by norm_num) (by positivity),log_pow,log_pow]
    push_cast;linarith [log_ten_le]
  · refine ⟨exp_lt_exp.mpr (by norm_num),?_⟩
    apply (lt_log_iff_exp_lt (by positivity)).1
    rw [log_zpow];push_cast;linarith [log_ten_le]

theorem stage_polynomial_scale_lt {α : ℝ} (hp : 0 < α) (hα : α < 1/3) (m : ℕ) :
    lambda α*((2:ℝ)^(m+2)-1) < (beta α*lambda α*(2:ℝ)^m)^2 := by
  have hl := lambda_pos α hp hα
  have hβ := beta_pos α hα
  have heq : lambda α = (α/400)*(beta α*lambda α)^2 := by
    unfold lambda; field_simp [hp.ne',hβ.ne']
  have ht : 1 ≤ (2:ℝ)^m := one_le_pow₀ (by norm_num)
  calc _ < 4*lambda α*(2:ℝ)^m := by rw [pow_add]; norm_num; linarith
       _ ≤ 4*lambda α*((2:ℝ)^m)^2 := mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg (sub_nonneg.mpr ht) (show 0 ≤ (2:ℝ)^m by positivity)]) (by positivity)
       _ = (α/100)*(beta α*lambda α*(2:ℝ)^m)^2 := by nth_rewrite 1 [heq];ring
       _ < _ := mul_lt_of_lt_one_left (by positivity) (by linarith)

theorem stage_additive_errors_lt :
    exp (-110:ℝ)+4*exp (-100:ℝ)+exp (-103:ℝ) < (10:ℝ)^(-40:ℤ) := by
  have h₁ : exp (-110:ℝ) ≤ exp (-100:ℝ) := exp_le_exp.mpr (by norm_num)
  have h₂ : exp (-103:ℝ) ≤ exp (-100:ℝ) := exp_le_exp.mpr (by norm_num)
  have h₃ : 6*exp (-100:ℝ) < (10:ℝ)^(-40:ℤ) := by
    apply (log_lt_log_iff (by positivity) (by positivity)).1
    rw [log_mul (by norm_num) (exp_pos _).ne',log_exp,log_zpow]
    push_cast
    have h₆ := log_le_sub_one_of_pos (show (0:ℝ)<6 by norm_num)
    linarith [log_ten_le]
  linarith only [h₁,h₂,h₃]
end
end EulerBlowup
