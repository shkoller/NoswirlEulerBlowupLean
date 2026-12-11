import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Initial vortex ring scales. The Lean index is `n = j - 1`. -/

namespace EulerBlowup

noncomputable section

def beta (α : ℝ) : ℝ := (1 - 3 * α) / 16

def lambda (α : ℝ) : ℝ := 400 / (α * beta α ^ 2)

/-- The axial label scale `Z_{j,0}`. -/
def initialZ (α : ℝ) (n : ℕ) : ℝ :=
  Real.exp (-(15 * beta α / α) * lambda α * ((2 : ℝ) ^ n - 1))

/-- The radial label scale `R_{j,0}`. -/
def initialR (α : ℝ) (n : ℕ) : ℝ :=
  initialZ α n * Real.exp (-(3 * lambda α) * ((2 : ℝ) ^ n - 1)) /
    ((10 : ℝ) ^ 22 * lambda α * ((2 : ℝ) ^ (n + 1) - 1)) ^ 2

theorem beta_pos (α : ℝ) (hα : α < 1 / 3) : 0 < beta α := by
  unfold beta
  linarith

theorem lambda_pos (α : ℝ) (hα_pos : 0 < α) (hα : α < 1 / 3) : 0 < lambda α := by
  have hβ := beta_pos α hα
  unfold lambda
  positivity

theorem initialZ_pos (α : ℝ) (n : ℕ) : 0 < initialZ α n :=
  Real.exp_pos _

theorem initialR_pos (α : ℝ) (hα_pos : 0 < α) (hα : α < 1 / 3) (n : ℕ) :
    0 < initialR α n := by
  have hZ := initialZ_pos α n
  have h_lambda := lambda_pos α hα_pos hα
  have hpow : 0 < (2 : ℝ) ^ (n + 1) - 1 :=
    sub_pos.mpr (one_lt_pow₀ (by norm_num) (Nat.succ_ne_zero n))
  unfold initialR
  positivity

@[simp] theorem initialZ_zero (α : ℝ) : initialZ α 0 = 1 := by
  simp [initialZ]

theorem initialZ_rpow (α : ℝ) (hα_pos : 0 < α) (n : ℕ) :
    initialZ α n ^ α = Real.exp (-(15 * beta α * lambda α) * ((2 : ℝ) ^ n - 1)) := by
  unfold initialZ
  rw [← Real.exp_mul]
  congr 1
  field_simp [ne_of_gt hα_pos]

theorem alpha_mul_beta_le (α : ℝ) : α * beta α ≤ 1 / 192 := by
  unfold beta
  nlinarith [sq_nonneg (6 * α - 1)]

theorem beta_mul_lambda_ge (α : ℝ) (hα_pos : 0 < α) (hα : α < 1 / 3) :
    76800 ≤ beta α * lambda α := by
  have hβ := beta_pos α hα
  have hprod : 0 < α * beta α := mul_pos hα_pos hβ
  have heq : beta α * lambda α = 400 / (α * beta α) := by
    unfold lambda
    field_simp [ne_of_gt hα_pos, ne_of_gt hβ]
  rw [heq, le_div_iff₀ hprod]
  linarith only [alpha_mul_beta_le α]

theorem log_initialZ_ratio (α : ℝ) (n : ℕ) :
    Real.log (initialZ α n / initialZ α (n + 1)) =
      (15 * beta α / α) * lambda α * (2 : ℝ) ^ n := by
  rw [Real.log_div (initialZ_pos α n).ne' (initialZ_pos α (n + 1)).ne']
  unfold initialZ
  rw [Real.log_exp, Real.log_exp, pow_succ]
  ring

theorem log_initialZ_ratio_succ (α : ℝ) (n : ℕ) :
    Real.log (initialZ α (n + 1) / initialZ α (n + 2)) =
      2 * Real.log (initialZ α n / initialZ α (n + 1)) := by
  rw [show n + 2 = (n + 1) + 1 by rfl, log_initialZ_ratio, log_initialZ_ratio, pow_succ]
  ring

/-- The stronger separation used in Section 2. -/
theorem two_mul_initialZ_succ_lt_quarter (α : ℝ) (hα_pos : 0 < α) (hα : α < 1 / 3)
    (n : ℕ) : 2 * initialZ α (n + 1) < initialZ α n / 4 := by
  have hcoef : 8 < (15 * beta α / α) * lambda α := by
    rw [div_mul_eq_mul_div, lt_div_iff₀ hα_pos]
    linarith only [beta_mul_lambda_ge α hα_pos hα, hα]
  have hpow : 1 ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
  have hgap : 8 < Real.log (initialZ α n / initialZ α (n + 1)) := by
    rw [log_initialZ_ratio]
    exact hcoef.trans_le (le_mul_of_one_le_right (by linarith only [hcoef]) hpow)
  have hratio : 0 < initialZ α n / initialZ α (n + 1) :=
    div_pos (initialZ_pos α n) (initialZ_pos α (n + 1))
  have hexp := Real.add_one_le_exp (Real.log (initialZ α n / initialZ α (n + 1)))
  rw [Real.exp_log hratio] at hexp
  have hratio_gt : 8 < initialZ α n / initialZ α (n + 1) := by
    linarith only [hgap, hexp]
  have hmul := (lt_div_iff₀ (initialZ_pos α (n + 1))).mp hratio_gt
  linarith only [hmul]

theorem two_mul_initialZ_succ_lt (α : ℝ) (hα_pos : 0 < α) (hα : α < 1 / 3) (n : ℕ) :
    2 * initialZ α (n + 1) < initialZ α n := by
  linarith only [two_mul_initialZ_succ_lt_quarter α hα_pos hα n, initialZ_pos α n]

theorem initialZ_rpow_at_threshold (α : ℝ) (hα_pos : 0 < α) (n : ℕ) (J : ℝ)
    (hJ : J = Real.exp (-lambda α * ((2 : ℝ) ^ n - 1))) :
    initialZ α n ^ α = J ^ (15 * beta α) := by
  rw [initialZ_rpow α hα_pos n, hJ, ← Real.exp_mul]
  congr 1
  ring

/-- The scaled radial-to-axial ratio at the prescribed clock value. -/
theorem initialR_ratio_at_threshold (α : ℝ) (n : ℕ) (J : ℝ)
    (hJ : J = Real.exp (-lambda α * ((2 : ℝ) ^ n - 1))) :
    (J⁻¹ * initialR α n) / (J ^ 2 * initialZ α n) =
      1 / ((10 : ℝ) ^ 22 * lambda α * ((2 : ℝ) ^ (n + 1) - 1)) ^ 2 := by
  have hJ_pos : 0 < J := by
    rw [hJ]
    exact Real.exp_pos _
  have hJ_cube : Real.exp (-(3 * lambda α) * ((2 : ℝ) ^ n - 1)) = J ^ 3 := by
    rw [hJ, ← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  unfold initialR
  rw [hJ_cube, ← mul_div_assoc, div_right_comm]
  congr 1
  field_simp [hJ_pos.ne', (initialZ_pos α n).ne']

end

end EulerBlowup
