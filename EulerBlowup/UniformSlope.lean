import EulerBlowup.Scales
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! # The positive constant in Step 6c of Proposition 6.1

The integer `n` is `j-1`. The strain estimate is an explicit premise of
the last implication. The constant and its positivity are proved here.
-/

namespace EulerBlowup

open Filter

/-- Substitution of the specified initial scales in `eq:annulus-clock-strain`.
At the threshold the two sides agree. Further compression can only increase
the right hand side. -/
theorem initial_scales_strain_lower {α J : ℝ} (hα₀ : 0 < α) (hα : α < 1/3)
    (n : ℕ) (hJ : 0 < J) (hthreshold : J ≤ Real.exp (-lambda α * ((2:ℝ)^n-1))) :
    Real.exp (beta α * lambda α * ((2:ℝ)^n-1)) /
        ((10:ℝ)^22 * lambda α * (2^(n+1)-1)) ^ (6+2*α) ≤
      initialR α n ^ (3+α) / (initialZ α n ^ 3 * J^10) := by
  let E := lambda α * ((2:ℝ)^n-1)
  let K := (10:ℝ)^22 * lambda α * (2^(n+1)-1)
  have hK : 0 < K := mul_pos (mul_pos (by norm_num) (lambda_pos α hα₀ hα))
    (sub_pos.mpr (one_lt_pow₀ (by norm_num) (Nat.succ_ne_zero n)))
  have hZ := initialZ_pos α n
  have hR := initialR_pos α hα₀ hα n
  apply le_trans _ (div_le_div_of_nonneg_left (Real.rpow_pos_of_pos hR _).le
    (by positivity : 0 < initialZ α n ^ 3 * J^10)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hJ.le hthreshold 10) (by positivity)))
  apply le_of_eq
  apply Real.log_injOn_pos (by positivity : 0 < Real.exp _ / K ^ (6+2*α))
    (Set.mem_Ioi.mpr (by positivity))
  change Real.log (Real.exp (beta α * lambda α * ((2:ℝ)^n-1)) / K ^ (6+2*α)) = _
  have hrlog : Real.log (initialR α n) = Real.log (initialZ α n) - 3 * E - 2 * Real.log K := by
    unfold initialR
    rw [Real.log_div (by positivity) (pow_ne_zero 2 hK.ne'),
      Real.log_mul hZ.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_pow]
    dsimp only [E, K]
    push_cast
    ring
  have hzlog : Real.log (initialZ α n) = -(15 * beta α / α) * E := by
    simp only [initialZ, Real.log_exp, E]; ring
  rw [Real.log_div (Real.exp_pos _).ne' (Real.rpow_pos_of_pos hK _).ne',
      Real.log_exp, Real.log_rpow hK,
      Real.log_div (Real.rpow_pos_of_pos hR _).ne' (by positivity),
      Real.log_rpow hR, Real.log_mul (pow_ne_zero 3 hZ.ne') (pow_ne_zero 10 (Real.exp_pos _).ne'),
      Real.log_pow, Real.log_pow, Real.log_exp, hrlog, hzlog]
  dsimp only [E]
  push_cast
  unfold beta
  field_simp [hα₀.ne']
  ring

noncomputable def stageCoefficient (α β₀ : ℝ) (n : ℕ) : ℝ :=
  (10 : ℝ) ^ (-14 : ℤ) * Real.exp (-β₀ * lambda α) *
    Real.exp ((beta α - 2 * β₀) * lambda α * ((2 : ℝ) ^ n - 1)) /
    ((10 : ℝ) ^ 22 * lambda α * (2 ^ (n + 1) - 1)) ^ (6 + 2 * α)

theorem stageCoefficient_pos {α : ℝ} (hα₀ : 0 < α) (hα : α < 1/3)
    (β₀ : ℝ) (n : ℕ) : 0 < stageCoefficient α β₀ n := by
  have hl := lambda_pos α hα₀ hα
  have hp : 0 < (2 : ℝ) ^ (n+1) - 1 :=
    sub_pos.mpr (one_lt_pow₀ (by norm_num) (Nat.succ_ne_zero n))
  unfold stageCoefficient
  positivity

/-- The sequence in the infimum tends to infinity whenever `β₀ < β/2`. -/
theorem stageCoefficient_tendsto {α β₀ : ℝ} (hα₀ : 0 < α) (hα : α < 1/3)
    (hβ₀ : β₀ < beta α / 2) : Tendsto (stageCoefficient α β₀) atTop atTop := by
  let d := (beta α - 2 * β₀) * lambda α / 2
  let K := (10 : ℝ) ^ 22 * lambda α
  let p := 6 + 2 * α
  let x : ℕ → ℝ := fun n => (2 : ℝ) ^ (n + 1) - 1
  have hl := lambda_pos α hα₀ hα
  have hd : 0 < d := div_pos (mul_pos (by linarith) hl) (by norm_num)
  have hK : 0 < K := mul_pos (by norm_num) hl
  have hx (n : ℕ) : 0 < x n :=
    sub_pos.mpr (one_lt_pow₀ (by norm_num) (Nat.succ_ne_zero n))
  have hxlim : Tendsto x atTop atTop := by
    have hpow : Tendsto (fun n : ℕ => (2 : ℝ) ^ n) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
    apply tendsto_atTop_mono (f := fun n : ℕ => (2 : ℝ) ^ n) _ hpow
    intro n
    dsimp [x]
    rw [pow_succ]
    linarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := n)]
  let A := (10 : ℝ) ^ (-14 : ℤ) * Real.exp (-β₀ * lambda α) * Real.exp (-d) / K ^ p
  have hA : 0 < A := by dsimp [A]; positivity
  have ht := (tendsto_exp_mul_div_rpow_atTop p d hd).comp hxlim
  apply (ht.const_mul_atTop hA).congr
  intro n
  change A * (Real.exp (d * x n) / x n ^ p) = stageCoefficient α β₀ n
  have he : (beta α - 2 * β₀) * lambda α * ((2 : ℝ) ^ n - 1) = -d + d * x n := by
    dsimp [d, x]
    rw [pow_succ]
    ring
  unfold stageCoefficient
  rw [he, Real.exp_add, Real.mul_rpow hK.le (hx n).le]
  dsimp only [A, K, p, x]
  ring

/-- The infimum used in the paper is an attained, strictly positive minimum. -/
theorem stageCoefficient_minimum {α β₀ : ℝ} (hα₀ : 0 < α) (hα : α < 1/3)
    (hβ₀ : β₀ < beta α / 2) :
    ∃ m : ℕ, 0 < stageCoefficient α β₀ m ∧
      ∀ n : ℕ, stageCoefficient α β₀ m ≤ stageCoefficient α β₀ n := by
  have ht := stageCoefficient_tendsto hα₀ hα hβ₀
  rw [← Nat.cofinite_eq_atTop] at ht
  obtain ⟨m, hm⟩ := ht.exists_forall_le
  exact ⟨m, stageCoefficient_pos hα₀ hα _ _, hm⟩

/-- The same positive constant works at every index and time. The premises
are the clock threshold, the lower bound in `eq:annulus-clock-strain`, and
the comparison of the logarithmic clock derivative with this axial strain. -/
theorem exists_uniform_clock_slope {α β₀ : ℝ} (hα₀ : 0 < α) (hα : α < 1/3)
    (hβpos : 0 < β₀) (hβ₀ : β₀ < beta α / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (J : ℝ → ℝ) (s W : ℝ),
      0 < J s → DifferentiableAt ℝ J s →
      -Real.log (J s) ≤ lambda α * ((2 : ℝ) ^ (n+1) - 1) →
      (10 : ℝ) ^ (-14 : ℤ) * Real.exp (beta α * lambda α * ((2 : ℝ) ^ n - 1)) /
        ((10 : ℝ) ^ 22 * lambda α * (2 ^ (n+1) - 1)) ^ (6 + 2 * α) ≤ -W →
      deriv J s / J s ≤ W / 2 →
      deriv (fun t => J t ^ β₀) s ≤ -(β₀ * C / 2) := by
  obtain ⟨m, hminpos, hmin⟩ := stageCoefficient_minimum hα₀ hα hβ₀
  refine ⟨stageCoefficient α β₀ m, hminpos, ?_⟩
  intro n J s W hJ hdiff hthreshold hstrain hrate
  let E := lambda α * ((2 : ℝ) ^ n - 1)
  let K := (10 : ℝ) ^ 22 * lambda α * (2 ^ (n+1) - 1)
  have hK : 0 < K := by
    have hl := lambda_pos α hα₀ hα
    have hp := one_lt_pow₀ (by norm_num : (1 : ℝ) < 2) (Nat.succ_ne_zero n)
    exact mul_pos (mul_pos (by norm_num) hl) (sub_pos.mpr hp)
  let B := (10 : ℝ) ^ (-14 : ℤ) * Real.exp (beta α * E) / K ^ (6 + 2 * α)
  have hB : 0 < B := by dsimp [B]; positivity
  have hBW : B ≤ -W := by simpa only [B, E, K, mul_assoc] using hstrain
  have hpow : Real.exp (-β₀ * lambda α * (2 ^ (n+1) - 1)) ≤ J s ^ β₀ := by
    rw [Real.rpow_def_of_pos hJ, Real.exp_le_exp]
    nlinarith only [mul_le_mul_of_nonneg_right hthreshold hβpos.le]
  have hfactor :
      stageCoefficient α β₀ n = Real.exp (-β₀ * lambda α * (2 ^ (n+1) - 1)) * B := by
    have he : Real.exp (-β₀ * lambda α) * Real.exp ((beta α - 2 * β₀) * E) =
        Real.exp (-β₀ * lambda α * (2 ^ (n+1) - 1)) * Real.exp (beta α * E) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      dsimp [E]
      rw [pow_succ]
      ring
    change (10 : ℝ) ^ (-14 : ℤ) * Real.exp (-β₀ * lambda α) *
        Real.exp ((beta α - 2 * β₀) * lambda α * (2 ^ n - 1)) / K ^ (6 + 2 * α) = _
    rw [mul_assoc (beta α - 2 * β₀), mul_assoc, he]
    dsimp only [B]
    ring
  have hprod : stageCoefficient α β₀ m ≤ J s ^ β₀ * -W := by
    apply (hmin n).trans
    rw [hfactor]
    exact mul_le_mul hpow hBW hB.le (Real.rpow_pos_of_pos hJ _).le
  have hrpow := (hdiff.hasDerivAt.rpow_const (p := β₀) (Or.inl hJ.ne')).deriv
  rw [hrpow, Real.rpow_sub_one hJ.ne' β₀]
  have hscaled := mul_le_mul_of_nonneg_left hrate
    (mul_nonneg hβpos.le (Real.rpow_pos_of_pos hJ β₀).le)
  calc
    _ = β₀ * J s ^ β₀ * (deriv J s / J s) := by ring
    _ ≤ β₀ * J s ^ β₀ * (W / 2) := hscaled
    _ = -(β₀ * (J s ^ β₀ * -W)) / 2 := by ring
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left hprod hβpos.le]

end EulerBlowup
