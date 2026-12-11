import EulerBlowup.ExponentialMargin
import EulerBlowup.Datum

/-! Scale comparisons for the interior velocity from all coarser vortex rings. -/
namespace EulerBlowup
open Real
noncomputable section
local notation "P[" α "," n "]" => ((10:ℝ)^22*lambda α*((2:ℝ)^(n+1)-1))

theorem scale_one_le {α : ℝ} (hp : 0<α) (hα : α<1/3) (n : ℕ) : 1 ≤ P[α,n] := by
  have hl := lambda_pos α hp hα
  have hβ : beta α ≤ 1 := by unfold beta;linarith
  have hlambda := (beta_mul_lambda_ge α hp hα).trans (mul_le_of_le_one_left hl.le hβ)
  apply one_le_mul_of_one_le_of_one_le (by linarith only [hlambda])
  rw [pow_succ];linarith [one_le_pow₀ (n:=n) (by norm_num : (1:ℝ) ≤ 2)]

theorem log_initialR_eq {α : ℝ} (hp : 0<α) (hα : α<1/3) (n : ℕ) :
    log (initialR α n) = -(15*beta α/α+3)*lambda α*((2:ℝ)^n-1) - 2*log P[α,n] := by
  have hP := zero_lt_one.trans_le (scale_one_le hp hα n)
  unfold initialR initialZ
  rw [log_div (by positivity) (pow_ne_zero 2 hP.ne'),log_mul (exp_pos _).ne' (exp_pos _).ne',log_exp,log_exp,log_pow]
  push_cast;ring

theorem interior_coarse_scale_eq {α : ℝ} (hp : 0<α) (hα : α<1/3) (n : ℕ) :
    initialR α n^(α-1)*exp (-2*(1-3*beta α)*lambda α*((2:ℝ)^n-1)) =
      P[α,n]^(2*(1-α))*exp ((15*beta α/α+7*beta α)*lambda α*((2:ℝ)^n-1)) := by
  have hr := initialR_pos α hp hα n
  have hP := zero_lt_one.trans_le (scale_one_le hp hα n)
  apply log_injOn_pos (mul_pos (rpow_pos_of_pos hr _) (exp_pos _)) (mul_pos (rpow_pos_of_pos hP _) (exp_pos _))
  rw [log_mul (rpow_pos_of_pos hr _).ne' (exp_pos _).ne',log_mul (rpow_pos_of_pos hP _).ne' (exp_pos _).ne',
    log_exp,log_exp,log_rpow hr,log_rpow hP,log_initialR_eq hp hα]
  unfold beta
  field_simp [hp.ne'];ring

theorem interior_coarse_scale_monotone {α : ℝ} (hp : 0<α) (hα : α<1/3) :
    Monotone (fun n : ℕ => initialR α n^(α-1)*exp (-2*(1-3*beta α)*lambda α*((2:ℝ)^n-1))) := by
  intro i j hij
  simp only [interior_coarse_scale_eq hp hα]
  have hβ := beta_pos α hα
  have hlambda := lambda_pos α hp hα
  apply mul_le_mul _ _ (exp_pos _).le (rpow_nonneg (zero_le_one.trans (scale_one_le hp hα j)) _)
  · apply rpow_le_rpow (zero_le_one.trans (scale_one_le hp hα i)) _ (by linarith)
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right (pow_le_pow_right₀ (by norm_num) (Nat.add_le_add_right hij 1)) _) (by positivity)
  · exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_right (pow_le_pow_right₀ (by norm_num) hij) _) (by positivity))

/-- Step 3b, equation (interior-coefficient). The index n is the index in
Lean of the immediately coarser vortex ring; the observation ring is n+1. -/
theorem stage_interior_coefficient {α t : ℝ} (hp : 0<α) (hα : α<1/3) (n : ℕ)
    (ht : 0≤t) (hcap : t ≤ 2*((10:ℝ)^22*lambda α)^8) :
    528*t*5*(4000*sqrt (lambda α*((2:ℝ)^(n+2)-1))) *
      (initialR α n^(α-1)*exp (-2*(1-3*beta α)*lambda α*((2:ℝ)^n-1))*initialZ α (n+1)) *
      (1+8*log (1/initialR α (n+1))) < exp (-103:ℝ) := by
  let A := 15*beta α/α
  let L := lambda α
  let v := (2:ℝ)^n
  let b := (A-7*beta α)*L*v
  let P := P[α,n]
  let P' := P[α,(n+1)]
  have hL : 0<L := lambda_pos α hp hα
  have hβ := beta_pos α hα
  have hv : 1≤v := one_le_pow₀ (by norm_num)
  have hA : 45*beta α ≤ A := by apply (le_div_iff₀ hp).mpr; nlinarith [mul_nonneg hβ.le (show 0≤1/3-α by linarith)]
  have ht₀ : 0≤v := zero_le_one.trans hv
  have hb₁ : beta α*L*v ≤ b := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith : beta α ≤ A-7*beta α) hL.le) ht₀
  have hb : 76800 ≤ b := ((beta_mul_lambda_ge α hp hα).trans (le_mul_of_one_le_right (mul_nonneg hβ.le hL.le) hv)).trans hb₁
  have hbpos : 0<b := by linarith
  have hb2 : 1≤b := by linarith
  have ht2 : (2:ℝ)^(n+2)=4*v := by dsimp [v];rw [pow_add];ring
  have hscale : L*((2:ℝ)^(n+2)-1) ≤ b^2 := (stage_polynomial_scale_lt hp hα n).le.trans
    (pow_le_pow_left₀ (mul_nonneg (mul_nonneg hβ.le hL.le) ht₀) hb₁ 2)
  have hLv : L*v ≤ L*((2:ℝ)^(n+2)-1) := by rw [ht2];apply mul_le_mul_of_nonneg_left _ hL.le;linarith
  have hLsmall : L ≤ b^2 := ((le_mul_of_one_le_right hL.le hv).trans hLv).trans hscale
  have hbigA : A*(L*v) ≤ 2*b := by
    have H := mul_nonneg (show 0≤A-14*beta α by linarith) (mul_nonneg hL.le ht₀)
    dsimp only [b]; nlinarith only [H]
  have hPlo : 1≤P := scale_one_le hp hα n
  have hPlo' : 1≤P' := scale_one_le hp hα (n+1)
  have hPP : P ≤ P' := mul_le_mul_of_nonneg_left (sub_le_sub_right (pow_le_pow_right₀ (by norm_num) (Nat.le_succ _)) _) (by positivity [hL] : 0≤(10:ℝ)^22*lambda α)
  have hPu : P' ≤ (10:ℝ)^22*b^2 := by dsimp only [P'];rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hscale (by norm_num)
  have hPb : P^(2*(1-α)) ≤ ((10:ℝ)^22*b^2)^2 := by
    have h := rpow_le_rpow_of_exponent_le hPlo (by linarith : 2*(1-α) ≤ (2:ℝ))
    rw [Real.rpow_two] at h
    exact h.trans (pow_le_pow_left₀ (zero_le_one.trans hPlo) (hPP.trans hPu) 2)
  have hq : initialR α n^(α-1)*exp (-2*(1-3*beta α)*L*(v-1))*initialZ α (n+1)
      ≤ ((10:ℝ)^22*b^2)^2*exp (-b) := by
    dsimp only [L,v]
    rw [interior_coarse_scale_eq hp hα,initialZ, pow_succ (2:ℝ) n,mul_assoc, ←exp_add]
    apply mul_le_mul hPb (exp_le_exp.mpr ?_) (exp_pos _).le (sq_nonneg _)
    change (A+7*beta α)*L*(v-1) + -A*L*(v*2-1) ≤ -b
    dsimp [b]; nlinarith only [mul_nonneg hβ.le hL.le]
  have hlogP : log P' ≤ 22*9+2*b := by
    have H := log_le_log (zero_lt_one.trans_le hPlo') hPu
    rw [log_mul (by norm_num) (pow_ne_zero 2 hbpos.ne'),log_pow,log_pow] at H
    push_cast at H
    linarith only [H,log_le_sub_one_of_pos (by norm_num: (0:ℝ)<10),log_le_sub_one_of_pos hbpos]
  have hlogR : 1 + 8*log (1/initialR α (n+1)) ≤ 100*b^2 := by
    rw [one_div, log_inv, log_initialR_eq hp hα (n+1),pow_succ]
    change 1+8*(-(-(A+3)*L*(v*2-1)-2*log P')) ≤ 100*b^2
    have hLv' := hLv.trans hscale
    have haL : 0 ≤ (A+3)*L := by positivity [show 0≤A by linarith]
    nlinarith only [hlogP,hbigA,hLv',haL, mul_nonneg (show 0≤b-1000 by linarith) (show 0≤b-1 by linarith),hb]
  have htime : t ≤ 2*((10:ℝ)^22*b^2)^8 := hcap.trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity [lambda_pos α hp hα]) (mul_le_mul_of_nonneg_left hLsmall (by norm_num : (0:ℝ)≤10^22)) 8) (by norm_num))
  have hsqrt : sqrt (L*((2:ℝ)^(n+2)-1)) ≤ b := (sqrt_le_iff.mpr ⟨hbpos.le,hscale⟩)
  have hctrl := mul_le_mul htime (mul_le_mul hsqrt hq (by positivity [initialR_pos α hp hα n,initialZ_pos α (n+1)]) hbpos.le)
    (by positivity [initialR_pos α hp hα n, initialZ_pos α (n+1)]) (by positivity)
  let H := 528*t*5*(4000*sqrt (L*((2:ℝ)^(n+2)-1)))*(initialR α n^(α-1)*exp (-2*(1-3*beta α)*L*(v-1))*initialZ α (n+1))
  have hH : H ≤ (528*5*4000)*(2*((10:ℝ)^22*b^2)^8)*(b*(((10:ℝ)^22*b^2)^2*exp (-b))) := by
    dsimp only [H]; nlinarith only [hctrl]
  have hH₀ : 0≤H := by dsimp [H];positivity [initialR_pos α hp hα n,initialZ_pos α (n+1)]
  have htotal := (mul_le_mul_of_nonneg_left hlogR hH₀).trans (mul_le_mul_of_nonneg_right hH (by positivity : 0≤100*b^2))
  have hnum : (528*5*4000)*(2*((10:ℝ)^22*b^2)^8)*(b*(((10:ℝ)^22*b^2)^2*exp (-b)))*(100*b^2)
      ≤ (10:ℝ)^1100*b^150*exp (-b/3) := by
    have c : (528*5*4000*2*100:ℝ)*(10^22)^10 ≤ 10^1100 := by
      calc _ ≤ 10^10*(10^22)^10 := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
           _ = (10:ℝ)^230 := by rw [←pow_mul,←pow_add]
           _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by norm_num)
    calc _ = ((528*5*4000*2*100:ℝ)*(10^22)^10)*b^23*exp (-b) := by ring
         _ ≤ _ := mul_le_mul (mul_le_mul c (pow_le_pow_right₀ hb2 (by norm_num : 23≤150)) (by positivity) (by positivity)) (exp_le_exp.mpr (by linarith)) (exp_pos _).le (by positivity)
  exact (htotal.trans hnum).trans_lt ((exponential_error_absorption hb).1.trans (exp_lt_exp.mpr (by norm_num)))

end
end EulerBlowup
