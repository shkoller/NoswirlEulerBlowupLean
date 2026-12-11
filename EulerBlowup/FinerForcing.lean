import EulerBlowup.FinerVelocity
import EulerBlowup.InteriorScales

/-! A single bound on the finer velocity after multiplication by the
largest scale factor used in the axial flow and pair-energy equations. -/
namespace EulerBlowup
open Real
noncomputable section
local notation "P[" α "," n "]" => ((10:ℝ)^22*lambda α*((2:ℝ)^(n+1)-1))

/-- The inverse radial scale in the normalized pair variation. -/
theorem finer_pair_inverse_scale {α : ℝ} (hp : 0<α) (hα : α<1/3) (n : ℕ) :
    initialR α n^(-(4/3:ℝ))*initialZ α n^(1/3:ℝ) =
      (P[α,n])^(8/3:ℝ)*exp ((4+15*beta α/α)*lambda α*((2:ℝ)^n-1)) := by
  have hR := initialR_pos α hp hα n
  have hZ := initialZ_pos α n
  have hP := zero_lt_one.trans_le (scale_one_le hp hα n)
  apply log_injOn_pos (mul_pos (rpow_pos_of_pos hR _) (rpow_pos_of_pos hZ _)) (mul_pos (rpow_pos_of_pos hP _) (exp_pos _))
  rw [log_mul (rpow_pos_of_pos hR _).ne' (rpow_pos_of_pos hZ _).ne',
    log_mul (rpow_pos_of_pos hP _).ne' (exp_pos _).ne',log_exp,log_rpow hR,log_rpow hZ,log_rpow hP,
    log_initialR_eq hp hα,initialZ,log_exp]
  ring

theorem finer_scaled_velocity_margin {α : ℝ} (hp : 0<α) (hα : α<1/3) (n : ℕ) :
    let E := lambda α*((2:ℝ)^n-1)
    let A := 15*beta α/α
    let B := 50*(P[α,(n+1)])^(2/3-2*α)*exp (-(A+2-7*beta α)*lambda α*((2:ℝ)^(n+1)-1))
    (2*((10:ℝ)^22*lambda α)^8)*(10^4*P[α,n]^3*exp ((A+4)*E))*B < exp (-110:ℝ) := by
  let q := (2:ℝ)^n
  let L := lambda α
  let A := 15*beta α/α
  let b := 31*beta α*L*q
  let P := P[α,n]
  let P' := P[α,(n+1)]
  have hL : 0<L := lambda_pos α hp hα
  have hβ := beta_pos α hα
  have hA : 45*beta α ≤ A := by
    apply (le_div_iff₀ hp).mpr;nlinarith only [mul_nonneg hβ.le (show 0≤1/3-α by linarith)]
  have hβ' : beta α≤1/16 := by unfold beta;linarith
  have hq : 1≤q := one_le_pow₀ (by norm_num)
  have hq₀ := zero_le_one.trans hq
  have hb' : beta α*L*q ≤ b := by
    dsimp only [b];nlinarith only [mul_nonneg (mul_nonneg hβ.le hL.le) hq₀]
  have hb : 76800≤b := ((beta_mul_lambda_ge α hp hα).trans (le_mul_of_one_le_right (mul_nonneg hβ.le hL.le) hq)).trans hb'
  have hP : 1≤P := scale_one_le hp hα n
  have hP' : 1≤P' := scale_one_le hp hα (n+1)
  have h0 : (10:ℝ)^22*L≤P := by
    apply le_mul_of_one_le_right (by positivity);rw [pow_succ];linarith only [hq,(show (2:ℝ)^n=q from rfl)]
  have hPP : P≤P' := mul_le_mul_of_nonneg_left
    (sub_le_sub_right (pow_le_pow_right₀ (by norm_num) (Nat.le_succ _)) _) (by positivity [hL])
  have hPu : P' ≤ (10:ℝ)^22*b^2 := by
    dsimp only [P'];rw [mul_assoc];apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact (stage_polynomial_scale_lt hp hα n).le.trans (pow_le_pow_left₀ (by positivity : 0≤beta α*L*q) hb' 2)
  have he : (A+4)*L*(q-1)-(A+2-7*beta α)*L*(2*q-1) ≤ -b := by
    dsimp only [b]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hA) (mul_nonneg hL.le hq₀),
      mul_nonneg hβ.le hL.le,hL.le]
  have ha : P'^(2/3-2*α) ≤ P' := (rpow_le_rpow_of_exponent_le hP' (by linarith : 2/3-2*α≤1)).trans_eq (rpow_one _)
  have hpoly : ((10:ℝ)^22*L)^8*P^3*P'^(2/3-2*α) ≤ ((10:ℝ)^22*b^2)^12 := by
    have h8 := pow_le_pow_left₀ (by positivity : 0≤(10:ℝ)^22*L) (h0.trans hPP) 8
    have h3 := pow_le_pow_left₀ (zero_le_one.trans hP) hPP 3
    apply (mul_le_mul (mul_le_mul h8 h3 (pow_nonneg (zero_le_one.trans hP) _) (pow_nonneg (zero_le_one.trans hP') _))
      ha (rpow_nonneg (zero_le_one.trans hP') _) (by positivity [zero_le_one.trans hP'])).trans
    simpa only [←pow_add,←pow_succ] using pow_le_pow_left₀ (zero_le_one.trans hP') hPu 12
  have hnet : (10:ℝ)^6*((10:ℝ)^22*b^2)^12 ≤ (10:ℝ)^1100*b^150 := by
    rw [mul_pow,←mul_assoc,←pow_mul,←pow_mul,←pow_add]
    apply mul_le_mul (pow_le_pow_right₀ (by norm_num) (by norm_num)) (pow_le_pow_right₀ (by linarith : 1≤b) (by norm_num))
      (by positivity [show 0≤b by linarith]) (by positivity)
  dsimp only
  change 2*((10:ℝ)^22*L)^8*(10^4*P^3*exp ((A+4)*(L*(q-1))))*
    (50*P'^(2/3-2*α)*exp (-(A+2-7*beta α)*L*((2:ℝ)^(n+1)-1))) < _
  rw [pow_succ (2:ℝ) n]
  change _*(_*exp (-(A+2-7*beta α)*L*(q*2-1))) < _
  calc _ = 10^6*(((10:ℝ)^22*L)^8*P^3*P'^(2/3-2*α))*exp ((A+4)*L*(q-1)-(A+2-7*beta α)*L*(2*q-1)) := by
            rw [show (A+4)*L*(q-1)-(A+2-7*beta α)*L*(2*q-1) = (A+4)*(L*(q-1)) + (-(A+2-7*beta α)*L*(q*2-1)) by ring, exp_add]; ring
       _ ≤ _ := mul_le_mul ((mul_le_mul_of_nonneg_left hpoly (by norm_num : (0:ℝ)≤10^6)).trans hnet)
         (exp_le_exp.mpr (by linarith only [he,show 0≤b by linarith] : _≤ -b/3)) (exp_pos _).le (by positivity [show 0≤b by linarith])
       _ < exp (-21000) := (exponential_error_absorption hb).1
       _ < exp (-110) := exp_lt_exp.mpr (by norm_num)

/-- The same finer velocity majorant is small in the units of either
normalized particle coordinate, including at the maximal permitted clock. -/
theorem finer_flow_velocity_margin {α J : ℝ} (hp : 0<α) (hα : α<1/3) (n : ℕ)
    (hJ : 0<J) (hclock : -log J ≤ lambda α*((2:ℝ)^n-1)+1) :
    let A := 15*beta α/α
    let B := 50*(P[α,(n+1)])^(2/3-2*α)*exp (-(A+2-7*beta α)*lambda α*((2:ℝ)^(n+1)-1))
    let T := 2*((10:ℝ)^22*lambda α)^8
    T*B < exp (-110:ℝ)*initialR α n ∧ T*B/J^2 < exp (-110:ℝ)*initialZ α n := by
  let E := lambda α*((2:ℝ)^n-1)
  let A := 15*beta α/α
  let P := P[α,n]
  let B := 50*(P[α,(n+1)])^(2/3-2*α)*exp (-(A+2-7*beta α)*lambda α*((2:ℝ)^(n+1)-1))
  let T := 2*((10:ℝ)^22*lambda α)^8
  let F := 10^4*P^3*exp ((A+4)*E)
  have hE : 0≤E := mul_nonneg (lambda_pos α hp hα).le (sub_nonneg.mpr (one_le_pow₀ (by norm_num)))
  have hP : 1≤P := scale_one_le hp hα n
  have hP' : 0<P := zero_lt_one.trans_le hP
  have hT : 0≤T := by dsimp [T];positivity
  have hB : 0≤B := by dsimp [B];positivity [zero_le_one.trans (scale_one_le hp hα (n+1))]
  have h := finer_scaled_velocity_margin hp hα n
  change T*F*B < exp (-110) at h
  have hZ : initialZ α n=exp (-A*E) := by unfold initialZ;congr 1;dsimp [A,E];ring
  have hR : initialR α n=exp (-(A+3)*E)/P^2 := by
    unfold initialR
    rw [hZ,←exp_add]
    dsimp only [P];congr 2;dsimp only [E];ring
  have hr : 1≤F*initialR α n := by
    rw [hR]
    have em : exp ((A+4)*E)*exp (-(A+3)*E)=exp E := by rw [←exp_add];congr 1;ring
    have eq : F*(exp (-(A+3)*E)/P^2) = 10^4*P*exp E := by
      dsimp only [F]
      rw [←em,mul_div_assoc',div_eq_iff (pow_ne_zero 2 hP'.ne')]
      ring
    rw [eq]
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) hP) (one_le_exp hE)
  have he2 : exp (2:ℝ) ≤ (10:ℝ)^4 := by
    rw [show (2:ℝ)=1+1 by norm_num,exp_add]
    nlinarith only [mul_le_mul Real.exp_one_lt_three.le Real.exp_one_lt_three.le (exp_pos _).le (by norm_num : (0:ℝ)≤3)]
  have hji : J⁻¹^2≤exp (2*(E+1)) := by
    rw [←exp_log (pow_pos (inv_pos.mpr hJ) 2),log_pow,log_inv]
    apply exp_le_exp.mpr
    change -log J ≤ E+1 at hclock
    norm_num;linarith
  have hz : J⁻¹^2≤F*initialZ α n := by
    rw [hZ];dsimp only [F]
    have he : exp (2*(E+1)) ≤ exp 2 * exp (4*E) := by rw [←exp_add];apply exp_le_exp.mpr;linarith
    apply (hji.trans he).trans
    rw [mul_assoc (10^4*P^3),←exp_add ((A+4)*E) (-A*E),show (A+4)*E+-A*E=4*E by ring]
    exact mul_le_mul_of_nonneg_right (he2.trans (le_mul_of_one_le_right (by norm_num) (one_le_pow₀ hP))) (exp_pos _).le
  change T*B < _ ∧ T*B/J^2 < _
  constructor
  · nlinarith only [mul_lt_mul_of_pos_right h (initialR_pos α hp hα n),
      mul_le_mul_of_nonneg_left hr (mul_nonneg hT hB)]
  · rw [div_eq_mul_inv,←inv_pow]
    nlinarith only [mul_lt_mul_of_pos_right h (initialZ_pos α n),
      mul_le_mul_of_nonneg_left hz (mul_nonneg hT hB)]

end
end EulerBlowup
