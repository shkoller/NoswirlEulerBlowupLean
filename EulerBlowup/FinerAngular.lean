import EulerBlowup.FinerVelocity
import EulerBlowup.InverseRadius
import EulerBlowup.AngularTransport
import EulerBlowup.ExponentialMargin

/-! The angular multiplier and the contribution of the finer vortex rings in Step 5b. -/
namespace EulerBlowup
open Set MeasureTheory Filter Real
noncomputable section
local notation "Plane" => ℝ × ℝ
local notation "P[" α "," n "]" => ((10:ℝ)^22*lambda α*((2:ℝ)^(n+1)-1))

/-- The angular derivative of any velocity has coefficient at most
13 divided by the distance to the origin. -/
theorem angular_velocity_bound (x : Plane) (hz : 0 < x.2) (v : Space) :
    |angularMultiplier (x.1/x.2)*((x.2*v 0-x.1*v 2)/x.2^2)| ≤
      13*‖v‖*(meridionalRadius x)⁻¹ := by
  let b := meridionalRadius x
  have hb : 0 < b := meridionalRadius_pos (fun h => hz.ne' (by simp [h]))
  have hb2 : b^2 = x.1^2+x.2^2 := meridionalRadius_sq x
  have hv : ‖v‖^2 = v 0^2+v 1^2+v 2^2 := by simp [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three]
  have cross : |x.2*v 0-x.1*v 2| ≤ b*‖v‖ := by
    apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
    rw [sq_abs,mul_pow,hb2,hv]
    nlinarith only [sq_nonneg (x.1*v 0+x.2*v 2),sq_nonneg (x.1*v 1),sq_nonneg (x.2*v 1)]
  let a := x.1/x.2
  have hM : 0 ≤ angularMultiplier a := mul_nonneg (by norm_num) (le_max_left ..)
  have hMr : angularMultiplier a*b^2 ≤ 13*x.2^2 := by
    by_cases h : 0 ≤ (a-2)*(4-a)
    · have ha : a≤4 := by nlinarith [sq_nonneg (a-4)]
      have hl : 2≤a := by nlinarith [sq_nonneg (a-2)]
      have h₁ : angularMultiplier a ≤ 3/4 := by unfold angularMultiplier;rw [max_eq_right h];nlinarith [sq_nonneg (a-3)]
      have h₂ : x.1 ≤ 4*x.2 := (div_le_iff₀ hz).mp ha
      have h₃ : 2*x.2 ≤ x.1 := (le_div_iff₀ hz).mp hl
      have h₄ : b^2 ≤ 17*x.2^2 := by rw [hb2];nlinarith [mul_nonneg (sub_nonneg.mpr h₂) (show 0≤4*x.2+x.1 by linarith)]
      nlinarith only [mul_le_mul h₁ h₄ (sq_nonneg _) (by norm_num : (0:ℝ)≤3/4),sq_nonneg x.2]
    · simp only [angularMultiplier,max_eq_left (le_of_not_ge h),mul_zero,zero_mul]
      positivity
  rw [abs_mul,abs_of_nonneg hM,abs_div,abs_of_nonneg (sq_nonneg x.2)]
  apply (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right cross (sq_nonneg _)) hM).trans
  change angularMultiplier a*(b*‖v‖/x.2^2) ≤ 13*‖v‖*b⁻¹
  rw [← div_eq_mul_inv,le_div_iff₀ hb]
  have h := mul_le_mul_of_nonneg_right hMr (norm_nonneg v)
  calc _ = (angularMultiplier a*b^2*‖v‖)/x.2^2 := by ring
       _ ≤ _ := (div_le_iff₀ (sq_pos_of_pos hz)).mpr (h.trans_eq (by ring))

/-- The bound used to normalize the angular integral, with the explicit
mass of the initial vortex ring and the transported volume identity. -/
theorem angular_inverseRadius_normalized {α : ℝ} (χ : RingCutoff) (hp : 0<α) (hα : α<1/3)
    (n : ℕ) {φ : Plane → Plane} (hc : Continuous φ)
    (hd : ∀ y ∈ upperRing α χ n, DifferentiableAt ℝ φ y) (hi : InjOn φ (upperRing α χ n))
    (hpos : ∀ y ∈ upperRing α χ n, 0 < (φ y).1 ∧ 0 < (φ y).2)
    (hj : ∀ y ∈ upperRing α χ n, (φ y).1*LinearMap.det (fderiv ℝ φ y).toLinearMap = y.1) :
    let μ := ringMeasure α χ n
    (∫ y, (meridionalRadius (φ y))⁻¹ ∂μ) / μ.real univ ≤
      6*(initialR α n^2*initialZ α n)^(-(1/3:ℝ)) := by
  let μ := ringMeasure α χ n
  let R := initialR α n
  let Z := initialZ α n
  let m := μ.real univ
  have hr : 0<R := initialR_pos α hp hα n
  have hz : 0<Z := initialZ_pos α n
  have hm : R^(1+α)*Z/16 ≤ m := ringMeasure_mass_lower α χ n hp hα
  have hm₀ : 0<m := lt_of_lt_of_le (by positivity) hm
  have hv := ring_inverseRadius_bound χ hp hα n hc hd hi hpos hj (Real.rpow_pos_of_pos hr (α-1))
    (fun y hy => (div_le_iff₀ hy.1).mpr ((ringSourceDensity_eq_neg_initialVorticity hp hα hy) ▸ ringSourceDensity_le_specific χ hp hα hy))
  have hq : R^(α-1)/m ≤ 16/(R^2*Z) := by
    rw [div_le_div_iff₀ hm₀ (by positivity)]
    have he : R^(α-1)*(R^2*Z) = R^(1+α)*Z := by
      rw [← mul_assoc,← Real.rpow_two,← Real.rpow_add hr]; congr 2;ring
    linarith only [hm,he]
  have hb := Real.rpow_le_rpow (div_nonneg (Real.rpow_nonneg hr.le _) hm₀.le) hq (by norm_num : 0≤(1/3:ℝ))
  have h₁ : (16:ℝ)^(1/3:ℝ) ≤ 4 := by
    have hh := Real.rpow_le_rpow (by norm_num : (0:ℝ)≤16) (show (16:ℝ)≤4^3 by norm_num) (by norm_num : 0≤(1/3:ℝ))
    rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ)≤4)] at hh;norm_num at hh;exact hh
  change (∫ y, (meridionalRadius (φ y))⁻¹ ∂μ)/m ≤ _
  apply (div_le_div_of_nonneg_right hv hm₀.le).trans
  calc _ = (3/2)*(R^(α-1)/m)^(1/3:ℝ) := by
          rw [Real.div_rpow (Real.rpow_nonneg hr.le _) hm₀.le]
          change (3/2:ℝ)*(R^(α-1))^(1/3:ℝ)*m^(2/3:ℝ)/m = _
          have hsplit : m^(2/3:ℝ)*m^(1/3:ℝ)=m := by rw [←Real.rpow_add hm₀];norm_num
          field_simp [hm₀.ne',(Real.rpow_pos_of_pos hm₀ (1/3:ℝ)).ne']
          exact hsplit
       _ ≤ _ := (mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ)≤3/2)).trans (by
          rw [Real.div_rpow (by norm_num) (by positivity),Real.rpow_neg (by positivity : 0 ≤ initialR α n^2*initialZ α n),←div_eq_mul_inv]
          calc _ = ((3/2)*(16:ℝ)^(1/3:ℝ))/(R^2*Z)^(1/3:ℝ) := by ring
               _ ≤ _ := div_le_div_of_nonneg_right (by linarith only [h₁]) (by positivity))


theorem finer_angular_scale {α : ℝ} (hp : 0<α) (hα : α<1/3) (n : ℕ) :
    (initialR α n^2*initialZ α n)^(-(1/3:ℝ)) =
      (P[α,n])^(4/3:ℝ)*exp ((2+15*beta α/α)*lambda α*((2:ℝ)^n-1)) := by
  have hL := lambda_pos α hp hα
  have hr := initialR_pos α hp hα n
  have hz := initialZ_pos α n
  have hP : 0 < P[α,n] := mul_pos (by positivity) (sub_pos.mpr (one_lt_pow₀ (by norm_num) (Nat.succ_ne_zero n)))
  apply log_injOn_pos (Real.rpow_pos_of_pos (mul_pos (sq_pos_of_pos hr) hz) _) (mul_pos (Real.rpow_pos_of_pos hP _) (exp_pos _))
  have hlog : log (initialR α n) = log (initialZ α n)-3*lambda α*((2:ℝ)^n-1)-2*log (P[α,n]) := by
    unfold initialR
    rw [log_div (by positivity) (pow_ne_zero 2 hP.ne'),log_mul hz.ne' (exp_pos _).ne',log_exp,log_pow]
    push_cast; ring
  rw [log_rpow (by positivity),log_mul (pow_ne_zero 2 hr.ne') hz.ne',log_pow,hlog,
    log_mul (Real.rpow_pos_of_pos hP _).ne' (exp_pos _).ne',log_exp,log_rpow hP,initialZ,log_exp]
  push_cast;ring

/-- The exponential factor from the first finer vortex ring absorbs the
time cap, the normalizing mass and all powers of the two adjacent scales. -/
theorem finer_angular_trial_bound {α : ℝ} (hp : 0<α) (hα : α<1/3) (n : ℕ) :
    (2*((10:ℝ)^22*lambda α)^8) * (13*6*(initialR α n^2*initialZ α n)^(-(1/3:ℝ))) *
      (50*(P[α,(n+1)])^(2/3-2*α)*exp (-(15*beta α/α+2-7*beta α)*lambda α*((2:ℝ)^(n+1)-1))) <
        exp (-100:ℝ) := by
  let A := 15*beta α/α
  let L := lambda α
  let t := (2:ℝ)^n
  let b := (A+1)*L*t
  let P := P[α,n]
  let P' := P[α,(n+1)]
  have hL : 0<L := lambda_pos α hp hα
  have hβ := beta_pos α hα
  have hβ' : beta α ≤ 1/16 := by unfold beta;linarith
  have hA : 0 ≤ A := by dsimp [A];positivity
  have ht : 1 ≤ t := one_le_pow₀ (by norm_num)
  have hL' : 76800 ≤ L := (beta_mul_lambda_ge α hp hα).trans (by dsimp only [L];nlinarith only [mul_nonneg hL.le (show 0 ≤ 1-beta α by linarith)])
  have hscale : beta α*L*t ≤ b := by
    dsimp only [b];exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hL.le) (zero_le_one.trans ht)
  have hb : 76800 ≤ b := ((beta_mul_lambda_ge α hp hα).trans (le_mul_of_one_le_right (mul_nonneg hβ.le hL.le) ht)).trans hscale
  have hbt : 1 ≤ b := by linarith
  have hPlo : (10:ℝ)^22*L ≤ P := by
    dsimp [P,L];apply le_mul_of_one_le_right (by positivity [lambda_pos α hp hα]);rw [pow_succ];linarith [ht]
  have hPP : P ≤ P' := by
    dsimp only [P,P'];apply mul_le_mul_of_nonneg_left _ (by positivity [lambda_pos α hp hα])
    exact sub_le_sub_right (pow_le_pow_right₀ (by norm_num) (Nat.le_succ _)) _
  have hP' : 1 ≤ P' := (show 1 ≤ (10:ℝ)^22*L by linarith only [hL']).trans (hPlo.trans hPP)
  have hPu : P' ≤ (10:ℝ)^22*b^2 := by
    dsimp only [P'];rw [mul_assoc];apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact (stage_polynomial_scale_lt hp hα n).le.trans (pow_le_pow_left₀ (by positivity [hβ,hL,zero_le_one.trans ht]) hscale 2)
  have he : (2+A)*L*(t-1) + -(A+2-7*beta α)*L*(2*t-1) ≤ -b/3 := by
    dsimp only [b]
    have ha' := mul_nonneg (mul_nonneg (show 0≤1-14*beta α by linarith) hL.le) (zero_le_one.trans ht)
    have hb' := mul_nonneg (mul_nonneg (show 0≤1+A by linarith) hL.le) (zero_le_one.trans ht)
    nlinarith only [ha',hb',mul_nonneg hβ.le hL.le]
  have hpow : ((10:ℝ)^22*L)^8*P^(4/3:ℝ)*(P')^(2/3-2*α) ≤ (P')^10 := by
    have h₁ := pow_le_pow_left₀ (by positivity : 0 ≤ (10:ℝ)^22*L) (hPlo.trans hPP) 8
    have h₂ := Real.rpow_le_rpow (le_trans (by positivity : 0≤(10:ℝ)^22*L) hPlo) hPP (by norm_num : 0 ≤ (4/3:ℝ))
    have h₃ := Real.rpow_le_rpow_of_exponent_le hP' (show 2/3-2*α ≤ (2/3:ℝ) by linarith)
    have hPn : 0 ≤ P := (show 0≤(10:ℝ)^22*L by positivity).trans hPlo
    have hPn' : 0≤P' := zero_le_one.trans hP'
    apply (mul_le_mul (mul_le_mul h₁ h₂ (by positivity [hPlo]) (by positivity)) h₃ (by positivity [hP']) (by positivity [hP'])).trans_eq
    rw [mul_assoc,←Real.rpow_add (zero_lt_one.trans_le hP')]
    norm_num;ring
  have hpol : 7800*(P')^10 ≤ (10:ℝ)^1100*b^150 := by
    have hh := pow_le_pow_left₀ (zero_le_one.trans hP') hPu 10
    have hc : 7800*((10:ℝ)^22)^10 ≤ (10:ℝ)^1100 := by
      calc _ ≤ 10^4*((10:ℝ)^22)^10 := mul_le_mul_of_nonneg_right (by norm_num : (7800:ℝ)≤10^4) (by positivity)
           _ = (10:ℝ)^224 := by rw [←pow_mul,←pow_add]
           _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by norm_num)
    calc _ ≤ 7800*((10:ℝ)^22*b^2)^10 := mul_le_mul_of_nonneg_left hh (by norm_num)
         _ = (7800*((10:ℝ)^22)^10)*b^20 := by ring
         _ ≤ _ := mul_le_mul hc (pow_le_pow_right₀ hbt (by norm_num : 20≤150)) (by positivity) (by positivity)
  rw [finer_angular_scale hp hα n,pow_succ (2:ℝ) n]
  change 2*((10:ℝ)^22*L)^8 * (13*6*(P^(4/3:ℝ)*exp ((2+A)*L*(t-1)))) *
    (50*P'^(2/3-2*α)*exp (-(A+2-7*beta α)*L*(t*2-1))) < _
  calc _ = 7800*(((10:ℝ)^22*L)^8*P^(4/3:ℝ)*P'^(2/3-2*α)) *
        exp ((2+A)*L*(t-1)+ -(A+2-7*beta α)*L*(2*t-1)) := by rw [exp_add,mul_comm (2:ℝ) t]; ring
       _ ≤ _ := mul_le_mul ((mul_le_mul_of_nonneg_left hpow (by norm_num : (0:ℝ)≤7800)).trans hpol)
         (exp_le_exp.mpr he) (exp_pos _).le (by positivity [zero_le_one.trans hbt])
       _ < exp (-21000) := (exponential_error_absorption hb).1
       _ < exp (-100) := exp_lt_exp.mpr (by norm_num)

end
end EulerBlowup
