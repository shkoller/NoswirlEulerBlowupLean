import EulerBlowup.CoarseInteriorStrain
import EulerBlowup.EarlyCylinder

/-! Linear and additive interior errors in the radial and axial flow equations. -/
namespace EulerBlowup
open Set MeasureTheory Real
noncomputable section

theorem axial_log_split {ρ z b : ℝ} (hρ : 0<ρ) (hz : 0≤z) (hb : 0≤b) :
    z*(1+max 0 (log (ρ/z))) ≤ (1+b)*z+exp (-b)*ρ := by
  rcases hz.eq_or_lt with e | h
  · simpa [← e] using mul_nonneg (exp_pos (-b)).le hρ.le
  rcases le_total (log (ρ/z)) 0 with hl | hl
  · rw [max_eq_left hl];nlinarith [mul_nonneg h.le hb,mul_pos (exp_pos (-b)) hρ]
  rw [max_eq_right hl]
  have H := log_le_sub_one_of_pos (div_pos (mul_pos (exp_pos (-b)) hρ) h)
  rw [log_div (mul_pos (exp_pos _) hρ).ne' h.ne',log_mul (exp_pos _).ne' hρ.ne',log_exp] at H
  have hz' := mul_le_mul_of_nonneg_right H h.le
  rw [log_div hρ.ne' h.ne']
  field_simp [h.ne'] at hz'
  linarith only [hz',h.le]

theorem radial_log_split {ρ r R : ℝ} (hρ : 0<ρ) (hρ₁ : ρ≤1) (hr : 0≤r) (hR : 0<R) (hR₁ : R≤1) :
    r*(1+max 0 (log (ρ/r))) ≤ (r+R)*(1+log (1/R)) := by
  have hl : 0≤log (1/R) := log_nonneg ((one_le_div hR).mpr hR₁)
  have H := axial_log_split hρ hr hl
  rw [one_div,log_inv,neg_neg,exp_log hR] at H
  rw [one_div,log_inv] at hl ⊢
  nlinarith only [H,mul_le_mul_of_nonneg_left hρ₁ hR.le,mul_nonneg hR.le hl]

/-- The duration times the coefficients of the linear axial error and the
normalized additive axial error are separately below exp(−103). The factor
J⁻² exp(−5b) is kept together before estimating ρ/Z. -/
theorem stage_interior_flow_errors {α t J : ℝ} (hp : 0<α) (hα : α<1/3)
    (n : ℕ) (ht : 0≤t) (hcap : t ≤ 2*((10:ℝ)^22*lambda α)^8) (hJ : 0<J) (hJ₁ : J≤1)
    (hclock : -log J ≤ lambda α*((2:ℝ)^(n+1)-1)+1) :
    let b := lambda α*((2:ℝ)^(n+1)-1)
    let K := 5*(4000*sqrt (lambda α*((2:ℝ)^(n+2)-1)))*
      (initialR α n^(α-1)*supportClockFloor α n*initialZ α (n+1))
    let ρ := stageInteriorRadius α n J
    t*(16*(1+5*b)+3/4)*K < exp (-103:ℝ) ∧
      t*16*J⁻¹^2*K*ρ*exp (-5*b)/initialZ α (n+1) < exp (-103:ℝ) ∧
      t*17*K*(1+log (1/initialR α (n+1))) < exp (-103:ℝ) := by
  let b := lambda α*((2:ℝ)^(n+1)-1)
  let C := 4000*sqrt (lambda α*((2:ℝ)^(n+2)-1))
  let R := initialR α (n+1)
  let Z := initialZ α (n+1)
  let K := 5*C*(initialR α n^(α-1)*supportClockFloor α n*Z)
  have hZ : 0<Z := initialZ_pos .. 
  have hR : 0<R := initialR_pos α hp hα _
  have hZ₁ : Z≤1 := (initialZ_le_geometric α hp hα _).trans (pow_le_one₀ (by norm_num) (by norm_num))
  have hl := lambda_pos α hp hα
  have hβ : beta α ≤ 1 := by unfold beta;linarith
  have hb₀ := beta_pos α hα
  have hn : 1≤(2:ℝ)^n := one_le_pow₀ (by norm_num)
  have hscale : lambda α*(2:ℝ)^n ≤ b := by
    change _ ≤ lambda α*(_-1)
    apply mul_le_mul_of_nonneg_left _ hl.le
    rw [pow_succ];linarith
  have hb : 76800≤b := (beta_mul_lambda_ge α hp hα).trans
    ((mul_le_of_le_one_left hl.le hβ).trans ((le_mul_of_one_le_right hl.le hn).trans hscale))
  have hC : 0≤C := by dsimp [C];positivity
  have hK : 0≤K := by dsimp [K,supportClockFloor];positivity [initialR_pos α hp hα n]
  have hlog : 3*b≤log (1/R) := by
    have H : R≤exp (-3*b) := (initial_radius_before_threshold hp hα (n+1)).1.trans (mul_le_of_le_one_left (exp_pos _).le hZ₁)
    have := log_le_log hR H
    rw [log_exp] at this;rw [one_div,log_inv];linarith
  have hsmall : 528*t*K*(1+8*log (1/R)) < exp (-103:ℝ) := by
    simpa only [K,C,Z,R,supportClockFloor,mul_assoc] using stage_interior_coefficient hp hα n ht hcap
  have hcoef : C≤4000*b := by
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    have hd : 0 ≤ beta α*lambda α*(2:ℝ)^n := by positivity
    apply (sqrt_le_iff.mpr ⟨hd,(stage_polynomial_scale_lt hp hα n).le⟩).trans
    exact (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hl.le hβ) (pow_nonneg (by norm_num) n)).trans hscale
  have hfloor : supportClockFloor α (n+1)≤1 := by
    unfold supportClockFloor;apply exp_le_one_iff.mpr
    have hβ' : beta α≤1/16 := by unfold beta;linarith
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith) hl.le)
      (sub_nonneg.mpr (one_le_pow₀ (by norm_num)))
  have hρ : stageInteriorRadius α n J ≤ 5*C*Z := by
    apply mul_le_mul_of_nonneg_right _ hZ.le
    exact mul_le_of_le_one_right (by positivity : 0≤5*C)
      (max_le ((pow_le_pow_left₀ hJ.le hJ₁ 2).trans_eq (one_pow _)) hfloor)
  have hinv : J⁻¹^2 ≤ exp (2*(b+1)) := by
    rw [←exp_log (sq_pos_of_pos (inv_pos.mpr hJ)),exp_le_exp,log_pow,log_inv]
    change -log J≤b+1 at hclock;push_cast;linarith
  have hcut : 5*C*exp (2*(b+1))*exp (-5*b) ≤ 1 := by
    rw [mul_assoc,← exp_add,show 2*(b+1)+ -5*b = -(3*b-2) by ring,exp_neg,←div_eq_mul_inv]
    apply (div_le_one (exp_pos _)).mpr
    have ht' := quadratic_le_exp_of_nonneg (show 0≤3*b-2 by linarith)
    nlinarith only [ht',hcoef,hb,mul_nonneg (show 0≤b-76800 by linarith) (show 0≤b by linarith)]
  have hadd : J⁻¹^2*stageInteriorRadius α n J*exp (-5*b) ≤ Z := by
    have hρ₀ : 0≤stageInteriorRadius α n J := by
      dsimp [stageInteriorRadius];exact mul_nonneg (mul_nonneg (by positivity) (le_max_of_le_left (sq_nonneg _))) hZ.le
    have H := mul_le_mul_of_nonneg_right (mul_le_mul hinv hρ hρ₀ (exp_pos _).le) (exp_pos (-5*b)).le
    nlinarith only [H,mul_le_mul_of_nonneg_right hcut hZ.le]
  change t*(16*(1+5*b)+3/4)*K < _ ∧ t*16*J⁻¹^2*K*stageInteriorRadius α n J*exp (-5*b)/Z < _ ∧ t*17*K*(1+log (1/R)) < _
  constructor
  · apply lt_of_le_of_lt _ hsmall
    nlinarith only [mul_le_mul_of_nonneg_right (show 16*(1+5*b)+3/4 ≤ 528*(1+8*log (1/R)) by linarith) (mul_nonneg ht hK)]
  constructor
  · apply lt_of_le_of_lt _ hsmall
    apply (div_le_iff₀ hZ).mpr
    nlinarith only [mul_le_mul_of_nonneg_right hadd (show 0≤t*16*K by positivity),
      mul_le_mul_of_nonneg_right (show 16 ≤ 528*(1+8*log (1/R)) by linarith) (by positivity : 0≤t*K*Z)]
  · apply lt_of_le_of_lt _ hsmall
    nlinarith only [mul_le_mul_of_nonneg_right (show 17*(1+log (1/R)) ≤ 528*(1+8*log (1/R)) by linarith) (mul_nonneg ht hK)]

end
end EulerBlowup
