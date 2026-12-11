import EulerBlowup.EarlyCylinder
import EulerBlowup.CoarseInteriorGeometry

/-! The radial scales before and after the early compression threshold. -/
namespace EulerBlowup
open Real
noncomputable section
set_option exponentiation.threshold 512

private theorem late_scale_parameters {α : ℝ} (hp : 0<α) (hα : α<1/3) (n : ℕ) :
    let b := lambda α*((2:ℝ)^(n+1)-1)
    76800 ≤ beta α*b ∧ lambda α ≤ (beta α*b)^2 := by
  let b := lambda α*((2:ℝ)^(n+1)-1)
  have h₁ : 1≤(2:ℝ)^(n+1)-1 := by rw [pow_succ];linarith [one_le_pow₀ (n:=n) (by norm_num : (1:ℝ)≤2)]
  have hb : lambda α≤b := le_mul_of_one_le_right (lambda_pos α hp hα).le h₁
  have h := mul_le_mul_of_nonneg_left hb (beta_pos α hα).le
  have hc := stage_polynomial_scale_lt hp hα 0
  norm_num at hc
  have hl := lambda_pos α hp hα
  exact ⟨(beta_mul_lambda_ge α hp hα).trans h,(by linarith : lambda α ≤ (beta α*lambda α)^2).trans
    (pow_le_pow_left₀ (mul_nonneg (beta_pos α hα).le (lambda_pos α hp hα).le) h 2)⟩

/-- The fixed radial floor in BA2 also improves on the early closed interval. -/
theorem early_fixed_radius_lt {α J r : ℝ} (hp : 0<α) (hα : α<1/3) (n : ℕ) (hJ : 0<J)
    (hj : -log J ≤ (1-3*beta α)*(lambda α*((2:ℝ)^(n+1)-1))) (hr : J*r<3*initialR α (n+1)) :
    r < exp (-100:ℝ)*supportClockFloor α (n+1)*initialZ α (n+1) := by
  let b := lambda α*((2:ℝ)^(n+1)-1)
  let d := (1-3*beta α)*b
  let R := initialR α (n+1)
  let Z := initialZ α (n+1)
  have hR : 0<R := initialR_pos α hp hα _
  have hZ : 0<Z := initialZ_pos α _
  have hi : J⁻¹≤exp d := by rw [←exp_log (inv_pos.mpr hJ),log_inv];exact exp_le_exp.mpr hj
  have hβ := (late_scale_parameters hp hα n).1
  change 76800≤beta α*b at hβ
  have hf : supportClockFloor α (n+1)=exp (-2*d) := by unfold supportClockFloor;congr 1;dsimp [d,b];ring
  have hE : 3*exp (-9*beta α*b)<exp (-100:ℝ) := by
    calc _ ≤ exp 2*exp (-9*beta α*b) := mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (2:ℝ)]) (exp_pos _).le
         _ = exp (2+ -9*beta α*b) := (exp_add _ _).symm
         _ < _ := exp_lt_exp.mpr (by linarith)
  have hscale := (initial_radius_before_threshold hp hα (n+1)).1
  change R≤Z*exp (-3*b) at hscale
  have hprod : exp d*exp (-3*b)=exp (-9*beta α*b)*exp (-2*d) := by rw [←exp_add,←exp_add];congr 1;dsimp [d];ring
  rw [hf]
  calc
    r < (3*R)*J⁻¹ := by simpa [div_eq_mul_inv] using ((lt_div_iff₀ hJ).mpr (by simpa only [mul_comm J] using hr) : r<3*R/J)
    _ ≤ 3*(Z*exp (-3*b))*exp d := mul_le_mul (mul_le_mul_of_nonneg_left hscale (by norm_num)) hi (inv_nonneg.mpr hJ.le) (by positivity)
    _ = (3*exp (-9*beta α*b))*(exp (-2*d)*Z) := by linear_combination 3*Z*hprod
    _ < _ := (mul_lt_mul_of_pos_right hE (mul_pos (exp_pos _) hZ)).trans_eq (mul_assoc _ _ _).symm

/-- The polynomial losses in all three late radial terms are absorbed at the same scale βb. -/
theorem late_radial_polynomial_bound {α t : ℝ} (hp : 0<α) (hα : α<1/3) (n : ℕ) (ht : 0≤t)
    (hcap : t≤2*((10:ℝ)^22*lambda α)^8) :
    let c := beta α*(lambda α*((2:ℝ)^(n+1)-1))
    (8+22*t+121*t^2)*exp 1*exp (-c) < exp (-110:ℝ) := by
  let c := beta α*(lambda α*((2:ℝ)^(n+1)-1))
  obtain ⟨hc,hlambda⟩ := late_scale_parameters hp hα n
  change 76800≤c at hc
  change lambda α≤c^2 at hlambda
  have hc₁ : 1≤c := by linarith
  have ht' := hcap.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity [lambda_pos α hp hα] : 0≤(10:ℝ)^22*lambda α)
    (mul_le_mul_of_nonneg_left hlambda (by norm_num : (0:ℝ)≤10^22)) 8) (by norm_num))
  let P := 2*((10:ℝ)^22*c^2)^8
  have hP : 1≤P := by
    have H := one_le_pow₀ (n:=8) (one_le_mul_of_one_le_of_one_le (by norm_num : (1:ℝ)≤10^22) (one_le_pow₀ (n:=2) hc₁))
    dsimp [P];linarith
  have hpoly : (8+22*t+121*t^2)*exp 1≤453*P^2 := by
    have hq := pow_le_pow_left₀ ht ht' 2
    have HP := le_self_pow₀ hP (by decide : 2≠0)
    nlinarith only [ht,ht',hP,HP,hq,mul_le_mul_of_nonneg_left exp_one_lt_three.le (by positivity : 0≤8+22*t+121*t^2)]
  have hc₂ : 0≤c := by linarith
  have hnum : 1812*(10:ℝ)^352≤10^1100 := by
    calc _ ≤ 10^4*(10:ℝ)^352 := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
         _ = (10:ℝ)^356 := by rw [←pow_add]
         _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by norm_num)
  calc
    _ ≤ 453*P^2*exp (-c) := mul_le_mul_of_nonneg_right hpoly (exp_pos _).le
    _ = (1812*(10:ℝ)^352)*c^32*exp (-c) := by dsimp only [P];ring
    _ ≤ (10:ℝ)^1100*c^150*exp (-c/3) := mul_le_mul
      (mul_le_mul hnum (pow_le_pow_right₀ hc₁ (by norm_num : 32≤150)) (by positivity) (by positivity))
      (exp_le_exp.mpr (by linarith)) (exp_pos _).le (by positivity)
    _ < _ := (exponential_error_absorption hc).1.trans (exponential_error_absorption hc).2.1

private theorem late_mixed_scale {α : ℝ} (hp : 0<α) (hα : α<1/3) (n : ℕ) :
    let b := lambda α*((2:ℝ)^(n+1)-1)
    let R := initialR α (n+1)
    let Z := initialZ α (n+1)
    R^(α+1/3)*Z^(2/3:ℝ) ≤ Z*exp (-(2-beta α)*b) := by
  intro b R Z
  have hR : 0<R := initialR_pos α hp hα _
  have hZ : 0<Z := initialZ_pos α _
  obtain ⟨hr,ha⟩ := initial_radius_before_threshold hp hα (n+1)
  have h₁ := rpow_le_rpow hR.le hr (by norm_num : (0:ℝ)≤1/3)
  change R^(1/3:ℝ)≤(Z*exp (-3*b))^(1/3:ℝ) at h₁
  rw [mul_rpow hZ.le (exp_pos _).le,←exp_mul] at h₁
  rw [rpow_add hR]
  change R^α≤exp (-(1-beta α)*b) at ha
  calc _ ≤ exp (-(1-beta α)*b)*(Z^(1/3:ℝ)*exp (-3*b*(1/3)))*Z^(2/3:ℝ) :=
             mul_le_mul_of_nonneg_right (mul_le_mul ha h₁ (rpow_nonneg hR.le _) (exp_pos _).le) (rpow_nonneg hZ.le _)
       _ = (Z^(1/3:ℝ)*Z^(2/3:ℝ))*(exp (-(1-beta α)*b)*exp (-3*b*(1/3))) := by ring
       _ = _ := by rw [←rpow_add hZ,show (1/3+2/3:ℝ)=1 by norm_num,rpow_one,←exp_add];congr 2;ring

/-- The late radial estimate obtained from Young's inequality on the largest value of Jφᵣ. -/
theorem late_radial_bracket_lt {α t : ℝ} (hp : 0<α) (hα : α<1/3) (n : ℕ) (ht : 0≤t)
    (hcap : t≤2*((10:ℝ)^22*lambda α)^8) :
    let b := lambda α*((2:ℝ)^(n+1)-1)
    let d := (1-3*beta α)*b
    let R := initialR α (n+1)
    let Z := initialZ α (n+1)
    let F := supportClockFloor α (n+1)*Z
    exp (b+1)*(3*(4*R+11*t*exp (-d)*R^(α+1/3)*Z^(2/3:ℝ)+(11*t*exp (-d/2)*R^α*sqrt Z)^2/2)) <
      exp (-40:ℝ)*F := by
  intro b d R Z F
  let c := beta α*b
  have hR : 0<R := initialR_pos α hp hα _
  have hZ : 0<Z := initialZ_pos α _
  have hc : 0<c := lt_of_lt_of_le (by norm_num) (late_scale_parameters hp hα n).1
  have hF : F=Z*exp (-2*d) := by dsimp only [F,supportClockFloor,d,b];rw [mul_comm Z];congr 2;ring
  have hF₀ : 0<F := hF ▸ mul_pos hZ (exp_pos _)
  obtain ⟨hr,ha⟩ := initial_radius_before_threshold hp hα (n+1)
  change R ≤ Z*exp (-3*b) at hr
  change R^α ≤ exp (-(1-beta α)*b) at ha
  have hmix := late_mixed_scale hp hα n
  change R^(α+1/3)*Z^(2/3:ℝ)≤Z*exp (-(2-beta α)*b) at hmix
  have eq₀ : exp (b+1)*exp (-3*b) = exp (-2*d)*exp 1*exp (-6*c) := by
    simp only [←exp_add];congr 1; dsimp [d,c];ring
  have eq₁ : exp (b+1)*exp (-d)*exp (-(2-beta α)*b) = exp (-2*d)*exp 1*exp (-2*c) := by
    simp only [←exp_add];congr 1;dsimp [d,c];ring
  have eq₂ : exp (b+1)*exp (-d/2)^2*exp (-(1-beta α)*b)^2=exp (-2*d)*exp 1*exp (-c) := by
    simp only [←exp_nat_mul,←exp_add];push_cast;congr 1;dsimp [d,c];ring
  have h₀ : exp (b+1)*R ≤ F*exp 1*exp (-c) := by
    have H := mul_le_mul_of_nonneg_left hr (exp_pos (b+1)).le
    rw [hF];nlinarith only [H,congrArg (Z*·) eq₀,
      mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith : -6*c≤ -c)) (show 0≤Z*exp (-2*d)*exp 1 by positivity)]
  have h₁ : exp (b+1)*exp (-d)*R^(α+1/3)*Z^(2/3:ℝ) ≤ F*exp 1*exp (-c) := by
    have H := mul_le_mul_of_nonneg_left hmix (show 0≤exp (b+1)*exp (-d) by positivity)
    rw [hF];nlinarith only [H,congrArg (Z*·) eq₁,
      mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith : -2*c≤ -c)) (show 0≤Z*exp (-2*d)*exp 1 by positivity)]
  have h₂ : exp (b+1)*(exp (-d/2)*R^α*sqrt Z)^2 ≤ F*exp 1*exp (-c) := by
    have H := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (rpow_nonneg hR.le _) ha 2)
      (show 0≤exp (b+1)*exp (-d/2)^2*Z by positivity)
    rw [hF,mul_pow,Real.sq_sqrt hZ.le]
    nlinarith only [H,congrArg (Z*·) eq₂]
  have hbudget := late_radial_polynomial_bound hp hα n ht hcap
  change (8+22*t+121*t^2)*exp 1*exp (-c)<exp (-110:ℝ) at hbudget
  have he : (3/2:ℝ)*exp (-110:ℝ)<exp (-40:ℝ) := by
    calc _ < exp 1*exp (-110:ℝ) := mul_lt_mul_of_pos_right (by linarith [add_one_le_exp (1:ℝ)]) (exp_pos _)
         _ < _ := by rw [←exp_add];apply exp_lt_exp.mpr;norm_num
  have H := mul_lt_mul_of_pos_right hbudget hF₀
  nlinarith only [h₀,mul_le_mul_of_nonneg_left h₁ ht,mul_le_mul_of_nonneg_left h₂ (sq_nonneg t),
    H,mul_lt_mul_of_pos_right he hF₀]

/-- After the radial improvement, the entire self-induced velocity is small
on the remaining interval, in units of the fixed axial scale. -/
theorem late_self_velocity_lt {α t : ℝ} (hp : 0<α) (hα : α<1/3) (n : ℕ) (ht : 0≤t)
    (hcap : t≤2*((10:ℝ)^22*lambda α)^8) :
    let R := initialR α (n+1)
    let Z := initialZ α (n+1)
    let F := supportClockFloor α (n+1)*Z
    t*(11*R^α*sqrt (Z*(exp (-40)*F))+11*R^(α+1/3)*Z^(2/3:ℝ)) < exp (-110:ℝ)*F := by
  intro R Z F
  let b := lambda α*((2:ℝ)^(n+1)-1)
  let c := beta α*b
  let d := (1-3*beta α)*b
  have hc : 0<c := lt_of_lt_of_le (by norm_num) (late_scale_parameters hp hα n).1
  have hZ : 0<Z := initialZ_pos α _
  have hF : F=Z*exp (-2*d) := by dsimp only [F,supportClockFloor,d,b];rw [mul_comm Z];congr 2;ring
  have hF₀ : 0<F := hF ▸ mul_pos hZ (exp_pos _)
  have heq : exp (-20-d)^2=exp (-40)*exp (-2*d) := by rw [←exp_nat_mul,←exp_add];push_cast;congr 1;ring
  have hs : sqrt (Z*(exp (-40)*F)) = Z*exp (-20-d) := by
    rw [sqrt_eq_iff_eq_sq (by positivity) (by positivity),mul_pow,heq,hF];ring
  have ha := (initial_radius_before_threshold hp hα (n+1)).2
  change R^α≤exp (-(1-beta α)*b) at ha
  have eq₁ : exp (-(1-beta α)*b)*exp (-20-d) = exp (-2*d)*exp (-20-2*c) := by
    rw [←exp_add,←exp_add];congr 1;dsimp [d,c];ring
  have e₁ : R^α*sqrt (Z*(exp (-40)*F))≤F*exp (-c) := by
    rw [hs,hF]
    nlinarith only [mul_le_mul_of_nonneg_right ha (show 0≤Z*exp (-20-d) by positivity),
      congrArg (Z*·) eq₁,mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith : -20-2*c≤ -c)) (show 0≤Z*exp (-2*d) by positivity)]
  have eq₂ : exp (-(2-beta α)*b)=exp (-2*d)*exp (-5*c) := by rw [←exp_add];congr 1;dsimp [d,c];ring
  have hmix := late_mixed_scale hp hα n
  change R^(α+1/3)*Z^(2/3:ℝ)≤Z*exp (-(2-beta α)*b) at hmix
  have e₂ : R^(α+1/3)*Z^(2/3:ℝ)≤F*exp (-c) := by
    rw [eq₂] at hmix;rw [hF]
    nlinarith only [hmix,mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith : -5*c≤ -c)) (show 0≤Z*exp (-2*d) by positivity)]
  have hh := late_radial_polynomial_bound hp hα n ht hcap
  change (8+22*t+121*t^2)*exp 1*exp (-c)<exp (-110:ℝ) at hh
  have hl : 22*t ≤ (8+22*t+121*t^2)*exp 1 :=
    (show 22*t ≤ 8+22*t+121*t^2 by nlinarith [sq_nonneg t]).trans
      (le_mul_of_one_le_right (by positivity) (one_le_exp (by norm_num)))
  nlinarith only [mul_le_mul_of_nonneg_left e₁ ht,mul_le_mul_of_nonneg_left e₂ ht,
    mul_le_mul_of_nonneg_right hl (mul_nonneg (exp_pos (-c)).le hF₀.le),mul_lt_mul_of_pos_right hh hF₀]

theorem late_weighted_radius_le {α : ℝ} (hp : 0<α) (hα : α<1/3) (n : ℕ) :
    let R := initialR α (n+1)
    let Z := initialZ α (n+1)
    let F := supportClockFloor α (n+1)*Z
    exp (-40)*supportClockFloor α (n+1)*F ≤ 3*R := by
  intro R Z F
  let b := lambda α*((2:ℝ)^(n+1)-1)
  let c := beta α*b
  let P := (10:ℝ)^22*(lambda α*((2:ℝ)^(n+2)-1))
  have hc := (late_scale_parameters hp hα n).1
  change 76800≤c at hc
  have hc₁ : 1≤c := by linarith
  have hZ : 0<Z := initialZ_pos α _
  have h₀ := lambda_pos α hp hα
  have hβ := beta_pos α hα
  have hpow := one_le_pow₀ (n:=n) (by norm_num : (1:ℝ)≤2)
  have hbh : lambda α*(2:ℝ)^n≤b := by dsimp only [b];rw [pow_succ];gcongr;linarith
  have hc₂ : beta α*lambda α*(2:ℝ)^n≤c := by simpa only [c,mul_assoc] using mul_le_mul_of_nonneg_left hbh hβ.le
  have hpoly := (stage_polynomial_scale_lt hp hα n).le.trans (pow_le_pow_left₀ (by positivity) hc₂ 2)
  have hP : 0<P := by dsimp only [P];exact mul_pos (by norm_num) (mul_pos h₀ (sub_pos.mpr (one_lt_pow₀ (by norm_num) (by omega))))
  have hP' := mul_le_mul_of_nonneg_left hpoly (show 0≤(10:ℝ)^22 by norm_num)
  change P≤(10:ℝ)^22*c^2 at hP'
  have hpre : P^2*exp (-c)<1 := by
    apply lt_of_le_of_lt _ ((exponential_error_absorption hc).1.trans (exp_lt_one_iff.mpr (by norm_num : (-21000:ℝ)<0)))
    have hh : P^2≤(10:ℝ)^44*c^4 := by
      exact (pow_le_pow_left₀ hP.le hP' 2).trans_eq (by ring)
    apply mul_le_mul _ (exp_le_exp.mpr (by linarith : -c≤ -c/3)) (exp_pos _).le (by positivity)
    exact hh.trans (mul_le_mul (pow_le_pow_right₀ (by norm_num) (by norm_num : 44≤1100)) (pow_le_pow_right₀ hc₁ (by norm_num : 4≤150)) (by positivity) (by positivity))
  have hβ₁ : beta α≤1/16 := by unfold beta;linarith
  have hb₀ : 0≤b := (mul_nonneg h₀.le (zero_le_one.trans hpow)).trans hbh
  have hexp : exp (-40)*(supportClockFloor α (n+1))^2 ≤ exp (-3*b)*exp (-c) := by
    unfold supportClockFloor;rw [←exp_nat_mul,←exp_add,←exp_add]
    apply exp_le_exp.mpr
    change _≤ -3*b+ -c
    have eq : (2:ℝ)*(-2*(1-3*beta α)*lambda α*(2^(n+1)-1))= -4*(1-3*beta α)*b := by dsimp [b];ring
    norm_num only [Nat.cast_ofNat];rw [eq]
    dsimp only [c];nlinarith only [mul_le_mul_of_nonneg_right hβ₁ hb₀,hb₀]
  have hr : R=Z*exp (-3*b)/P^2 := by
    dsimp only [R,initialR,Z,b,P];congr 2 <;> ring_nf
  rw [hr,mul_div_assoc',le_div_iff₀ (sq_pos_of_pos hP)]
  dsimp only [F]
  nlinarith only [mul_le_mul_of_nonneg_right hexp (show 0≤Z*P^2 by positivity),
    mul_le_mul_of_nonneg_left hpre.le (show 0≤Z*exp (-3*b) by positivity),mul_pos hZ (exp_pos (-3*b))]

end
end EulerBlowup
