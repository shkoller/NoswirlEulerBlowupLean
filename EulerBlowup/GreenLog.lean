import EulerBlowup.GreenTailStrain
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Logarithmic bound for the axisymmetric Green function at nearby meridional points. -/
namespace EulerBlowup
open MeasureTheory Set Real
noncomputable section
local notation "Plane" => ℝ × ℝ

private theorem angular_log_bound {d c : ℝ} (hd : 0 < d) (hc : 0 < c) (hl : c*d ≤ π)
    {f : ℝ → ℝ} (hf : Continuous f)
    (hsmall : ∀ θ ∈ Icc 0 (c*d), f θ ≤ d⁻¹)
    (hlarge : ∀ θ ∈ Icc (c*d) π, f θ ≤ c*θ⁻¹) :
    (∫ θ in (0:ℝ)..π, f θ) ≤ c*(1+log (π/(c*d))) := by
  have ht := mul_pos hc hd
  have g : ContinuousOn (fun θ : ℝ => c*θ⁻¹) (uIcc (c*d) π) := by
    rw [uIcc_of_le hl]
    exact continuousOn_const.mul (continuousOn_id.inv₀ fun _ h => (ht.trans_le h.1).ne')
  have ha := intervalIntegral.integral_mono_on ht.le (hf.intervalIntegrable ..)
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => d⁻¹) volume 0 (c*d)) hsmall
  have hb := intervalIntegral.integral_mono_on hl (hf.intervalIntegrable (μ := volume) (c*d) π)
    g.intervalIntegrable hlarge
  rw [intervalIntegral.integral_const_mul, integral_inv_of_pos ht pi_pos] at hb
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul,mul_assoc,mul_inv_cancel₀ hd.ne',mul_one] at ha
  rw [← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable (μ := volume) 0 (c*d))
    (hf.intervalIntegrable (μ := volume) (c*d) π)]
  linarith only [ha,hb]

private theorem log_green_integral {x y : Plane} (hr : 0 < x.1) (hz : 0 < x.2)
    (hr' : 0 < y.1) (hz' : 0 < y.2) (hne : x ≠ y)
    (hcut : meridionalRadius (x-y) ≤ 2*sqrt (x.1*y.1)) :
    meridionalGreen x y ≤ sqrt (x.1*y.1)/4*(1+log (2*sqrt (x.1*y.1)/meridionalRadius (x-y))) := by
  let a := sqrt (x.1*y.1)
  let d := meridionalRadius (x-y)
  let c := π/(2*a)
  let D := fun b : Bool => verticalPairDenominator b x y
  let F := fun b : Bool => fun θ : ℝ => cos θ * (D b θ)^(-(1/2:ℝ))
  have ha : 0 < a := sqrt_pos.mpr (mul_pos hr hr')
  have ha2 : a^2=x.1*y.1 := sq_sqrt (mul_pos hr hr').le
  have hd : 0 < d := meridionalRadius_pos (sub_ne_zero.mpr hne)
  have hc : 0 < c := div_pos pi_pos (by positivity)
  have hcut' : c*d ≤ π := by dsimp [c]; rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]; nlinarith only [mul_le_mul_of_nonneg_left hcut pi_pos.le]
  have hds : d^2=(x.1-y.1)^2+(x.2-y.2)^2 := meridionalRadius_sq _
  have h₁ (θ : ℝ) : d^2 ≤ D false θ := by
    change _ ≤ (x.1-y.1)^2+2*x.1*y.1*(1-cos θ)+(x.2-y.2)^2
    linarith only [hds,mul_nonneg (by positivity : 0 ≤ 2*x.1*y.1) (sub_nonneg.mpr (cos_le_one θ))]
  have h₂ (θ : ℝ) : D false θ ≤ D true θ := by
    change _ + (x.2-y.2)^2 ≤ _ + (x.2- -y.2)^2
    nlinarith only [mul_nonneg hz.le hz'.le]
  have hD (b : Bool) (θ : ℝ) : 0 < D b θ := by
    cases b
    · exact (sq_pos_of_pos hd).trans_le (h₁ _)
    · exact (sq_pos_of_pos hd).trans_le ((h₁ _).trans (h₂ _))
  have hFc (b : Bool) : Continuous (F b) := by
    apply continuous_cos.mul
    apply Continuous.rpow_const _ (fun θ => Or.inl (hD b θ).ne')
    unfold D verticalPairDenominator verticalPairHorizontal
    fun_prop
  have hpoint (θ : ℝ) : F false θ-F true θ ≤ (sqrt (D false θ))⁻¹ := by
    have hdiff : 0 ≤ (D false θ)^(-(1/2:ℝ)) - (D true θ)^(-(1/2:ℝ)) :=
      sub_nonneg.mpr (Real.rpow_le_rpow_of_nonpos (hD false θ) (h₂ θ) (by norm_num))
    change cos θ * _ - cos θ * _ ≤ _
    rw [← mul_sub]
    apply (mul_le_mul_of_nonneg_right (cos_le_one θ) hdiff).trans
    rw [one_mul,Real.rpow_neg (hD false θ).le,← sqrt_eq_rpow]
    exact sub_le_self _ (le_of_lt (Real.rpow_pos_of_pos (hD true θ) _))
  have hl := angular_log_bound hd hc hcut' ((hFc false).sub (hFc true)) (fun θ _ =>
    (hpoint θ).trans ((inv_le_inv₀ (sqrt_pos.mpr (hD false θ)) hd).mpr
      ((le_sqrt (by positivity) (hD false θ).le).mpr (h₁ θ)))) (fun θ hθ => by
    have hθpos : 0 < θ := (mul_pos hc hd).trans_le hθ.1
    have hcos := cos_le_one_sub_mul_cos_sq (show |θ| ≤ π by rw [abs_of_pos hθpos]; exact hθ.2)
    have hsquare : (θ/c)^2 ≤ D false θ := by
      change _ ≤ (x.1-y.1)^2+2*x.1*y.1*(1-cos θ)+(x.2-y.2)^2
      have hs : (θ/c)^2 = 2*x.1*y.1*(2/π^2*θ^2) := by rw [mul_assoc (2:ℝ) x.1 y.1,← ha2]; dsimp [c]; field_simp
      rw [hs]
      nlinarith only [mul_le_mul_of_nonneg_left hcos (by positivity : 0 ≤ 2*x.1*y.1),sq_nonneg (x.1-y.1),sq_nonneg (x.2-y.2)]
    apply (hpoint θ).trans
    rw [show c*θ⁻¹ = (θ/c)⁻¹ by rw [inv_div,div_eq_mul_inv]]
    exact (inv_le_inv₀ (sqrt_pos.mpr (hD false θ)) (div_pos hθpos hc)).mpr
      ((le_sqrt (by positivity) (hD false θ).le).mpr hsquare))
  change (∫ θ in (0:ℝ)..π, F false θ - F true θ) ≤ _ at hl
  rw [intervalIntegral.integral_sub ((hFc false).intervalIntegrable ..) ((hFc true).intervalIntegrable ..)] at hl
  change x.1*y.1/(2*π)*((∫ θ in (0:ℝ)..π, F false θ)-(∫ θ in (0:ℝ)..π, F true θ)) ≤ _
  apply (mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ x.1*y.1/(2*π))).trans_eq
  have hq : π/(c*d) = 2*a/d := by dsimp [c]; field_simp
  rw [hq,← mul_assoc]
  change _ * _ = a/4*_
  congr 1
  dsimp [c]
  field_simp
  linarith only [ha2]

/-- For d < b/5 and 2z ≤ r, the Green function divided by b has only a logarithmic singularity. -/
theorem green_near_log_bound {x y : Plane} (hr : 0 < x.1) (hz : 0 < x.2)
    (hr' : 0 < y.1) (hz' : 0 < y.2) (hcone : 2*x.2 ≤ x.1) (hne : x ≠ y)
    (hnear : meridionalRadius (x-y) < meridionalRadius x / 5) :
    meridionalGreen x y / meridionalRadius x ≤ (1/3:ℝ)*(1+log (3*meridionalRadius x/meridionalRadius (x-y))) := by
  let b := meridionalRadius x
  let d := meridionalRadius (x-y)
  let a := sqrt (x.1*y.1)
  have hb : 0 < b := meridionalRadius_pos (fun h => hr.ne' (by simp [h]))
  have hd : 0 < d := meridionalRadius_pos (sub_ne_zero.mpr hne)
  have hds : d^2=(x.1-y.1)^2+(x.2-y.2)^2 := meridionalRadius_sq _
  have hbs : b^2=x.1^2+x.2^2 := meridionalRadius_sq _
  have hnr : d < b/5 := hnear
  have hdx : |x.1-y.1| ≤ d := (sq_le_sq₀ (abs_nonneg _) hd.le).mp (by rw [sq_abs]; nlinarith only [hds,sq_nonneg (x.2-y.2)])
  have hrb : x.1 ≤ b := (sq_le_sq₀ hr.le hb.le).mp (by linarith only [hbs,sq_nonneg x.2])
  have hbr : b ≤ 2*x.1 := (sq_le_sq₀ hb.le (by positivity)).mp (by nlinarith only [hbs,pow_le_pow_left₀ (by positivity : 0 ≤ 2*x.2) hcone 2,sq_nonneg x.1])
  obtain ⟨hxy,hyx⟩ := abs_le.mp hdx
  have ha : 0 < a := sqrt_pos.mpr (mul_pos hr hr')
  have ha2 : a^2=x.1*y.1 := sq_sqrt (mul_pos hr hr').le
  have hcut : d ≤ 2*a := (sq_le_sq₀ hd.le (by positivity)).mp (by
    nlinarith only [ha2,mul_le_mul (by linarith : d ≤ x.1) (by linarith : d ≤ y.1) hd.le hr.le])
  have hau : a ≤ 4*b/3 := (sq_le_sq₀ ha.le (by positivity)).mp (by
    nlinarith only [ha2,mul_le_mul hrb (by linarith : y.1 ≤ 6*b/5) hr'.le hb.le,sq_nonneg b])
  have harg := div_le_div_of_nonneg_right (show 2*a ≤ 3*b by linarith) hd.le
  have hlog := Real.log_le_log (div_pos (by positivity) hd) harg
  have hln := Real.log_nonneg ((one_le_div hd).mpr hcut)
  have hh := log_green_integral hr hz hr' hz' hne hcut
  apply (div_le_iff₀ hb).mpr
  apply hh.trans
  change a/4 * (1+log (2*a/d)) ≤ 1/3*(1+log (3*b/d))*b
  calc
    _ ≤ (b/3)*(1+log (3*b/d)) := mul_le_mul (by linarith only [hau]) (by linarith only [hlog]) (by linarith only [hln]) (by positivity)
    _ = _ := by ring

end
end EulerBlowup
