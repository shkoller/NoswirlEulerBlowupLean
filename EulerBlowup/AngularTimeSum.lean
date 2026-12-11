import EulerBlowup.StageFinerFlux
import EulerBlowup.StageExteriorFlux

/-! Integrating the five terms of the signed angular velocity on a closed time interval. -/
namespace EulerBlowup
open Set MeasureTheory Real
noncomputable section

theorem angular_mass_lt_quarter_of_split {s m D K : ℝ} (hs : 0≤s) (hm : 0<m)
    {U W V L O : ℝ → ℝ}
    (hU : IntervalIntegrable U volume 0 s) (hD : D≤∫ t in (0:ℝ)..s, U t)
    (hW : IntervalIntegrable W volume 0 s ∧ (∫ t in (0:ℝ)..s, |W t|)/m < 1e-13)
    (hV : IntervalIntegrable V volume 0 s ∧ (∫ t in (0:ℝ)..s, |V t|)/m < exp (-100))
    (hL : IntervalIntegrable L volume 0 s ∧ (∫ t in (0:ℝ)..s, |L t|) < 1e-16)
    (hO : IntervalIntegrable O volume 0 s ∧ (∫ t in (0:ℝ)..s, |O t|) < 0.001)
    (hK : s*K < exp (-103:ℝ))
    (h : ∀t∈Icc 0 s, U t ≤ |W t|+|V t|+|L t| *m+|O t| *m+K*m) : D < m/4 := by
  have h₁ := hW.1.abs.add hV.1.abs
  have h₂ := h₁.add (hL.1.abs.mul_const m)
  have h₃ := h₂.add (hO.1.abs.mul_const m)
  have hsum := intervalIntegral.integral_mono_on hs hU (h₃.add (intervalIntegrable_const (c:=K*m))) h
  have e₄ := intervalIntegral.integral_add h₃ (intervalIntegrable_const (c:=K*m))
  have e₃ := intervalIntegral.integral_add h₂ (hO.1.abs.mul_const m)
  have e₂ := intervalIntegral.integral_add h₁ (hL.1.abs.mul_const m)
  rw [e₄,e₃,e₂,intervalIntegral.integral_add hW.1.abs hV.1.abs,
    intervalIntegral.integral_mul_const,intervalIntegral.integral_mul_const,
    intervalIntegral.integral_const,sub_zero,smul_eq_mul] at hsum
  have hsmall : exp (-100:ℝ) ≤ 1/101 := by
    rw [exp_neg,one_div];exact inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp (100:ℝ)])
  have he := (exp_le_exp.mpr (by norm_num : (-103:ℝ)≤ -100)).trans hsmall
  nlinarith only [hm,hD,hsum,(div_lt_iff₀ hm).mp hW.2,(div_lt_iff₀ hm).mp hV.2,
    mul_le_mul_of_nonneg_right hsmall hm.le,mul_le_mul_of_nonneg_right hL.2.le hm.le,
    mul_le_mul_of_nonneg_right hO.2.le hm.le,mul_le_mul_of_nonneg_right (hK.le.trans he) hm.le]

end
end EulerBlowup
