import EulerBlowup.StoppingTime
import EulerBlowup.UniformSlope

/-! Removing the time cap in Step 6b from the compression proved on the trial interval. -/
namespace EulerBlowup
open Set
noncomputable section

/-- The chosen time cap times the strain lower bound exceeds the prescribed threshold. -/
theorem compression_exceeds_threshold {α : ℝ} (hp : 0 < α) (hα : α < 1/3) (n : ℕ) :
    let B := lambda α * ((2:ℝ)^(n+1)-1)
    let K := (10:ℝ)^22 * B
    let E := beta α * lambda α * (2^n-1)
    B < ((10:ℝ)^(-14:ℤ) * Real.exp E / K^(6+2*α) / 2) * (K^8 * Real.exp (-E)) := by
  intro B K E
  have hl := lambda_pos α hp hα
  have hβ : beta α ≤ 1 := by unfold beta; linarith
  have hlbig : 1 ≤ lambda α := by
    linarith [beta_mul_lambda_ge α hp hα, mul_le_mul_of_nonneg_right hβ hl.le]
  have hB : 1 ≤ B := by
    have hpow : 2 ≤ (2:ℝ)^(n+1) := by rw [pow_succ]; linarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := n)]
    exact one_le_mul_of_one_le_of_one_le hlbig (by linarith)
  have hK : 1 ≤ K := one_le_mul_of_one_le_of_one_le (by norm_num) hB
  have hKpos : 0 < K := zero_lt_one.trans_le hK
  have hden : K^(6+2*α) ≤ K^7 := by
    simpa using Real.rpow_le_rpow_of_exponent_le hK (show 6+2*α ≤ (7:ℕ) by push_cast; linarith)
  rw [Real.exp_neg]
  have he := Real.exp_pos E
  field_simp [he.ne', (Real.rpow_pos_of_pos hKpos (6+2*α)).ne']
  nlinarith only [mul_le_mul_of_nonneg_left hden (by dsimp [B]; positivity : 0 ≤ B),
    show B * K^7 * (2*(10:ℝ)^14) < K^8 by
      rw [pow_succ]; calc
        B * K^7 * (2*(10:ℝ)^14) = K^7 * (B * (2*(10:ℝ)^14)) := by ring
        _ < K^7 * K := mul_lt_mul_of_pos_left
          (show B * (2*(10:ℝ)^14) < (10:ℝ)^22 * B by nlinarith only [hB]) (pow_pos hKpos _)]

/-- Only the interior of the capped interval needs a derivative bound.
If the uncapped stopping time were later, the mean value theorem would force
the threshold to be reached while the logarithm is still strictly below it. -/
theorem ThresholdClocks.stop_le_cap {α : ℝ} {T : WithTop ℝ} {J : ℝ → ℝ} {c : ℕ → ℝ → ℝ}
    (H : ThresholdClocks T J c) (hp : 0 < α) (hα : α < 1/3) (n : ℕ)
    (σ : ℝ) (hσ : 0 ≤ σ) (hinit : c n 0 = 1)
    (hstart : 0 ≤ -Real.log (c n σ))
    (hslope :
      let B := lambda α * ((2:ℝ)^(n+1)-1)
      let K := (10:ℝ)^22 * B
      let E := beta α * lambda α * (2^n-1)
      ∀ s ∈ Ioo σ (σ+K^8*Real.exp (-E)), (s : WithTop ℝ) < thresholdStop α T c n →
        ∃ v, HasDerivAt (fun t => -Real.log (c n t)) v s ∧
          (10:ℝ)^(-14:ℤ)*Real.exp E/K^(6+2*α)/2 ≤ v) :
    thresholdStop α T c n ≤ ((σ + ((10:ℝ)^22 * (lambda α * (2^(n+1)-1)))^8 *
      Real.exp (-(beta α * lambda α * (2^n-1))) : ℝ) : WithTop ℝ) := by
  let B := lambda α * ((2:ℝ)^(n+1)-1)
  let K := (10:ℝ)^22 * B
  let E := beta α * lambda α * ((2:ℝ)^n-1)
  let b := σ + K^8 * Real.exp (-E)
  change thresholdStop α T c n ≤ (b : WithTop ℝ)
  by_contra! hh
  have hl := lambda_pos α hp hα
  have hK : 0 < K := mul_pos (by norm_num) (mul_pos hl (sub_pos.mpr (one_lt_pow₀ (by norm_num) (Nat.succ_ne_zero n))))
  have hsb : σ < b := lt_add_of_pos_right _ (mul_pos (pow_pos hK _) (Real.exp_pos _))
  have hT := hh.trans_le (thresholdStop_le n)
  have hcont : ContinuousOn (fun t => -Real.log (c n t)) (Icc σ b) := by
    apply ContinuousOn.neg
    apply ((H.continuous n b hT).mono (Icc_subset_Icc_left hσ)).log
    intro s hs
    have hsT := (WithTop.coe_le_coe.mpr hs.2).trans_lt hT
    exact ((H.true_pos s (hσ.trans hs.1) hsT).trans_le (H.true_le n s (hσ.trans hs.1) hsT)).ne'
  have hd (s : ℝ) (hs : s ∈ Ioo σ b) := hslope s hs ((WithTop.coe_lt_coe.mpr hs.2).trans hh)
  obtain ⟨s,hs,heq⟩ := exists_deriv_eq_slope (fun t => -Real.log (c n t)) hsb hcont
    (fun s hs => (hd s hs).choose_spec.1.differentiableAt.differentiableWithinAt)
  obtain ⟨v,hv,hle⟩ := hd s hs
  rw [← hv.deriv,heq] at hle
  have ht := (le_div_iff₀ (sub_pos.mpr hsb)).mp hle
  have hdiff : b-σ = K^8*Real.exp (-E) := by dsimp [b]; ring
  rw [hdiff] at ht
  have hsmall := H.log_lt_before_stop hl (le_refl n) hinit (hσ.trans hsb.le) hh
  linarith only [compression_exceeds_threshold hp hα n,ht,hstart,hsmall]

end
end EulerBlowup
