import EulerBlowup.Datum
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! Weighted radial and axial derivative estimates for one signed vortex ring. -/

namespace EulerBlowup

open Set

noncomputable section

/-- A single scalar ring with odd reflection across the axial plane. -/
def scalarRingProfile (α : ℝ) (χ : RingCutoff) (a b R Z : ℝ) : ℝ :=
  R ^ α * χ.toFun (R / a) * (χ.toFun (-Z / b) - χ.toFun (Z / b))

/-- The supremum of the absolute derivative of the prescribed cutoff. -/
def RingCutoff.derivSup (χ : RingCutoff) : ℝ :=
  sSup (range fun t => |deriv χ.toFun t|)

theorem RingCutoff.abs_deriv_le_derivSup (χ : RingCutoff) (t : ℝ) :
    |deriv χ.toFun t| ≤ χ.derivSup := by
  obtain ⟨K, hK⟩ := χ.hasCompactSupport.deriv.exists_bound_of_continuous
    (χ.smooth.continuous_deriv (by simp))
  apply le_csSup _ (mem_range_self t)
  refine ⟨K, ?_⟩
  rintro _ ⟨s, rfl⟩
  simpa only [Real.norm_eq_abs] using hK s

theorem RingCutoff.derivSup_nonneg (χ : RingCutoff) : 0 ≤ χ.derivSup :=
  (abs_nonneg (deriv χ.toFun 0)).trans (χ.abs_deriv_le_derivSup 0)

private theorem cutoff_hasDerivAt (χ : RingCutoff) (t : ℝ) :
    HasDerivAt χ.toFun (deriv χ.toFun t) t :=
  (χ.smooth.differentiable (by simp) t).hasDerivAt

theorem hasDerivAt_scalarRingProfile_radial (α : ℝ) (χ : RingCutoff) {a b R Z : ℝ}
    (hR : 0 < R) : HasDerivAt (fun r => scalarRingProfile α χ a b r Z)
      ((α * R ^ (α - 1) * χ.toFun (R / a) + R ^ α * (deriv χ.toFun (R / a) / a)) *
        (χ.toFun (-Z / b) - χ.toFun (Z / b))) R := by
  have hradial := (cutoff_hasDerivAt χ (R / a)).comp R ((hasDerivAt_id R).div_const a)
  have hpower := Real.hasDerivAt_rpow_const (p := α) (Or.inl hR.ne')
  simpa only [Function.comp_apply, id_eq, div_eq_mul_inv, one_mul, scalarRingProfile] using
    (hpower.mul hradial).mul_const (χ.toFun (-Z / b) - χ.toFun (Z / b))

theorem hasDerivAt_scalarRingProfile_axial (α : ℝ) (χ : RingCutoff) (a b R Z : ℝ) :
    HasDerivAt (scalarRingProfile α χ a b R)
      (R ^ α * χ.toFun (R / a) * (-(deriv χ.toFun (-Z / b) + deriv χ.toFun (Z / b)) / b)) Z := by
  have hupper := (cutoff_hasDerivAt χ (Z / b)).comp Z ((hasDerivAt_id Z).div_const b)
  have hlower := (cutoff_hasDerivAt χ (-Z / b)).comp Z ((hasDerivAt_id Z).neg.div_const b)
  convert (hlower.sub hupper).const_mul (R ^ α * χ.toFun (R / a)) using 1
  simp only [div_eq_mul_inv, one_mul, neg_mul]
  ring

private theorem cutoff_deriv_zero_of_nonpos (χ : RingCutoff) {t : ℝ} (ht : t ≤ 0) :
    deriv χ.toFun t = 0 := by
  apply deriv_of_notMem_tsupport
  intro hs
  exact (not_lt_of_ge (ht.trans zero_le_one)) (χ.tsupport_subset hs).1

private theorem abs_mul_cutoff_deriv_le (χ : RingCutoff) (t : ℝ) :
    |t * deriv χ.toFun t| ≤ 2 * χ.derivSup := by
  by_cases hs : t ∈ tsupport χ.toFun
  · obtain ⟨ht₁, ht₂⟩ := χ.tsupport_subset hs
    rw [abs_mul, abs_of_nonneg (zero_le_one.trans ht₁.le)]
    exact mul_le_mul ht₂.le (χ.abs_deriv_le_derivSup t) (abs_nonneg _) (by norm_num)
  · simp [deriv_of_notMem_tsupport hs, χ.derivSup_nonneg]

private theorem abs_mul_reflected_deriv_le (χ : RingCutoff) (t : ℝ) :
    |t * (deriv χ.toFun (-t) + deriv χ.toFun t)| ≤ 2 * χ.derivSup := by
  by_cases ht : 0 ≤ t
  · rw [cutoff_deriv_zero_of_nonpos χ (neg_nonpos.mpr ht), zero_add]
    exact abs_mul_cutoff_deriv_le χ t
  · rw [cutoff_deriv_zero_of_nonpos χ (le_of_not_ge ht), add_zero]
    simpa only [abs_mul, abs_neg] using abs_mul_cutoff_deriv_le χ (-t)

/-- The weighted radial derivative of a single signed ring. -/
theorem abs_radial_deriv_scalarRingProfile_le (α : ℝ) (χ : RingCutoff) {a b R Z : ℝ}
    (hR : 0 < R) (hα : 0 ≤ α) :
    |R * deriv (fun r => scalarRingProfile α χ a b r Z) R| ≤ (α + 2 * χ.derivSup) * R ^ α := by
  rw [(hasDerivAt_scalarRingProfile_radial α χ hR).deriv]
  have hpow := Real.rpow_nonneg hR.le α
  have hrewrite : R * ((α * R ^ (α - 1) * χ.toFun (R / a) +
      R ^ α * (deriv χ.toFun (R / a) / a)) * (χ.toFun (-Z / b) - χ.toFun (Z / b))) =
      R ^ α * (α * χ.toFun (R / a) + (R / a) * deriv χ.toFun (R / a)) *
        (χ.toFun (-Z / b) - χ.toFun (Z / b)) := by
    rw [Real.rpow_sub_one hR.ne']
    simp only [div_eq_mul_inv]
    field_simp
  rw [hrewrite, abs_mul, abs_mul, abs_of_nonneg hpow]
  have hsum : |α * χ.toFun (R / a) + (R / a) * deriv χ.toFun (R / a)| ≤ α + 2 * χ.derivSup := by
    apply (abs_add_le _ _).trans
    apply add_le_add _ (abs_mul_cutoff_deriv_le χ (R / a))
    rw [abs_of_nonneg (mul_nonneg hα (χ.nonneg _))]
    exact mul_le_of_le_one_right hα (χ.le_one _)
  have hdiff : |χ.toFun (-Z / b) - χ.toFun (Z / b)| ≤ 1 := by
    refine abs_le.mpr ⟨?_, ?_⟩
    · linarith [χ.nonneg (-Z / b), χ.le_one (Z / b)]
    · linarith [χ.nonneg (Z / b), χ.le_one (-Z / b)]
  calc
    _ ≤ R ^ α * |α * χ.toFun (R / a) + (R / a) * deriv χ.toFun (R / a)| :=
      mul_le_of_le_one_right (mul_nonneg hpow (abs_nonneg _)) hdiff
    _ ≤ R ^ α * (α + 2 * χ.derivSup) := mul_le_mul_of_nonneg_left hsum hpow
    _ = (α + 2 * χ.derivSup) * R ^ α := mul_comm _ _

/-- The weighted axial derivative of a single signed ring. -/
theorem abs_axial_deriv_scalarRingProfile_le (α : ℝ) (χ : RingCutoff) {a b R Z : ℝ}
    (hR : 0 ≤ R) :
    |Z * deriv (scalarRingProfile α χ a b R) Z| ≤ 2 * χ.derivSup * R ^ α := by
  rw [(hasDerivAt_scalarRingProfile_axial α χ a b R Z).deriv]
  have hpow := Real.rpow_nonneg hR α
  have hrewrite : Z * (R ^ α * χ.toFun (R / a) *
      (-(deriv χ.toFun (-Z / b) + deriv χ.toFun (Z / b)) / b)) =
      -(R ^ α * χ.toFun (R / a) * ((Z / b) * (deriv χ.toFun (-Z / b) + deriv χ.toFun (Z / b)))) := by
    simp only [div_eq_mul_inv]
    ring
  rw [hrewrite, abs_neg, abs_mul, abs_of_nonneg (mul_nonneg hpow (χ.nonneg _))]
  have hχ : R ^ α * χ.toFun (R / a) ≤ R ^ α := mul_le_of_le_one_right hpow (χ.le_one _)
  have hderiv := abs_mul_reflected_deriv_le χ (Z / b)
  rw [← neg_div] at hderiv
  exact (mul_le_mul hχ hderiv (abs_nonneg _) hpow).trans_eq (mul_comm _ _)

/-- The two weighted derivative bounds at the scales and exponents of the datum. -/
theorem scalarRingProfile_deriv_bounds (α : ℝ) (χ : RingCutoff) {a b R Z : ℝ}
    (hR : 0 < R) (_ha : 0 < a) (_hab : a ≤ b) (hα : 0 < α) (_hα₁ : α < 1 / 3) :
    |R * deriv (fun r => scalarRingProfile α χ a b r Z) R| ≤ (α + 2 * χ.derivSup) * R ^ α ∧
    |Z * deriv (scalarRingProfile α χ a b R) Z| ≤ 2 * χ.derivSup * R ^ α :=
  ⟨abs_radial_deriv_scalarRingProfile_le α χ hR hα.le,
    abs_axial_deriv_scalarRingProfile_le α χ hR.le⟩

end

end EulerBlowup
