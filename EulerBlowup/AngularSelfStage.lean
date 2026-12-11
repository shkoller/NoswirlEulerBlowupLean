import EulerBlowup.EulerAngularEstimate
import EulerBlowup.GeometricLifetime

/-! The normalized time integral of the self-induced angular flux in Step 5a. -/
namespace EulerBlowup
open Set Filter MeasureTheory MeasureTheory.Measure
noncomputable section
local notation "Plane" => ℝ × ℝ
local notation "ε" => (1e-40 : ℝ)

private theorem angular_source_coefficient {R Z P m α : ℝ} (hR : 0 < R) (hZ : 0 < Z)
    (hP : 0 < P) (hm : R ^ (1 + α) * Z / 16 ≤ m) :
    let ζ := (R ^ 2 * Z) ^ (1 / 3 : ℝ) * P ^ (-(1 / 2 : ℝ))
    ζ ^ 3 * R ^ (α - 1) / m ≤ 16 * P ^ (-(3 / 2 : ℝ)) := by
  have ha : 0 < R ^ (1 + α) * Z / 16 := by positivity
  have hcube : ((R ^ 2 * Z) ^ (1 / 3 : ℝ) * P ^ (-(1 / 2 : ℝ))) ^ 3 =
      R ^ 2 * Z * P ^ (-(3 / 2 : ℝ)) := by
    rw [mul_pow, ← Real.rpow_natCast _ 3, ← Real.rpow_mul (by positivity),
      show (1 / 3 : ℝ) * (3 : ℕ) = 1 by norm_num, Real.rpow_one,
      ← Real.rpow_natCast _ 3, ← Real.rpow_mul hP.le]
    norm_num
  dsimp only
  rw [hcube]
  refine (div_le_div_of_nonneg_left (by positivity) ha hm).trans_eq ?_
  have hpow : R ^ 2 * R ^ (α - 1) = R ^ (1 + α) := by
    rw [← Real.rpow_two, ← Real.rpow_add hR]
    congr 1
    ring
  rw [show R ^ 2 * Z * P ^ (-(3 / 2 : ℝ)) * R ^ (α - 1) =
    (R ^ 2 * R ^ (α - 1)) * Z * P ^ (-(3 / 2 : ℝ)) by ring, hpow]
  field_simp

theorem angular_energy_coefficient {R Z P m α J E : ℝ} (hR : 0 < R) (hZ : 0 < Z)
    (hP : 0 < P) (hJ : 0 < J) (hm : R ^ (1 + α) * Z / 16 ≤ m)
    (henergy : J ^ 4 * E ≤ 600 * R ^ (3 + α) * m)
    (hclock : (J ^ 2)⁻¹ * (R / Z) ^ (2 / 3 : ℝ) ≤ Real.exp (2 * ε) * P ^ (-(4 / 3 : ℝ))) :
    let ζ := (R ^ 2 * Z) ^ (1 / 3 : ℝ) * P ^ (-(1 / 2 : ℝ))
    ζ ^ (-(1 / 2 : ℝ)) * Real.sqrt E / m ≤
      4 * Real.sqrt 600 * Real.exp (2 * ε) * P ^ (-(13 / 12 : ℝ)) := by
  let ζ := (R ^ 2 * Z) ^ (1 / 3 : ℝ) * P ^ (-(1 / 2 : ℝ))
  have hζ : 0 < ζ := by dsimp [ζ]; positivity
  have hm₀ : 0 < m := (show 0 < R ^ (1 + α) * Z / 16 by positivity).trans_le hm
  have hpow : R ^ (3 + α) = R ^ 2 * R ^ (1 + α) := by
    rw [← Real.rpow_two, ← Real.rpow_add hR]
    congr 1
    ring
  have hratio : R ^ (3 + α) / m ≤ 16 * R ^ 2 / Z := by
    rw [hpow, div_le_div_iff₀ hm₀ hZ]
    nlinarith only [mul_le_mul_of_nonneg_left hm (show 0 ≤ 16 * R ^ 2 by positivity)]
  have hsqrt : Real.sqrt E / m ≤ (J ^ 2)⁻¹ * (4 * Real.sqrt 600 * R * Z ^ (-(1 / 2 : ℝ))) := by
    rw [← Real.sqrt_sq hm₀.le, ← Real.sqrt_div' E (sq_nonneg m), Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have hzpow : (Z ^ (-(1 / 2 : ℝ))) ^ 2 = Z⁻¹ := by
      rw [← Real.rpow_two, ← Real.rpow_mul hZ.le, show (-(1 / 2 : ℝ)) * 2 = -1 by norm_num,
        Real.rpow_neg_one]
    rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num), hzpow, inv_pow, ← pow_mul]
    norm_num
    rw [div_le_iff₀ (sq_pos_of_pos hm₀)]
    have henergy' : E ≤ 600 * R ^ (3 + α) * m / J ^ 4 :=
      (le_div_iff₀ (by positivity)).mpr (by simpa [mul_comm E] using henergy)
    refine henergy'.trans ?_
    have he := mul_le_mul_of_nonneg_right hratio (show 0 ≤ 600 * m ^ 2 / J ^ 4 by positivity)
    convert he using 1
    all_goals field_simp
    all_goals ring
  have hscale : ζ ^ (-(1 / 2 : ℝ)) * R * Z ^ (-(1 / 2 : ℝ)) =
      (R / Z) ^ (2 / 3 : ℝ) * P ^ (1 / 4 : ℝ) := by
    dsimp [ζ]
    rw [Real.mul_rpow (by positivity : 0 ≤ (R ^ 2 * Z) ^ (1 / 3 : ℝ))
      (by positivity : 0 ≤ P ^ (-(1 / 2 : ℝ))), ← Real.rpow_mul (by positivity), ← Real.rpow_mul hP.le]
    norm_num
    rw [Real.mul_rpow (sq_nonneg R) hZ.le, ← Real.rpow_two R, ← Real.rpow_mul hR.le,
      Real.div_rpow hR.le hZ.le]
    have hr : R ^ (2 * (-(1 / 6) : ℝ)) * R = R ^ (2 / 3 : ℝ) := by
      conv_lhs => rhs; rw [← Real.rpow_one R]
      rw [← Real.rpow_add hR]
      congr 1
      norm_num
    have hz : Z ^ (-(1 / 6) : ℝ) * Z ^ (-(1 / 2 : ℝ)) = Z ^ (-(2 / 3) : ℝ) := by
      rw [← Real.rpow_add hZ]
      congr 1
      norm_num
    calc
      _ = (R ^ (2 * (-(1 / 6) : ℝ)) * R) * (Z ^ (-(1 / 6) : ℝ) * Z ^ (-(1 / 2 : ℝ))) *
          P ^ (1 / 4 : ℝ) := by ring
      _ = _ := by rw [hr, hz, Real.rpow_neg hZ.le, div_eq_mul_inv (R ^ (2 / 3 : ℝ))]
  change ζ ^ (-(1 / 2 : ℝ)) * Real.sqrt E / m ≤ _
  calc
    _ = ζ ^ (-(1 / 2 : ℝ)) * (Real.sqrt E / m) := by ring
    _ ≤ ζ ^ (-(1 / 2 : ℝ)) * ((J ^ 2)⁻¹ * (4 * Real.sqrt 600 * R * Z ^ (-(1 / 2 : ℝ)))) :=
      mul_le_mul_of_nonneg_left hsqrt (by positivity)
    _ = 4 * Real.sqrt 600 * ((J ^ 2)⁻¹ * (R / Z) ^ (2 / 3 : ℝ)) * P ^ (1 / 4 : ℝ) := by
      calc
        _ = 4 * Real.sqrt 600 * (J ^ 2)⁻¹ * (ζ ^ (-(1 / 2 : ℝ)) * R * Z ^ (-(1 / 2 : ℝ))) := by ring
        _ = _ := by rw [hscale]; ring
    _ ≤ 4 * Real.sqrt 600 * (Real.exp (2 * ε) * P ^ (-(4 / 3 : ℝ))) * P ^ (1 / 4 : ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hclock (by positivity)) (by positivity)
    _ = _ := by
      rw [show 4 * Real.sqrt 600 * (Real.exp (2 * ε) * P ^ (-(4 / 3 : ℝ))) * P ^ (1 / 4 : ℝ) =
        4 * Real.sqrt 600 * Real.exp (2 * ε) * (P ^ (-(4 / 3 : ℝ)) * P ^ (1 / 4 : ℝ)) by ring,
        ← Real.rpow_add hP, show -(4 / 3 : ℝ) + 1 / 4 = -(13 / 12) by norm_num]

theorem angular_stage_constant {α : ℝ} (hp : 0 < α) (hα : α < 1 / 3) (n : ℕ) :
    let L := lambda α * ((2 : ℝ) ^ (n + 1) - 1)
    let P := (10 : ℝ) ^ 22 * L
    1400000000 * (16 * P ^ (-(3 / 2 : ℝ)) +
      4 * Real.sqrt 600 * Real.exp (2 * ε) * P ^ (-(13 / 12 : ℝ))) * L < 1e-13 := by
  let L := lambda α * ((2 : ℝ) ^ (n + 1) - 1)
  let P := (10 : ℝ) ^ 22 * L
  have hLambda := lambda_pos α hp hα
  have hβ : beta α < 1 := by unfold beta; linarith
  have hlarge : 76800 < L := calc
    _ ≤ beta α * lambda α := beta_mul_lambda_ge α hp hα
    _ < lambda α := by nlinarith only [hβ, hLambda, mul_pos (sub_pos.mpr hβ) hLambda]
    _ ≤ L := by
      apply le_mul_of_one_le_right hLambda.le
      rw [pow_succ]
      nlinarith only [one_le_pow₀ (show (1 : ℝ) ≤ 2 by norm_num) (n := n)]
  have hP : 0 < P := by dsimp [P]; positivity [show 0 < L by linarith]
  have hP170 : (170 : ℝ) ^ 12 < P := by
    dsimp only [P]
    linarith only [hlarge]
  have hexp : Real.exp (2 * ε) ≤ 101 / 100 :=
    (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)
  have hsqrt : Real.sqrt 600 ≤ 25 := Real.sqrt_le_iff.mpr (by norm_num)
  have hhalf : P ^ (-(1 / 2 : ℝ)) ≤ 1 / 170 := by
    have hpw : ((170 : ℝ) ^ 12) ^ (1 / 2 : ℝ) ≤ P ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hP170.le (by norm_num)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), show (12 : ℕ) * (1 / 2 : ℝ) = (6 : ℕ) by norm_num,
      Real.rpow_natCast] at hpw
    simp only [Real.rpow_neg hP.le, one_div]
    simpa only [one_div] using inv_anti₀ (by norm_num) ((by norm_num : (170 : ℝ) ≤ 170 ^ 6).trans hpw)
  have htwelfth : P ^ (-(1 / 12 : ℝ)) ≤ 1 / 170 := by
    have hpw : ((170 : ℝ) ^ 12) ^ (1 / 12 : ℝ) ≤ P ^ (1 / 12 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hP170.le (by norm_num)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), show (12 : ℕ) * (1 / 12 : ℝ) = 1 by norm_num,
      Real.rpow_one] at hpw
    simp only [Real.rpow_neg hP.le, one_div]
    simpa only [one_div] using inv_anti₀ (by norm_num) hpw
  change 1400000000 * (16 * P ^ (-(3 / 2 : ℝ)) +
      4 * Real.sqrt 600 * Real.exp (2 * ε) * P ^ (-(13 / 12 : ℝ))) * L < _
  have heq : L = P / (10 : ℝ) ^ 22 := by dsimp [P]; ring
  rw [heq, show -(3 / 2 : ℝ) = -(1 / 2) + (-1) by norm_num,
    show -(13 / 12 : ℝ) = -(1 / 12) + (-1) by norm_num,
    Real.rpow_add hP, Real.rpow_add hP, Real.rpow_neg_one]
  have hc : (P⁻¹ * P) = 1 := inv_mul_cancel₀ hP.ne'
  calc
    _ = 2.24e-12 * P ^ (-(1 / 2 : ℝ)) +
        5.6e-13 * (Real.sqrt 600 * Real.exp (2 * ε) * P ^ (-(1 / 12 : ℝ))) := by
      linear_combination (2.24e-12 * P ^ (-(1 / 2 : ℝ)) +
        5.6e-13 * (Real.sqrt 600 * Real.exp (2 * ε) * P ^ (-(1 / 12 : ℝ)))) * hc
    _ ≤ 2.24e-12 * (1 / 170) + 5.6e-13 * (25 * (101 / 100) * (1 / 170)) := by
      exact add_le_add (mul_le_mul_of_nonneg_left hhalf (by norm_num))
        (mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul hsqrt hexp (by positivity) (by norm_num))
          htwelfth (by positivity) (by norm_num)) (by norm_num))
    _ < _ := by norm_num

theorem angular_clock_scale {α J : ℝ} (hp : 0 < α) (hα : α < 1 / 3) (n : ℕ)
    (hJ : 0 < J) (hclock : -Real.log J ≤ lambda α * ((2 : ℝ) ^ n - 1) + ε) :
    let P := (10 : ℝ) ^ 22 * (lambda α * ((2 : ℝ) ^ (n + 1) - 1))
    (J ^ 2)⁻¹ * (initialR α n / initialZ α n) ^ (2 / 3 : ℝ) ≤
      Real.exp (2 * ε) * P ^ (-(4 / 3 : ℝ)) := by
  let P := (10 : ℝ) ^ 22 * (lambda α * ((2 : ℝ) ^ (n + 1) - 1))
  let c := lambda α * ((2 : ℝ) ^ n - 1)
  have hP : 0 < P := by
    have hpw : 0 < (2 : ℝ) ^ (n + 1) - 1 :=
      sub_pos.mpr (one_lt_pow₀ (by norm_num) (Nat.succ_ne_zero n))
    dsimp only [P]
    positivity [lambda_pos α hp hα]
  have hZ := initialZ_pos α n
  have hbase : initialR α n / initialZ α n = Real.exp (-3 * c) / P ^ 2 := by
    unfold initialR
    dsimp only [c, P]
    rw [show -(3 * lambda α) * ((2 : ℝ) ^ n - 1) = -3 * (lambda α * ((2 : ℝ) ^ n - 1)) by ring]
    rw [mul_assoc ((10 : ℝ) ^ 22)]
    field_simp
  have hpow : (P ^ 2) ^ (2 / 3 : ℝ) = P ^ (4 / 3 : ℝ) := by
    rw [← Real.rpow_two P, ← Real.rpow_mul hP.le]
    congr 1
    norm_num
  have hJexp : (J ^ 2)⁻¹ = Real.exp (-2 * Real.log J) := by
    rw [show -2 * Real.log J = -(2 * Real.log J) by ring, Real.exp_neg,
      show (2 : ℝ) = (2 : ℕ) by norm_num, Real.exp_nat_mul, Real.exp_log hJ]
  change _ ≤ Real.exp (2 * ε) * P ^ (-(4 / 3 : ℝ))
  rw [hbase, Real.div_rpow (Real.exp_pos _).le (by positivity), ← Real.exp_mul, hpow,
    div_eq_mul_inv (Real.exp _), ← Real.rpow_neg hP.le, hJexp, ← mul_assoc, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (by positivity)
  change -2 * Real.log J + -3 * c * (2 / 3) ≤ 2 * ε
  linarith only [hclock]

private theorem strain_integral_to_threshold {α b s : ℝ} {T : WithTop ℝ} {W : ℕ → ℝ → ℝ}
    (hp : 0 < α) (hα : α < 1 / 3) (n : ℕ) (hs : s ∈ Icc 0 b)
    (hc : ∀ i, ContinuousOn (W i) (Icc 0 b)) (hn : ∀ i t, t ∈ Icc 0 b → W i t ≤ 0)
    (hbT : (b : WithTop ℝ) < T)
    (hstop : (s : WithTop ℝ) ≤ thresholdStop α T (fun i => ringClock W (i + 1)) n) :
    (∫ t in (0 : ℝ)..s, -W n t / 2) ≤ lambda α * ((2 : ℝ) ^ (n + 1) - 1) := by
  let L := lambda α * ((2 : ℝ) ^ (n + 1) - 1)
  have hL : 0 ≤ L := mul_nonneg (lambda_pos α hp hα).le (sub_nonneg.mpr (one_le_pow₀ (by norm_num)))
  have hcnext : ContinuousOn (fun t => -Real.log (ringClock W (n + 1) t)) (Icc 0 s) := by
    simp only [ringClock, Real.log_exp]
    apply ContinuousOn.neg
    apply ContinuousOn.div_const
    apply continuousOn_finset_sum
    intro i _
    rw [← uIcc_of_le hs.1]
    exact intervalIntegral.continuousOn_primitive_interval'
      (((hc i).mono (Icc_subset_Icc_right hs.2)).intervalIntegrable_of_Icc hs.1) left_mem_uIcc
  have hlog : -Real.log (ringClock W (n + 1) s) ≤ L := by
    by_contra! hbad
    have hstart : -Real.log (ringClock W (n + 1) 0) ≤ L := by simpa using hL
    obtain ⟨x, hx, hhit⟩ := intermediate_value_Icc hs.1 hcnext ⟨hstart, hbad.le⟩
    have hxs : x < s := hx.2.lt_of_ne (fun h => hbad.ne' (h ▸ hhit))
    have hxT := (WithTop.coe_le_coe.mpr (hx.2.trans hs.2)).trans_lt hbT
    have hh : x ∈ thresholdHitTimes α T (fun i => ringClock W (i + 1)) n :=
      ⟨hx.1, hxT, n, le_rfl, hhit⟩
    exact (not_lt_of_ge (thresholdStop_le_of_mem hh)) ((WithTop.coe_lt_coe.mpr hxs).trans_le hstop)
  have hJ : ringClock W n s ≤ 1 := by
    rw [← ringClock_initial W n]
    exact ringClock_le_earlier le_rfl hs.1 (fun i _ => (hc i).mono (Icc_subset_Icc_right hs.2))
      (fun i _ t ht => hn i t (Icc_subset_Icc_right hs.2 ht))
  have hJlog := Real.log_nonpos (ringClock_pos W n s).le hJ
  rw [intervalIntegral.integral_div, intervalIntegral.integral_neg, neg_div,
    ← log_adjacent_ringClock W n s, Real.log_div (ringClock_pos ..).ne' (ringClock_pos ..).ne']
  linarith only [hlog, hJlog]

private theorem measurable_greenPowerIntegral (a : ℝ) :
    Measurable (fun p : Plane × Plane => greenPowerIntegral a p.1 p.2) := by
  have hm : Measurable (fun p : ((Plane × Plane) × ℝ) × ℝ =>
      Real.sin p.1.2 ^ 2 * greenDenominator p.1.1.1 p.1.1.2 p.1.2 p.2 ^ a) := by
    simp [greenDenominator, verticalPairDenominator, verticalPairHorizontal]
    fun_prop
  unfold greenPowerIntegral
  simp_rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le Real.pi_pos.le]
  exact ((hm.stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict (Ioc (0 : ℝ) 1))).integral_prod_right'
    (ν := volume.restrict (Ioc (0 : ℝ) Real.pi))).measurable

private theorem angular_flux_aestronglyMeasurable {α b : ℝ} (χ : RingCutoff) (hp : 0 < α)
    (hα : α < 1 / 3) (n : ℕ) {I : Set ℝ} {u₀ : Space → Space} {u : Space → ℝ → Space}
    {p : Space → ℝ → ℝ} {φ : Plane → ℝ → Plane} {q : ℝ → ℝ → ℝ → ℝ}
    (he : ClassicalEulerOn α I u₀ u p) (hn : NoSwirlOn I u) (hf : IsMeridionalFlowOn I u φ)
    (hI : Icc 0 b ⊆ I) (hplane : ∀ t ∈ Icc 0 b, ∀ r : ℝ, u (meridionalEmbedding (r, 0)) t 2 = 0)
    (hq : ∀ t ∈ Icc 0 b, Continuous (azimuthalVorticity (q t)) ∧
      HasCompactSupport (azimuthalVorticity (q t)) ∧ ∀ r z, q t r (-z) = -q t r z)
    (ht : ∀ t ∈ Icc 0 b, ∀ Y ∈ upperRing α χ n,
      q t (φ Y t).1 (φ Y t).2 = (φ Y t).1 / Y.1 * initialVorticity α χ Y.1 Y.2) :
    let μ := ringMeasure α χ n
    let v := fun t Y => transportedRingVelocity α χ (φ · t) (q t) n (meridionalEmbedding (φ Y t))
    let F := fun t => ∫ Y, angularMultiplier ((φ Y t).1 / (φ Y t).2) *
      (((φ Y t).2 * v t Y 0 - (φ Y t).1 * v t Y 2) / (φ Y t).2 ^ 2) ∂μ
    AEStronglyMeasurable F (volume.restrict (Icc 0 b)) := by
  classical
  let μ := ringMeasure α χ n
  letI := ringMeasure_isFiniteMeasure α χ n hp hα
  let S : Set (Plane × ℝ) := univ ×ˢ Icc 0 b
  let Φ := S.piecewise (fun p : Plane × ℝ => φ p.1 p.2) (fun _ => (0 : Plane))
  have hΦ : Measurable Φ := (meridionalFlow_joint_continuous he hf hI).measurable_piecewise
    continuousOn_const (MeasurableSet.prod MeasurableSet.univ measurableSet_Icc)
  have hΦeq (t : ℝ) (ht : t ∈ Icc 0 b) (y : Plane) : Φ (y, t) = φ y t :=
    piecewise_eq_of_mem S _ _ ⟨mem_univ _, ht⟩
  let G := fun a : Plane × Plane =>
    (3 / Real.pi) * a.1.1 ^ 2 * a.2.1 ^ 2 * a.1.2 * a.2.2 * greenPowerIntegral (-(5 / 2 : ℝ)) a.1 a.2 / 2 +
      greenDilationCorrection a.1 a.2
  have hG : Measurable G := by
    dsimp [G, greenDilationCorrection]
    have hR₁ := continuous_meridionalRadius.measurable.comp (measurable_fst : Measurable (Prod.fst : Plane × Plane → Plane))
    have hR₂ := continuous_meridionalRadius.measurable.comp (measurable_snd : Measurable (Prod.snd : Plane × Plane → Plane))
    have h₁ := measurable_greenPowerIntegral (-(5 / 2 : ℝ))
    have h₂ := measurable_greenPowerIntegral (-(7 / 2 : ℝ))
    dsimp only [Function.comp_def] at hR₁ hR₂
    fun_prop
  let X := fun a : ℝ × Plane => Φ (a.2, a.1)
  let X' := fun a : (ℝ × Plane) × Plane => Φ (a.2, a.1.1)
  have hX : Measurable X := hΦ.comp (measurable_snd.prodMk measurable_fst)
  have hX' : Measurable X' := hΦ.comp (measurable_snd.prodMk measurable_fst.fst)
  have hg : Measurable (fun a : ℝ × Plane => ∫ Y', G (X a, Φ (Y', a.1)) ∂μ) :=
    ((hG.comp ((hX.comp measurable_fst).prodMk hX')).stronglyMeasurable.integral_prod_right').measurable
  let H := fun a : ℝ × Plane => (angularMultiplier ((X a).1 / (X a).2) / ((X a).2 ^ 2 * (X a).1)) *
    (∫ Y', G (X a, Φ (Y', a.1)) ∂μ)
  have hH : Measurable H :=
    (((angularMultiplier_continuous.measurable.comp (hX.fst.div hX.snd)).div
      ((hX.snd.pow_const 2).mul hX.fst)).mul hg)
  have hF : Measurable (fun t : ℝ => ∫ Y, H (t, Y) ∂μ) := hH.stronglyMeasurable.integral_prod_right'.measurable
  change AEStronglyMeasurable _ _
  apply hF.aestronglyMeasurable.congr
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := (0 : ℝ)) (b := b))] with t hs
  have hsub : Icc 0 t ⊆ Icc 0 b := Icc_subset_Icc_right hs.2
  have hgeom := meridionalFlow_image he hn hf hs.1 (hsub.trans hI) (fun s ht => hplane s (hsub ht))
  have hpos (Y) (hY : Y ∈ upperRing α χ n) := hgeom.2.2.mapsTo ⟨hY.1, hY.2.1⟩
  obtain ⟨C, hC⟩ := ringMeasure_le_smul_volume χ n hp hα
  have hne : ∀ᵐ Y ∂μ, ∀ᵐ Y' ∂μ, Y ≠ Y' := ae_ae_of_ae_prod (ae_label_pair_ne hC)
  apply integral_congr_ae
  filter_upwards [ringMeasure_ae_mem_upperRing α χ n, hne] with Y hY hsep
  have hD : (∫ Y', G (φ Y t, φ Y' t) ∂μ) =
      ∫ Y', deriv (fun a : ℝ => meridionalGreen (a • φ Y t) (φ Y' t)) 1 ∂μ := by
    apply integral_congr_ae
    filter_upwards [ringMeasure_ae_mem_upperRing α χ n, hsep] with Y' hY' hYY'
    have hdiff : φ Y t ≠ φ Y' t := fun heq => hYY' (hgeom.2.1 heq)
    obtain ⟨hr, hz⟩ := hpos Y hY
    obtain ⟨hr', hz'⟩ := hpos Y' hY'
    rw [(meridionalGreen_hasDerivAt_dilate_left hr hz hr' hz' hdiff).deriv,
      meridionalGreen_eq_positive_integral hr hz hr' hz' hdiff]
    rfl
  obtain ⟨hq₁, hq₂, hq₃⟩ := hq t hs
  have hv := transportedRingVelocity_greenFlux_eq χ hp hα n hq₁ hq₂ hq₃
    (fun y _ => (hf.2.1 t (hI hs)).differentiable one_ne_zero y) hgeom.2.1.injOn hpos
    (fun y _ => euler_meridional_volume he hn hf hI y hs) (ht t hs) hY
  simp only [H, X, hΦeq t hs, hD]
  rw [show (∫ Y', deriv (fun a : ℝ => meridionalGreen (a • φ Y t) (φ Y' t)) 1 ∂μ) = _ from hv.symm]
  obtain ⟨hr, hz⟩ : 0 < (φ Y t).1 ∧ 0 < (φ Y t).2 := hpos Y hY
  field_simp [hr.ne', hz.ne']

/-- Step 5a on a compact classical slab, including the first threshold endpoint.
The Stage 2c clock bound is used at the right end of the slab and the active-ring
energy estimate is used throughout the slab. The velocity is induced by the
actual upper ring and its reflection. -/
theorem euler_angular_self_stage {α b s : ℝ} (χ : RingCutoff) (hp : 0 < α) (hα : α < 1 / 3)
    (n : ℕ) {T : WithTop ℝ} {I : Set ℝ} {u : Space → ℝ → Space} {p : Space → ℝ → ℝ}
    {φ : Plane → ℝ → Plane} {q : ℝ → ℝ → ℝ → ℝ}
    (he : ClassicalEulerOn α I (initialVelocity α χ) u p) (hn : NoSwirlOn I u)
    (hf : IsMeridionalFlowOn I u φ) (hI : Icc 0 b ⊆ I) (hs : s ∈ Icc 0 b)
    (hbT : (b : WithTop ℝ) < T) (hstop : (s : WithTop ℝ) ≤ thresholdStop α T (nextLabelClock α χ φ) n)
    (hrep : ∀ t ∈ Icc 0 b, (u · t) = fun x => (4 * Real.pi)⁻¹ •
      ∫ y, biotIntegrand (azimuthalVorticity (q t)) x y)
    (hq : ∀ t ∈ Icc 0 b, Continuous (azimuthalVorticity (q t)) ∧
      HasCompactSupport (azimuthalVorticity (q t)) ∧ ∀ r z, q t r (-z) = -q t r z)
    (ht : ∀ t ∈ Icc 0 b, ∀ Y ∈ upperRing α χ n,
      q t (φ Y t).1 (φ Y t).2 = (φ Y t).1 / Y.1 * initialVorticity α χ Y.1 Y.2)
    (hclock : -Real.log (ringClock (labelStrain (ringMeasure α χ) φ) n b) ≤
      lambda α * ((2 : ℝ) ^ n - 1) + ε)
    (henergy : ∀ t ∈ Icc 0 b,
      let μ := ringMeasure α χ n
      let E := 2 * Real.pi * (∫ Y, ∫ Y', meridionalGreen (φ Y t) (φ Y' t) ∂μ ∂μ)
      ringClock (labelStrain (ringMeasure α χ) φ) n t ^ 4 * E ≤
        600 * initialR α n ^ (3 + α) * μ.real univ) :
    let μ := ringMeasure α χ n
    let v := fun t Y => transportedRingVelocity α χ (φ · t) (q t) n (meridionalEmbedding (φ Y t))
    let F := fun t => ∫ Y, angularMultiplier ((φ Y t).1 / (φ Y t).2) *
      (((φ Y t).2 * v t Y 0 - (φ Y t).1 * v t Y 2) / (φ Y t).2 ^ 2) ∂μ
    IntervalIntegrable F volume 0 s ∧ (∫ t in (0 : ℝ)..s, |F t|) / μ.real univ < 1e-13 := by
  let μ := ringMeasure α χ n
  let R := initialR α n
  let Z := initialZ α n
  let W := labelStrain (ringMeasure α χ) φ
  let J := ringClock W n
  let L := lambda α * ((2 : ℝ) ^ (n + 1) - 1)
  let P := (10 : ℝ) ^ 22 * L
  let m := μ.real univ
  let ζ := (R ^ 2 * Z) ^ (1 / 3 : ℝ) * P ^ (-(1 / 2 : ℝ))
  let C := 1400000000 * (16 * P ^ (-(3 / 2 : ℝ)) +
    4 * Real.sqrt 600 * Real.exp (2 * ε) * P ^ (-(13 / 12 : ℝ)))
  let E := fun t => 2 * Real.pi * (∫ Y, ∫ Y', meridionalGreen (φ Y t) (φ Y' t) ∂μ ∂μ)
  let v := fun t Y => transportedRingVelocity α χ (φ · t) (q t) n (meridionalEmbedding (φ Y t))
  let F := fun t => ∫ Y, angularMultiplier ((φ Y t).1 / (φ Y t).2) *
    (((φ Y t).2 * v t Y 0 - (φ Y t).1 * v t Y 2) / (φ Y t).2 ^ 2) ∂μ
  have hR : 0 < R := initialR_pos α hp hα n
  have hZ : 0 < Z := initialZ_pos α n
  have hP : 0 < P := by
    have hpw : 0 < (2 : ℝ) ^ (n + 1) - 1 :=
      sub_pos.mpr (one_lt_pow₀ (by norm_num) (Nat.succ_ne_zero n))
    dsimp only [P, L]
    positivity [lambda_pos α hp hα]
  have hζ : 0 < ζ := by dsimp only [ζ]; positivity
  have hm : R ^ (1 + α) * Z / 16 ≤ m := ringMeasure_mass_lower α χ n hp hα
  have hm₀ : 0 < m := (show 0 < R ^ (1 + α) * Z / 16 by positivity).trans_le hm
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hplane (t : ℝ) (ht : t ∈ Icc 0 b) (r : ℝ) : u (meridionalEmbedding (r, 0)) t 2 = 0 := by
    change (u · t) _ 2 = 0
    rw [hrep t ht]
    obtain ⟨hq₁, hq₂, hq₃⟩ := hq t ht
    exact biotSavart_equatorial_zero hq₁ hq₂ hq₃ r
  have hpos (t : ℝ) (ht : t ∈ Icc 0 b) (Y : Plane) (hr : 0 < Y.1) (hz : 0 < Y.2) :=
    meridionalFlow_positive_quadrant he hn hf hI hplane ht hr hz
  have hstrain (i : ℕ) := labelStrain_continuousOn_interval χ hp hα i (meridionalFlow_joint_continuous he hf hI)
    (fun Y hr hz t ht => (hpos t ht Y hr hz).2)
  have hneg (i : ℕ) (t : ℝ) (ht : t ∈ Icc 0 b) : W i t ≤ 0 :=
    (labelStrain_strictly_negative χ hp hα i t ((hstrain i).1 t ht)
      (fun Y hY => hpos t ht Y hY.1 hY.2.1)).le
  have hQ (Y : Plane) (hY : Y ∈ upperRing α χ n) :
      -initialVorticity α χ Y.1 Y.2 / Y.1 ≤ R ^ (α - 1) := by
    exact (div_le_iff₀ (show 0 < Y.1 from hY.1)).mpr
      ((ringSourceDensity_eq_neg_initialVorticity hp hα hY) ▸ ringSourceDensity_le_specific χ hp hα hY)
  have hbudget : (∫ t in (0 : ℝ)..s, -W n t / 2) ≤ L :=
    strain_integral_to_threshold hp hα n hs (fun i => (hstrain i).2) hneg hbT hstop
  have hpoint (t : ℝ) (ht' : t ∈ Icc 0 b) : |F t| / m ≤ C * (-W n t / 2) := by
    have hJpos : 0 < J t := ringClock_pos W n t
    have hJ := ringClock_le_earlier (W := W) (k := n) ht'.1 ht'.2 (fun i _ => (hstrain i).2)
      (fun i _ x hx => hneg i x ⟨ht'.1.trans hx.1, hx.2⟩)
    have hlog := (neg_le_neg (Real.log_le_log (ringClock_pos W n b) hJ)).trans hclock
    have hscale := angular_clock_scale hp hα n hJpos hlog
    have hsource := angular_source_coefficient (α := α) hR hZ hP hm
    have hpair := angular_energy_coefficient hR hZ hP hJpos hm (henergy t ht') hscale
    obtain ⟨hq₁, hq₂, hq₃⟩ := hq t ht'
    have hflux := euler_ring_angular_estimate χ hp hα n he hn hf hI ht' hplane hq₁ hq₂ hq₃
      (ht t ht') (show 0 ≤ R ^ (α - 1) by positivity) hQ hζ
    change |F t| ≤ 1400000000 * (-W n t / 2) * (ζ ^ 3 * R ^ (α - 1) + ζ ^ (-(1 / 2 : ℝ)) * Real.sqrt (E t)) at hflux
    have hW : 0 ≤ -W n t / 2 := div_nonneg (neg_nonneg.mpr (hneg n t ht')) (by norm_num)
    have hcoeff := add_le_add hsource hpair
    calc
      _ ≤ (1400000000 * (-W n t / 2) * (ζ ^ 3 * R ^ (α - 1) + ζ ^ (-(1 / 2 : ℝ)) * Real.sqrt (E t))) / m :=
        div_le_div_of_nonneg_right hflux hm₀.le
      _ = (1400000000 * (-W n t / 2)) *
          (ζ ^ 3 * R ^ (α - 1) / m + ζ ^ (-(1 / 2 : ℝ)) * Real.sqrt (E t) / m) := by ring
      _ ≤ C * (-W n t / 2) := by
        dsimp only [C]
        rw [show 1400000000 * (16 * P ^ (-(3 / 2 : ℝ)) +
          4 * Real.sqrt 600 * Real.exp (2 * ε) * P ^ (-(13 / 12 : ℝ))) * (-W n t / 2) =
          (1400000000 * (-W n t / 2)) * (16 * P ^ (-(3 / 2 : ℝ)) +
            4 * Real.sqrt 600 * Real.exp (2 * ε) * P ^ (-(13 / 12 : ℝ))) by ring]
        exact mul_le_mul_of_nonneg_left hcoeff (by positivity)
  have hsub : Icc 0 s ⊆ Icc 0 b := Icc_subset_Icc_right hs.2
  let D := fun t => C * (-W n t / 2)
  have hD : IntervalIntegrable D volume 0 s :=
    (continuousOn_const.mul (((hstrain n).2.mono hsub).neg.div_const 2)).intervalIntegrable_of_Icc hs.1
  have hFmeas : AEStronglyMeasurable F (volume.restrict (Icc 0 b)) :=
    angular_flux_aestronglyMeasurable χ hp hα n he hn hf hI hplane hq ht
  have hF : IntervalIntegrable F volume 0 s := by
    have hi := (intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mp hD
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mpr
    apply (hi.mul_const m).mono' (hFmeas.mono_measure (restrict_mono_set _ hsub))
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := (0 : ℝ)) (b := s))] with x hx
    rw [Real.norm_eq_abs]
    exact (div_le_iff₀ hm₀).mp (hpoint x (hsub hx))
  have hint := intervalIntegral.integral_mono_on hs.1 (hF.abs.div_const m) hD
    (fun t ht => hpoint t (hsub ht))
  change (∫ t in (0 : ℝ)..s, |F t| / m) ≤ ∫ t in (0 : ℝ)..s, C * (-W n t / 2) at hint
  rw [intervalIntegral.integral_div, intervalIntegral.integral_const_mul] at hint
  exact ⟨hF, hint.trans_lt ((mul_le_mul_of_nonneg_left hbudget hC).trans_lt (angular_stage_constant hp hα n))⟩

end
end EulerBlowup
