import EulerBlowup.TrialGeometry
import EulerBlowup.TransportedVolume
import EulerBlowup.NarrowCylinder

/-! The accumulated compression from preceding rings on the capped stage interval. -/
namespace EulerBlowup
open Set Filter MeasureTheory
open scoped Interval ENNReal
noncomputable section
local notation "Plane" => ℝ × ℝ
local notation "P[" α "," n "]" => ((10:ℝ)^22 * lambda α * ((2:ℝ)^(n+1)-1))
local notation "e[" α "," n "]" => (beta α * lambda α * ((2:ℝ)^n-1))
local notation "ε" => (1e-40 : ℝ)

/-- The strain bound from the ring scales, before the stage time is inserted. -/
theorem coarse_strain_scale_eq {α : ℝ} (hp : 0 < α) (hα : α < 1/3) (i : ℕ) :
    (initialR α i)^(α-1) *
      (3*Real.pi*(initialR α i)^2*initialZ α i)^(1/3:ℝ) / 2 =
      (3*Real.pi)^(1/3:ℝ)/2 * (P[α,i])^(2/3-2*α) * Real.exp (e[α,i]) := by
  let R := initialR α i
  let Z := initialZ α i
  let p := P[α,i]
  let a := lambda α * ((2:ℝ)^i-1)
  have hR : 0 < R := initialR_pos α hp hα i
  have hZ : 0 < Z := initialZ_pos α i
  have hp₀ : 0 < p := by
    have hpow : 1 < (2 : ℝ)^(i+1) := one_lt_pow₀ (by norm_num) (Nat.succ_ne_zero i)
    exact mul_pos (mul_pos (by norm_num) (lambda_pos α hp hα)) (sub_pos.mpr hpow)
  have hZeq : Z = Real.exp (-(15*beta α/α)*a) := by
    unfold Z initialZ a
    congr 1
    ring
  have hReq : R = Z*Real.exp (-3*a)/p^2 := by
    change Z*Real.exp (-(3*lambda α)*((2:ℝ)^i-1))/p^2 = _
    rw [show -(3*lambda α)*((2:ℝ)^i-1) = -3*a by dsimp [a]; ring]
  have h1 : (R^2)^(1/3:ℝ) = R^(2/3:ℝ) := by
    rw [← Real.rpow_natCast_mul hR.le]
    norm_num
  have h2 : (p^2)^(α-1/3:ℝ) = p^(2*α-2/3:ℝ) := by
    rw [← Real.rpow_natCast_mul hp₀.le]
    congr 1
    push_cast
    ring
  have h3 : R^(α-1/3:ℝ) * Z^(1/3:ℝ) = p^(2/3-2*α) * Real.exp (e[α,i]) := by
    rw [hReq, Real.div_rpow (by positivity) (by positivity), Real.mul_rpow hZ.le (Real.exp_pos _).le,
      h2, ← Real.exp_mul]
    have hzpow : Z^(α-1/3:ℝ)*Z^(1/3:ℝ) = Z^α := by
      rw [← Real.rpow_add hZ]
      congr 1
      ring
    have hpEq : (p^(2*α-2/3:ℝ))⁻¹ = p^(2/3-2*α) := by
      rw [← Real.rpow_neg hp₀.le]
      congr 1
      ring
    rw [div_eq_mul_inv, hpEq]
    have he : Z^α * Real.exp (-3*a*(α-1/3)) = Real.exp (e[α,i]) := by
      rw [hZeq, ← Real.exp_mul, ← Real.exp_add]
      congr 1
      unfold a beta
      field_simp [hp.ne']
      ring
    calc
      _ = p^(2/3-2*α) * ((Z^(α-1/3:ℝ)*Z^(1/3:ℝ))*Real.exp (-3*a*(α-1/3))) := by ring
      _ = _ := by rw [hzpow,he]
  change R^(α-1) * (3*Real.pi*R^2*Z)^(1/3:ℝ)/2 = _
  rw [Real.mul_rpow (by positivity) hZ.le, Real.mul_rpow (by positivity) (sq_nonneg R), h1]
  have he : R^(α-1:ℝ)*R^(2/3:ℝ) = R^(α-1/3:ℝ) := by
    rw [← Real.rpow_add hR]
    congr 1
    ring
  calc
    _ = (3*Real.pi)^(1/3:ℝ)/2 * ((R^(α-1:ℝ)*R^(2/3:ℝ))*Z^(1/3:ℝ)) := by ring
    _ = _ := by rw [he,h3]; ring

private theorem coarse_exp_absorb {r : ℝ} (hr : 76800 ≤ r) :
    2*r*((10:ℝ)^22*r^2)^9*Real.exp (-r) < ε := by
  have hr₀ : 0 < r := by linarith
  have hF := Real.pow_div_factorial_le_exp r hr₀.le 150
  have hfact : (0:ℝ) < ((150:ℕ).factorial:ℝ) := by positivity
  have hExp := inv_anti₀ (div_pos (pow_pos hr₀ _) hfact) hF
  rw [← Real.exp_neg, inv_div] at hExp
  have ha : 2*r*((10:ℝ)^22*r^2)^9*Real.exp (-r) ≤
      2*r*((10:ℝ)^22*r^2)^9*(((150:ℕ).factorial:ℝ)/r^150) :=
    mul_le_mul_of_nonneg_left hExp (by positivity)
  refine ha.trans_lt ?_
  have hFactorial : ((150:ℕ).factorial:ℝ) ≤ (150:ℝ)^150 := by
    exact_mod_cast Nat.factorial_le_pow 150
  calc
    _ = (2*(10:ℝ)^198*((150:ℕ).factorial:ℝ))/r^131 := by
      field_simp [hr₀.ne']
    _ ≤ (2*(10:ℝ)^198*(150:ℝ)^150)/(76800:ℝ)^131 := by
      exact div_le_div₀ (by positivity)
        (mul_le_mul_of_nonneg_left hFactorial (by positivity))
        (by positivity) (pow_le_pow_left₀ (by norm_num) hr 131)
    _ < _ := by norm_num

/-- Preceding strain rates contribute less than 10⁻⁴⁰ over a capped stage. -/
theorem coarse_strain_duration_lt {α : ℝ} (hp : 0 < α) (hα : α < 1/3) (n : ℕ) :
    trialDuration α n *
      (∑ i ∈ Finset.range n,
        ((3*Real.pi)^(1/3:ℝ)/2) * (P[α,i])^(2/3-2*α) * Real.exp (e[α,i])) < ε := by
  cases n with
  | zero => norm_num
  | succ m =>
    let b := beta α*lambda α*(2:ℝ)^m
    have hβ : 0 < beta α := beta_pos α hα
    have hlambda : 0 < lambda α := lambda_pos α hp hα
    have hbetaLambda := beta_mul_lambda_ge α hp hα
    have hpow : 1 ≤ (2:ℝ)^m := one_le_pow₀ (by norm_num)
    have hb : 76800 ≤ b := hbetaLambda.trans (le_mul_of_one_le_right (by positivity) hpow)
    have hb₀ : 0 < b := by linarith
    have hlower (i : ℕ) : 1 ≤ P[α,i] := by
      have hpow : 1 ≤ (2:ℝ)^i := one_le_pow₀ (by norm_num)
      have hβle : beta α ≤ 1 := by unfold beta; linarith
      have hlambdabig : 76800 ≤ lambda α := hbetaLambda.trans (by nlinarith only [mul_nonneg hlambda.le (sub_nonneg.mpr hβle)])
      have hpw : 1 ≤ (2:ℝ)^(i+1)-1 := by rw [pow_succ]; linarith
      have h₁ : 1 ≤ (10:ℝ)^22*lambda α := by linarith only [hlambdabig]
      exact h₁.trans (le_mul_of_one_le_right (by positivity) hpw)
    have hExp : e[α,(m+1)] = e[α,m] + b := by unfold b; rw [pow_succ]; ring
    have hP : P[α,(m+1)] ≤ (10:ℝ)^22*b^2 := by
      have hlambdaeq : lambda α = (α/400)*(beta α*lambda α)^2 := by
        unfold lambda
        field_simp [hp.ne',hβ.ne']
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (show 0 ≤ (10:ℝ)^22 by positivity)
      calc
        _ ≤ 4*lambda α*(2:ℝ)^m := by
          rw [show m+1+1 = m+2 from rfl,pow_add]
          norm_num
          linarith only [hlambda.le]
        _ ≤ (4*lambda α)*((2:ℝ)^m)^2 := mul_le_mul_of_nonneg_left
          (by nlinarith only [mul_nonneg (show (0:ℝ) ≤ 2^m by positivity) (sub_nonneg.mpr hpow)]) (by positivity)
        _ = (α/100)*b^2 := by unfold b; nth_rewrite 1 [hlambdaeq]; ring
        _ ≤ _ := by nlinarith only [mul_nonneg (sq_nonneg b) (show 0 ≤ 1-α/100 by linarith)]
    have hN : ((m+1:ℕ):ℝ) ≤ b := by
      have hnat : m+1 ≤ 2^m := m.lt_two_pow_self
      have hcast : ((m+1:ℕ):ℝ) ≤ (2:ℝ)^m := by exact_mod_cast hnat
      exact hcast.trans (by
        simpa only [b, one_mul] using mul_le_mul_of_nonneg_right
          (show (1:ℝ) ≤ beta α*lambda α by linarith) (show (0:ℝ) ≤ 2^m by positivity))
    have hcoef : (3*Real.pi)^(1/3:ℝ)/2 ≤ 2 := by
      have h := Real.rpow_le_rpow (by positivity : 0 ≤ 3*Real.pi)
        (show 3*Real.pi ≤ (4:ℝ)^3 by linarith [Real.pi_lt_four])
        (by norm_num : (0:ℝ) ≤ 1/3)
      rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 4)] at h
      norm_num at h
      linarith
    let K := (10:ℝ)^22*b^2
    have hK : 0 ≤ K := by dsimp [K]; positivity
    let C := 2*K*Real.exp (e[α,m])
    have hsum :
        (∑ i ∈ Finset.range (m+1),
          (3*Real.pi)^(1/3:ℝ)/2 * (P[α,i])^(2/3-2*α) * Real.exp (e[α,i])) ≤ b*C := by
      have hf (i : ℕ) (hi : i ∈ Finset.range (m+1)) :
          (3*Real.pi)^(1/3:ℝ)/2 * (P[α,i])^(2/3-2*α) * Real.exp (e[α,i]) ≤ C := by
        have him : i ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
        have hpw : (2:ℝ)^i ≤ 2^m := pow_le_pow_right₀ (by norm_num) him
        have hpn : (2:ℝ)^(i+1) ≤ 2^(m+1+1) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        have ho : P[α,i] ≤ K := (mul_le_mul_of_nonneg_left (sub_le_sub_right hpn 1)
          (by positivity : 0 ≤ (10:ℝ)^22*lambda α)).trans hP
        have hpp : (P[α,i])^(2/3-2*α) ≤ K := by
          apply le_trans _ ho
          simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (hlower i)
            (show (2/3:ℝ)-2*α ≤ 1 by linarith)
        have hE : Real.exp (e[α,i]) ≤ Real.exp (e[α,m]) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_right hpw 1) (by positivity))
        exact mul_le_mul (mul_le_mul hcoef hpp (Real.rpow_nonneg (by linarith [hlower i]) _) (by norm_num))
          hE (Real.exp_pos _).le (by positivity)
      calc
        _ ≤ ∑ i ∈ Finset.range (m+1), C := Finset.sum_le_sum hf
        _ = ((m+1:ℕ):ℝ)*C := by simp [nsmul_eq_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right hN (by dsimp [C]; positivity)
    have hdur : trialDuration α (m+1) ≤ K^8*Real.exp (-e[α,(m+1)]) := by
      change ((10:ℝ)^22*(lambda α*((2:ℝ)^(m+1+1)-1)))^8 * Real.exp (-e[α,(m+1)]) ≤ _
      have hL : ((10:ℝ)^22*(lambda α*((2:ℝ)^(m+1+1)-1))) = P[α,(m+1)] := by ring
      rw [hL]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith [hlower (m+1)]) hP _) (Real.exp_pos _).le
    have hs :
        0 ≤ ∑ i ∈ Finset.range (m+1),
          (3*Real.pi)^(1/3:ℝ)/2 * (P[α,i])^(2/3-2*α) * Real.exp (e[α,i]) := by
      apply Finset.sum_nonneg
      intro i _
      have hi : 0 ≤ P[α,i] := zero_le_one.trans (hlower i)
      positivity
    apply (mul_le_mul hdur hsum hs (by positivity)).trans_lt
    calc
      _ = 2*b*K^9*(Real.exp (-e[α,(m+1)])*Real.exp (e[α,m])) := by dsimp [C]; ring
      _ = 2*b*K^9*Real.exp (-b) := by
        rw [← Real.exp_add,hExp,show -(e[α,m]+b)+e[α,m] = -b by ring]
      _ < _ := coarse_exp_absorb hb

/-- The increase of the negative logarithm is the sum of the partial strain
integrals on the elapsed interval, with no endpoint differentiation. -/
theorem ringClock_log_increment_bounds {W : ℕ → ℝ → ℝ} {D : ℕ → ℝ} {n : ℕ} {σ s : ℝ}
    (hσ : 0 ≤ σ) (hσs : σ ≤ s) (hc : ∀ i < n, ContinuousOn (W i) (Icc 0 s))
    (hW : ∀ i < n, ∀ t ∈ Icc σ s, 0 ≤ -W i t/2 ∧ -W i t/2 ≤ D i) :
    0 ≤ -Real.log (ringClock W n s) + Real.log (ringClock W n σ) ∧
      -Real.log (ringClock W n s) + Real.log (ringClock W n σ) ≤
        (s-σ)*∑ i ∈ Finset.range n, D i := by
  have hints (i : ℕ) (hi : i ∈ Finset.range n) :
      IntervalIntegrable (W i) volume 0 σ ∧ IntervalIntegrable (W i) volume σ s := by
    have h := hc i (Finset.mem_range.mp hi)
    exact ⟨(h.mono (Icc_subset_Icc_right hσs)).intervalIntegrable_of_Icc hσ,
      (h.mono (Icc_subset_Icc_left hσ)).intervalIntegrable_of_Icc hσs⟩
  have heq : -Real.log (ringClock W n s) + Real.log (ringClock W n σ) =
      ∑ i ∈ Finset.range n, ∫ t in σ..s, -W i t/2 := by
    simp only [ringClock, Real.log_exp]
    have hsplit : (∑ i ∈ Finset.range n, ∫ t in 0..s, W i t) =
        ∑ i ∈ Finset.range n, ((∫ t in 0..σ, W i t)+(∫ t in σ..s, W i t)) :=
      Finset.sum_congr rfl (fun i h => (intervalIntegral.integral_add_adjacent_intervals (hints i h).1 (hints i h).2).symm)
    rw [hsplit, Finset.sum_add_distrib]
    simp_rw [intervalIntegral.integral_div, intervalIntegral.integral_neg, neg_div]
    rw [Finset.sum_neg_distrib, ← Finset.sum_div]
    ring
  rw [heq]
  refine ⟨Finset.sum_nonneg (fun i hi => intervalIntegral.integral_nonneg hσs
    (fun t ht => (hW i (Finset.mem_range.mp hi) t ht).1)),?_⟩
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  have h := intervalIntegral.integral_mono_on hσs ((hints i hi).2.neg.div_const 2)
    intervalIntegrable_const (fun t ht => (hW i (Finset.mem_range.mp hi) t ht).2)
  simpa only [intervalIntegral.integral_const,smul_eq_mul] using h

/-- Step 2c for any continuous signed family bounded by the individual
transported volume estimates on the elapsed interval. -/
theorem coarseClockStage_le {α : ℝ} (hp : 0 < α) (hα : α < 1/3)
    {T : WithTop ℝ} {J : ℝ → ℝ} {W : ℕ → ℝ → ℝ}
    (H : ThresholdClocks T J (fun i => ringClock W (i+1)))
    (n : ℕ) {σ s : ℝ} (hσ₀ : 0 ≤ σ)
    (hσ : stageLeft (thresholdStop α T (fun i => ringClock W (i+1))) n = (σ : WithTop ℝ))
    (hstage : (σ : WithTop ℝ) < thresholdStop α T (fun i => ringClock W (i+1)) n)
    (hσs : σ ≤ s) (hcap : s ≤ σ + trialDuration α n)
    (hc : ∀ i < n, ContinuousOn (W i) (Icc 0 s))
    (hW : ∀ i < n, ∀ t ∈ Icc σ s, 0 ≤ -W i t/2 ∧
      -W i t/2 ≤ (initialR α i)^(α-1) *
        (3*Real.pi*(initialR α i)^2*initialZ α i)^(1/3:ℝ) / 2) :
    lambda α*((2:ℝ)^n-1) ≤ -Real.log (ringClock W n s) ∧
      -Real.log (ringClock W n s) ≤ lambda α*((2:ℝ)^n-1) + ε := by
  have hentry : -Real.log (ringClock W n σ) = lambda α*((2:ℝ)^n-1) := by
    cases n with
    | zero => simp
    | succ i =>
      have hτ : thresholdStop α T (fun i => ringClock W (i+1)) i = (σ : WithTop ℝ) := hσ
      obtain ⟨t,_,ht,he⟩ := H.previous_clock_at_stop (lambda_pos α hp hα) (hτ.trans_lt hstage)
      have htσ : t = σ := WithTop.coe_eq_coe.mp (ht.symm.trans hτ)
      exact htσ ▸ he
  have hWi (i : ℕ) (hi : i < n) (t : ℝ) (ht : t ∈ Icc σ s) :
      0 ≤ -W i t/2 ∧ -W i t/2 ≤ (3*Real.pi)^(1/3:ℝ)/2 *
        (P[α,i])^(2/3-2*α) * Real.exp (e[α,i]) := by
    rw [← coarse_strain_scale_eq hp hα i]
    exact hW i hi t ht
  obtain ⟨hlo,hup⟩ := ringClock_log_increment_bounds hσ₀ hσs hc hWi
  rw [show Real.log (ringClock W n σ) = -(lambda α*((2:ℝ)^n-1)) by linarith only [hentry] ] at hlo hup
  have hsum : 0 ≤ ∑ i ∈ Finset.range n, (3*Real.pi)^(1/3:ℝ)/2 *
      (P[α,i])^(2/3-2*α) * Real.exp (e[α,i]) := by
    apply Finset.sum_nonneg
    intro i _
    have hpow : 1 ≤ (2:ℝ)^(i+1) := one_le_pow₀ (by norm_num)
    have hp₀ : 0 ≤ P[α,i] := mul_nonneg
      (mul_nonneg (by norm_num) (lambda_pos α hp hα).le) (sub_nonneg.mpr hpow)
    exact mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg hp₀ _)) (Real.exp_pos _).le
  have hstep := (mul_le_mul_of_nonneg_right (show s-σ ≤ trialDuration α n by linarith only [hcap])
    hsum).trans_lt (coarse_strain_duration_lt hp hα n)
  exact ⟨by linarith only [hlo], by linarith only [hup,hstep]⟩

/-- The rectangular carrier bounds the initial upper cylindrical volume. -/
theorem initialRingVolumeRadius_le_cubeRoot {α : ℝ} (χ : RingCutoff) (hp : 0 < α)
    (hα : α < 1/3) (n : ℕ) :
    transportedRingVolumeRadius α χ n ≤ (3*Real.pi*(initialR α n)^2*initialZ α n)^(1/3:ℝ) := by
  let R := initialR α n
  let Z := initialZ α n
  let A := upperRing α χ n
  let D : Set Plane := Icc R (2*R) ×ˢ Icc Z (2*Z)
  have hR : 0 < R := initialR_pos α hp hα n
  have hZ : 0 < Z := initialZ_pos α n
  have hsub : A ⊆ D := by
    intro p hp'
    obtain ⟨h1,h2⟩ := upperRing_radial_bounds hp hα hp'
    obtain ⟨h3,h4⟩ := upperRing_axial_bounds hp'
    exact ⟨⟨h1.le,h2.le⟩,⟨h3.le,h4.le⟩⟩
  have hI : IntegrableOn (Prod.fst : Plane → ℝ) D :=
    continuous_fst.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hpos : 0 ≤ᵐ[(volume : Measure Plane).restrict D] (Prod.fst : Plane → ℝ) := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure Plane)) (measurableSet_Icc.prod measurableSet_Icc)] with p hp'
    exact hR.le.trans hp'.1.1
  have h := setIntegral_mono_set hI hpos (Eventually.of_forall fun p hp' => hsub hp')
  have hD : (∫ p in D, p.1) = (3/2:ℝ)*R^2*Z := by
    unfold D
    rw [Measure.volume_eq_prod]
    have hProd := setIntegral_prod_mul (μ := volume) (ν := volume) (id : ℝ → ℝ) (fun _ : ℝ => (1:ℝ))
      (Icc R (2*R)) (Icc Z (2*Z))
    simp only [id_eq,mul_one] at hProd
    rw [hProd, integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (show R ≤ 2*R by linarith),
      ← intervalIntegral.integral_of_le (show Z ≤ 2*Z by linarith), integral_id, intervalIntegral.integral_const]
    simp only [smul_eq_mul, mul_one]
    ring
  have hcub : (((3:ℝ)*Real.pi*R^2*Z)^(1/3:ℝ))^3 = 3*Real.pi*R^2*Z := by
    rw [← Real.rpow_mul_natCast (by positivity)]
    norm_num
  apply le_of_pow_le_pow_left₀ (n := 3) (by decide) (by positivity)
  rw [transportedRingVolumeRadius_cube χ hp hα, hcub]
  refine (mul_le_mul_of_nonneg_left (h.trans_eq hD) (by positivity : 0 ≤ 2*Real.pi)).trans_eq ?_
  ring

private theorem coarse_axial_numerator_le (r z N : ℝ) (hz : 0 ≤ z) (hN : 0 ≤ N)
    (he : r^2+z^2 = N^2) : 3*z*r^2 ≤ (6/5:ℝ)*N^3 := by
  have hcube : (r^2+z^2)^3 = N^6 := by rw [he]; ring
  have h1 : 27*r^4*z^2 ≤ 4*N^6 := by
    nlinarith only [hcube, mul_nonneg (sq_nonneg (r^2-2*z^2))
      (show 0 ≤ 4*r^2+z^2 by positivity)]
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  nlinarith only [h1,pow_nonneg hN 6]

private theorem continuousOn_quadrant_axialKernel {B : Set Plane}
    (hz : ∀ p ∈ B, 0 < p.2) :
    ContinuousOn (fun p : Plane => axialKernel p.1 p.2) B := by
  unfold axialKernel
  apply (((continuousOn_const.mul (continuous_fst.pow 2).continuousOn).mul continuous_snd.continuousOn)).div
    (((continuous_fst.pow 2).add (continuous_snd.pow 2)).continuousOn.rpow_const
      (fun _ _ => Or.inr (by norm_num)))
  intro p hp
  exact (Real.rpow_pos_of_pos (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (hz p hp))) _).ne'

private theorem cylindrical_axial_integral_le {B : Set Plane} (hB : IsCompact B)
    (hquad : B ⊆ (Ioi (0:ℝ) ×ˢ Ioi (0:ℝ)))
    {a : ℝ} (ha : 0 < a) (hvolume : volume.real (reflectedCylindricalRing B) ≤ 2*a^3) :
    (∫ p in B, p.1*axialKernel p.1 p.2) ≤ a := by
  let S := reflectedCylindricalRing B
  let f := fun r z : ℝ => B.indicator (fun p => axialKernel p.1 p.2) (r,|z|)
  let F := fun x : Space => f (cylindricalRadius x) (x 2)
  let g := B.indicator (fun p : Plane => p.1*axialKernel p.1 p.2)
  let U : Set Plane := Ioi (0:ℝ) ×ˢ Ioi (0:ℝ)
  have hS : IsCompact S := isCompact_reflectedCylindricalRing hB
  obtain ⟨hi,hi'⟩ := inverseSquare_support_volume hS.measurableSet hS.measure_ne_top (0:Space) ha hvolume
  simp only [zero_sub,norm_neg] at hi hi'
  have hBz (p : Plane) (h : p ∈ B) : 0 < p.2 := (hquad h).2
  have hg : Integrable g := ((continuous_fst.continuousOn.mul
    (continuousOn_quadrant_axialKernel hBz)).integrableOn_compact hB).integrable_indicator hB.measurableSet
  have hF : Measurable F := by
    have hf : Measurable (fun p : Plane => axialKernel p.1 p.2) := by unfold axialKernel; fun_prop
    exact (hf.indicator hB.measurableSet).comp
      (cylindricalRadius_lipschitz.continuous.measurable.prodMk
        ((PiLp.continuous_apply 2 _ (2:Fin 3)).abs.measurable))
  have hpoint (x : Space) : 0 ≤ F x ∧ F x ≤
      (6/5:ℝ)*S.indicator (fun y : Space => (‖y‖^2)⁻¹) x := by
    by_cases hx : x ∈ S
    · have hp : (cylindricalRadius x, |x 2|) ∈ B := hx
      have hN : 0 < ‖x‖ := norm_pos_iff.mpr fun h => (hBz _ hp).ne' (by simp [h])
      have hsq : (cylindricalRadius x)^2 + |x 2|^2 = ‖x‖^2 := by
        simp [cylindricalRadius, Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _)),
          EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      have hb := coarse_axial_numerator_le _ _ _ (abs_nonneg _) hN.le hsq
      simp only [F,f,indicator_of_mem hp,indicator_of_mem hx,axialKernel,sq_abs]
      rw [← norm_pow_five_cylindrical x]
      refine ⟨by positivity,?_⟩
      apply (div_le_iff₀ (pow_pos hN 5)).mpr
      rw [show (6/5:ℝ)*(‖x‖^2)⁻¹*‖x‖^5 = (6/5:ℝ)*‖x‖^3 by field_simp]
      nlinarith only [hb]
    · have hx' : (cylindricalRadius x, |x 2|) ∉ B := hx
      simp [F,f,hx,hx']
  have hmajor := (hi.integrable_indicator hS.measurableSet).const_mul (6/5:ℝ)
  have hFi : Integrable F := hmajor.mono' hF.aestronglyMeasurable
    (.of_forall fun x => by rw [Real.norm_of_nonneg (hpoint x).1]; exact (hpoint x).2)
  have hraw := integral_mono_ae hFi hmajor (.of_forall fun x => (hpoint x).2)
  rw [integral_const_mul,integral_indicator hS.measurableSet] at hraw
  have hbound := hraw.trans (mul_le_mul_of_nonneg_left hi' (show 0 ≤ (6/5:ℝ) by norm_num))
  have heq : (∫ x, F x) = 4*Real.pi*(∫ p in B, p.1*axialKernel p.1 p.2) := by
    rw [show F = (fun x => f (cylindricalRadius x) (x 2)) from rfl, integral_cylindricalRadius_height_even hFi
      (fun r z => by simp [f])]
    congr 1
    have hgU : IntegrableOn g U := hg.integrableOn
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hgU
    have hiU : (∫ p in U, g p) = ∫ p in B, p.1*axialKernel p.1 p.2 := by
      rw [integral_indicator hB.measurableSet, Measure.restrict_restrict hB.measurableSet,
        inter_eq_left.mpr hquad]
    rw [← hiU, Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod_symm _ hgU]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro z hz
    apply setIntegral_congr_fun measurableSet_Ioi
    intro r _
    dsimp [f,g]
    rw [abs_of_pos hz]
    by_cases hb : (r,z) ∈ B <;> simp [hb]
  rw [heq] at hbound
  apply le_of_mul_le_mul_left _ (show 0 < 4*Real.pi by positivity)
  nlinarith only [hbound,mul_nonneg ha.le (show 0 ≤ Real.pi-3 by linarith [Real.pi_gt_three])]

/-- The axial strain of the transported ring has the volume bound with
coefficient one. The meridional Jacobian transports the initial density. -/
theorem labelStrain_transport_volume_le {α : ℝ} (χ : RingCutoff) (hp : 0 < α) (hα : α < 1/3)
    (n : ℕ) {φ : Plane → ℝ → Plane} (s : ℝ)
    (hd : ∀ Y ∈ upperRing α χ n, DifferentiableAt ℝ (φ · s) Y)
    (hinj : InjOn (φ · s) (upperRing α χ n))
    (hpos : ∀ Y ∈ upperRing α χ n, 0 < (φ Y s).1 ∧ 0 < (φ Y s).2)
    (hj : ∀ Y ∈ upperRing α χ n, (φ Y s).1*LinearMap.det (fderiv ℝ (φ · s) Y).toLinearMap = Y.1) :
    0 ≤ -labelStrain (ringMeasure α χ) φ n s ∧
      -labelStrain (ringMeasure α χ) φ n s ≤
        (initialR α n)^(α-1) * transportedRingVolumeRadius α χ n := by
  let A := upperRing α χ n
  let B := (φ · s) '' A
  let a := transportedRingVolumeRadius α χ n
  let Q := (initialR α n)^(α-1)
  let k := fun p : Plane => axialKernel p.1 p.2
  let w := ringSourceDensity α χ n
  have hA : IsCompact A := isCompact_upperRing χ n hp hα
  have hcont : ContinuousOn (φ · s) A := fun Y hY => (hd Y hY).continuousAt.continuousWithinAt
  have hB : IsCompact B := hA.image_of_continuousOn hcont
  have hquad : B ⊆ (Ioi (0:ℝ) ×ˢ Ioi (0:ℝ)) := by rintro _ ⟨Y,hY,rfl⟩; exact hpos Y hY
  have hk : ContinuousOn (fun Y => k (φ Y s)) A := (continuousOn_quadrant_axialKernel
    (fun p hp' => (hquad hp').2)).comp hcont (mapsTo_image _ _)
  have hwc : Continuous w := ((Real.continuous_rpow_const hp.le).comp continuous_fst).mul
    ((χ.smooth.continuous.comp (continuous_fst.div_const _)).mul (χ.smooth.continuous.comp (continuous_snd.div_const _)))
  have hkn (Y : Plane) (hY : Y ∈ A) : 0 ≤ k (φ Y s) := by
    have hz := (hpos Y hY).2
    dsimp [k,axialKernel]
    positivity
  have ha : 0 < a := transportedRingVolumeRadius_pos χ hp hα n
  have hQ : 0 ≤ Q := Real.rpow_nonneg (initialR_pos α hp hα n).le _
  have hvol : volume.real (reflectedCylindricalRing B) ≤ 2*a^3 := by
    rw [volumeReal_transported_reflectedRing χ hp hα n hd hinj hpos hj,
      transportedRingVolumeRadius_cube χ hp hα n]
    ring_nf
    rfl
  letI : (volume : Measure Plane).IsAddHaarMeasure := by rw [Measure.volume_eq_prod]; infer_instance
  have hchange : (∫ p in B, p.1*k p) = ∫ Y in A, Y.1*k (φ Y s) := by
    rw [integral_image_eq_integral_abs_det_fderiv_smul (volume : Measure Plane) hA.measurableSet
      (fun Y hY => (hd Y hY).hasFDerivAt.hasFDerivWithinAt) hinj (fun p => p.1*k p)]
    apply setIntegral_congr_fun hA.measurableSet
    intro Y hY
    have he := hj Y hY
    have hdet : 0 < LinearMap.det (fderiv ℝ (φ · s) Y).toLinearMap :=
      pos_of_mul_pos_right (show 0 < (φ Y s).1*LinearMap.det (fderiv ℝ (φ · s) Y).toLinearMap by
        rw [he]; exact hY.1) (hpos Y hY).1.le
    change |LinearMap.det (fderiv ℝ (φ · s) Y).toLinearMap| * ((φ Y s).1*k (φ Y s)) = _
    rw [abs_of_pos hdet, ← mul_assoc, mul_comm (LinearMap.det _), he]
  rw [labelStrain, neg_neg, integral_ringMeasure χ hp hα n]
  have heq : (∫ Y in A, -initialVorticity α χ Y.1 Y.2 * k (φ Y s)) =
      ∫ Y in A, w Y*k (φ Y s) := by
    apply setIntegral_congr_fun hA.measurableSet
    intro Y hY
    exact congrArg (· * k (φ Y s)) (ringSourceDensity_eq_neg_initialVorticity hp hα hY).symm
  change 0 ≤ (∫ Y in A, -initialVorticity α χ Y.1 Y.2*k (φ Y s)) ∧ _ ≤ Q*a
  rw [heq]
  constructor
  · apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem (μ := (volume : Measure Plane)) hA.measurableSet] with Y hY
    exact mul_nonneg (ringSourceDensity_nonneg hY) (hkn Y hY)
  · calc
      _ ≤ ∫ Y in A, Q*(Y.1*k (φ Y s)) := by
        apply setIntegral_mono_on ((hwc.continuousOn.mul hk).integrableOn_compact hA)
          ((continuousOn_const.mul (continuous_fst.continuousOn.mul hk)).integrableOn_compact hA)
          hA.measurableSet
        intro Y hY
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_right
          (ringSourceDensity_le_specific χ hp hα hY) (hkn Y hY)
      _ = Q*(∫ p in B, p.1*k p) := by rw [integral_const_mul,hchange]
      _ ≤ _ := mul_le_mul_of_nonneg_left (cylindrical_axial_integral_le hB hquad ha hvol) hQ

/-- The preceding ring clock is bounded throughout the classical slab ending
in the capped stage. The previous threshold supplies the entry value. -/
theorem euler_coarseClockStage_le {α : ℝ} (χ : RingCutoff) (hp : 0 < α) (hα : α < 1/3)
    (n : ℕ) {T : WithTop ℝ} {I : Set ℝ} {u₀ : Space → Space}
    {u : Space → ℝ → Space} {p : Space → ℝ → ℝ} {φ : Plane → ℝ → Plane}
    (he : ClassicalEulerOn α I u₀ u p) (hn : NoSwirlOn I u) (hf : IsMeridionalFlowOn I u φ)
    (H : ThresholdClocks T (meridionalClock φ) (nextLabelClock α χ φ))
    {σ s : ℝ} (hσ₀ : 0 ≤ σ) (hσs : σ ≤ s) (hI : Icc 0 s ⊆ I)
    (hplane : ∀ t ∈ Icc 0 s, ∀ r : ℝ, u (meridionalEmbedding (r,0)) t 2 = 0)
    (hσ : stageLeft (thresholdStop α T (nextLabelClock α χ φ)) n = (σ : WithTop ℝ))
    (hstage : (σ : WithTop ℝ) < thresholdStop α T (nextLabelClock α χ φ) n)
    (hcap : s ≤ σ + trialDuration α n) :
    ∀ t ∈ Icc 0 s, -Real.log (ringClock (labelStrain (ringMeasure α χ) φ) n t) ≤
      lambda α*((2:ℝ)^n-1) + ε := by
  let W := labelStrain (ringMeasure α χ) φ
  have hpos (Y : Plane) (hY₀ : 0 < Y.1) (hY₁ : 0 < Y.2) (t : ℝ) (ht : t ∈ Icc 0 s) :=
    meridionalFlow_positive_quadrant he hn hf hI hplane ht hY₀ hY₁
  have hcontin (i : ℕ) : ContinuousOn (W i) (Icc 0 s) :=
    (labelStrain_continuousOn_interval χ hp hα i (meridionalFlow_joint_continuous he hf hI)
      (fun Y hY₀ hY₁ t ht => (hpos Y hY₀ hY₁ t ht).2)).2
  obtain ⟨c,hc,hsep⟩ := meridionalFlow_uniform_separation he hf hI
  have hstrain (i : ℕ) (t : ℝ) (ht : t ∈ Icc 0 s) :
      0 ≤ -W i t ∧ -W i t ≤ (initialR α i)^(α-1) * transportedRingVolumeRadius α χ i := by
    have hinj : Function.Injective (φ · t) := by
      intro x y hxy
      have h := hsep t ht x y
      rw [show φ x t = φ y t from hxy,sub_self,norm_zero] at h
      exact sub_eq_zero.mp (norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right h hc))
    exact labelStrain_transport_volume_le χ hp hα i t
      (fun y _ => (hf.2.1 t (hI ht)).differentiable one_ne_zero y) hinj.injOn
      (fun y hY => hpos y hY.1 hY.2.1 t ht) (fun y _ => euler_meridional_volume he hn hf hI y ht)
  have hend := (coarseClockStage_le hp hα (W := W) H n hσ₀ hσ hstage hσs hcap
    (fun i _ => hcontin i) (fun i _ t ht => by
      have h := hstrain i t ⟨hσ₀.trans ht.1,ht.2⟩
      have hQ := Real.rpow_nonneg (initialR_pos α hp hα i).le (α-1)
      have hbound := h.2.trans (mul_le_mul_of_nonneg_left
        (initialRingVolumeRadius_le_cubeRoot χ hp hα i) hQ)
      exact ⟨div_nonneg h.1 (by norm_num),div_le_div_of_nonneg_right hbound (by norm_num)⟩)).2
  intro t ht
  apply le_trans _ hend
  apply neg_le_neg
  have h := ringClock_le_earlier (W := W) (k := n) ht.1 ht.2 (fun i _ => hcontin i)
    (fun i _ r hr => neg_nonneg.mp (hstrain i r ⟨ht.1.trans hr.1,hr.2⟩).1)
  exact Real.log_le_log (ringClock_pos W n s) h

/-- The coarse-clock bound for an Euler family with the transported vorticity
representation used to construct the threshold clocks. -/
theorem euler_coarseClockStage_le_of_transport {α : ℝ} (χ : RingCutoff) (hp : 0 < α) (hα : α < 1/3)
    (n : ℕ) {T : WithTop ℝ} {I : Set ℝ} {u : Space → ℝ → Space} {p : Space → ℝ → ℝ}
    {φ : Plane → ℝ → Plane} {q : ℝ → ℝ → ℝ → ℝ}
    (hI : ∀ b : ℝ, (b : WithTop ℝ) < T → Icc 0 b ⊆ I)
    (htime : ∀ t ∈ I, 0 ≤ t ∧ (t : WithTop ℝ) < T)
    (he : ClassicalEulerOn α I (initialVelocity α χ) u p) (hn : NoSwirlOn I u)
    (hf : IsMeridionalFlowOn I u φ)
    (htp : ∀ t ∈ I, ∀ Y ∈ Ioi (0:ℝ) ×ˢ Ioi (0:ℝ),
      q t (φ Y t).1 (φ Y t).2 = (φ Y t).1/Y.1*initialVorticity α χ Y.1 Y.2)
    (hrep : ∀ t ∈ I, (u · t) = fun x => (4*Real.pi)⁻¹ • ∫ y, biotIntegrand (azimuthalVorticity (q t)) x y)
    (hq : ∀ t ∈ I, Measurable (Function.uncurry (q t)) ∧ Continuous (azimuthalVorticity (q t)) ∧
      HasCompactSupport (azimuthalVorticity (q t)) ∧ (∀ r z, q t r (-z) = -q t r z) ∧
      ∃ H : ℝ, 0 ≤ H ∧ ∀ x y, ‖azimuthalVorticity (q t) x - azimuthalVorticity (q t) y‖ ≤ H * ‖x-y‖^α)
    {σ s : ℝ} (hσ₀ : 0 ≤ σ) (hs : (s : WithTop ℝ) < T) (hσs : σ < s)
    (hσ : stageLeft (thresholdStop α T (nextLabelClock α χ φ)) n = (σ : WithTop ℝ))
    (hstop : (s : WithTop ℝ) ≤ thresholdStop α T (nextLabelClock α χ φ) n)
    (hcap : s ≤ σ + trialDuration α n) :
    ∀ t ∈ Icc 0 s, -Real.log (ringClock (labelStrain (ringMeasure α χ) φ) n t) ≤
      lambda α*((2:ℝ)^n-1) + ε := by
  have H := euler_thresholdClocks χ hp hα I hI htime he hn hf htp hrep hq
  have hplane (t : ℝ) (ht : t ∈ Icc 0 s) (r : ℝ) : u (meridionalEmbedding (r,0)) t 2 = 0 := by
    obtain ⟨_,hc,hsp,hod,_⟩ := hq t (hI s hs ht)
    change (u · t) _ 2 = 0
    rw [hrep t (hI s hs ht)]
    exact biotSavart_equatorial_zero hc hsp hod r
  exact euler_coarseClockStage_le χ hp hα n he hn hf H hσ₀ hσs.le (hI s hs) hplane hσ
    ((WithTop.coe_lt_coe.mpr hσs).trans_le hstop) hcap

end
end EulerBlowup
