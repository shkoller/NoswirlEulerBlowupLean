import EulerBlowup.ThinCylinderVelocity
import EulerBlowup.ExponentialMargin
import EulerBlowup.MovingRingVelocity
import EulerBlowup.VerticalPairContinuity

/-! The self-induced radial and axial velocities before the first radial threshold. -/
namespace EulerBlowup
open Set MeasureTheory Real Filter
noncomputable section
local notation "Plane" => ℝ × ℝ
local notation "Upper" => SProd.sprod (Ioi (0:ℝ)) (Ioi (0:ℝ))

theorem initial_radius_before_threshold {α : ℝ} (hp : 0<α) (hα : α<1/3) (n : ℕ) :
    let b := lambda α*((2:ℝ)^n-1)
    initialR α n ≤ initialZ α n*exp (-3*b) ∧ initialR α n^α ≤ exp (-(1-beta α)*b) := by
  let b := lambda α*((2:ℝ)^n-1)
  have hβ := beta_pos α hα
  have hl := lambda_pos α hp hα
  have hβ₁ : beta α ≤ 1 := by unfold beta; linarith
  have hl₁ : 1 ≤ lambda α := by linarith [beta_mul_lambda_ge α hp hα,mul_le_of_le_one_left hl.le hβ₁]
  have h2 : 1 ≤ (2:ℝ)^(n+1)-1 := by rw [pow_succ];linarith [one_le_pow₀ (n:=n) (by norm_num : (1:ℝ)≤2)]
  have hP := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num : (1:ℝ)≤10^22) hl₁) h2
  have hR : initialR α n ≤ initialZ α n*exp (-3*b) := by
    unfold initialR
    rw [show -(3*lambda α)*((2:ℝ)^n-1) = -3*b by dsimp [b]; ring]
    exact div_le_self (by positivity [initialZ_pos α n]) (one_le_pow₀ hP)
  refine ⟨hR,(rpow_le_rpow (initialR_pos α hp hα n).le hR hp.le).trans_eq ?_⟩
  rw [mul_rpow (initialZ_pos α n).le (exp_pos _).le,initialZ_rpow α hp,←exp_mul,←exp_add]
  congr 1
  dsimp [b,beta]
  ring

private theorem early_duration_small {α t : ℝ} (hp : 0<α) (hα : α<1/3) (n : ℕ)
    (ht : t ≤ 2*((10:ℝ)^22*lambda α)^8) :
    t*(32*exp (-2*beta α*(lambda α*((2:ℝ)^(n+1)-1)))) < exp (-110:ℝ) := by
  let b := lambda α*((2:ℝ)^(n+1)-1)
  let c := 2*beta α*b
  have hL := lambda_pos α hp hα
  have hβ := beta_pos α hα
  have hp2 : 1 ≤ (2:ℝ)^(n+1)-1 := by rw [pow_succ];linarith [one_le_pow₀ (n:=n) (by norm_num : (1:ℝ)≤2)]
  have hb : lambda α ≤ b := le_mul_of_one_le_right hL.le hp2
  have hcβ : beta α*lambda α ≤ c := by dsimp [c]; linarith [mul_le_mul_of_nonneg_left hb hβ.le,mul_pos hβ (hL.trans_le hb)]
  have hc : 76800 ≤ c := (beta_mul_lambda_ge α hp hα).trans hcβ
  have hc1 : 1 ≤ c := by linarith
  have hL' : lambda α ≤ (beta α*lambda α)^2 := by
    have h := stage_polynomial_scale_lt hp hα 0
    norm_num at h
    linarith
  have hLbound := hL'.trans (pow_le_pow_left₀ (mul_nonneg hβ.le hL.le) hcβ 2)
  have htime := ht.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity : 0 ≤ (10:ℝ)^22*lambda α)
    (mul_le_mul_of_nonneg_left hLbound (by norm_num : (0:ℝ)≤10^22)) 8) (by norm_num))
  have hcpos : 0 < c := by linarith
  change t*(32*exp (-2*beta α*b)) < _
  rw [show -2*beta α*b = -c by dsimp [c]; ring]
  calc _ ≤ (2*((10:ℝ)^22*c^2)^8)*(32*exp (-c)) := mul_le_mul_of_nonneg_right htime (by positivity)
       _ = (64*(10:ℝ)^176)*c^16*exp (-c) := by ring
       _ ≤ (10:ℝ)^1100*c^150*exp (-c/3) := by
         have hnum : 64*(10:ℝ)^176 ≤ 10^1100 := by
           calc _ ≤ 10^2*(10:ℝ)^176 := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
                _ = (10:ℝ)^178 := by rw [←pow_add]
                _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by norm_num)
         exact mul_le_mul (mul_le_mul hnum (pow_le_pow_right₀ hc1 (by norm_num : 16≤150)) (by positivity) (by positivity))
           (exp_le_exp.mpr (by linarith)) (exp_pos _).le (by positivity)
       _ < _ := (exponential_error_absorption hc).1.trans (exponential_error_absorption hc).2.1

/-- The norm estimate for the full velocity controls both components. The axial
bound gains eleven powers of exp(−βb) at the last permitted clock value. -/
theorem early_cylinder_weighted_velocity {α : ℝ} (χ : RingCutoff) (hp : 0<α) (hα : α<1/3)
    {φ : Plane → Plane} {q : ℝ → ℝ → ℝ} (n : ℕ) (hφ : ContinuousOn φ (upperRing α χ n))
    (hc : Continuous (azimuthalVorticity q)) (hs : HasCompactSupport (azimuthalVorticity q))
    (ho : ∀ r z, q r (-z) = -q r z) (hpos : ∀ Y∈upperRing α χ n, 0 < (φ Y).1 ∧ 0 < (φ Y).2)
    (ht : ∀ Y∈upperRing α χ n, q (φ Y).1 (φ Y).2 = (φ Y).1/Y.1*initialVorticity α χ Y.1 Y.2)
    {J : ℝ} (hJ : 0<J) (hclock : -log J ≤ (1-3*beta α)*(lambda α*((2:ℝ)^n-1)))
    (hr : ∀ Y∈upperRing α χ n, J*(φ Y).1 ≤ 4*initialR α n) (x : Space) :
    let b := lambda α*((2:ℝ)^n-1)
    let V := ‖transportedRingVelocity α χ φ q n x‖
    J*V ≤ 32*exp (-2*beta α*b)*initialR α n ∧
      J⁻¹^2*V ≤ 32*exp (-11*beta α*b)*initialZ α n := by
  let b := lambda α*((2:ℝ)^n-1)
  let R := initialR α n
  let Z := initialZ α n
  let V := ‖transportedRingVelocity α χ φ q n x‖
  have hR : 0<R := initialR_pos α hp hα n
  have hZ : 0<Z := initialZ_pos α n
  have hρ : 0 < 4*R/J := by positivity
  have H := transportedRingVelocity_cylinder_quadratic χ hp hα n hφ hc hs ho hpos ht hρ
    (fun y hy => (le_div_iff₀ hJ).mpr (by simpa only [mul_comm J] using hr y hy)) x
  have hi : J⁻¹ ≤ exp ((1-3*beta α)*b) := by
    rw [←exp_log (inv_pos.mpr hJ),Real.log_inv]; exact exp_le_exp.mpr hclock
  have hV : V ≤ 32*(J⁻¹)^2*R^α*R := by
    apply H.trans_eq
    change 2*(4*R/J)^2*R^(α-1) = _
    rw [rpow_sub_one hR.ne'];field_simp;ring
  obtain ⟨h₁,h₂⟩ := initial_radius_before_threshold hp hα n
  constructor
  · calc J*V ≤ J*(32*(J⁻¹)^2*R^α*R) := mul_le_mul_of_nonneg_left hV hJ.le
         _ = 32*(J⁻¹*R^α)*R := by field_simp
         _ ≤ 32*(exp ((1-3*beta α)*b)*exp (-(1-beta α)*b))*R :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul hi h₂ (rpow_nonneg hR.le _) (exp_pos _).le) (by norm_num)) hR.le
         _ = _ := by rw [←exp_add]; congr 3; ring
  · calc J⁻¹^2*V ≤ J⁻¹^2*(32*(J⁻¹)^2*R^α*R) := mul_le_mul_of_nonneg_left hV (sq_nonneg _)
         _ = 32*((J⁻¹)^4*R^α)*R := by ring
         _ ≤ 32*((exp ((1-3*beta α)*b))^4*exp (-(1-beta α)*b))*(Z*exp (-3*b)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_left₀ (inv_nonneg.mpr hJ.le) hi 4)
              h₂ (rpow_nonneg hR.le _) (by positivity)) (by norm_num)) h₁ hR.le (by positivity)
         _ = _ := by
           rw [←exp_nat_mul,←exp_add];push_cast
           rw [show 32*exp (4*((1-3*beta α)*b)+ -(1-beta α)*b)*(Z*exp (-3*b)) =
               32*(exp (4*((1-3*beta α)*b)+ -(1-beta α)*b)*exp (-3*b))*Z by ring,←exp_add]
           congr 3;ring

/-- Up to the clock threshold, the total self-induced velocity has strictly
small radial and axial integrals in the respective hyperbolic coordinates. -/
theorem euler_early_cylinder_integrals {α t₀ : ℝ} (χ : RingCutoff) (hp : 0<α) (hα : α<1/3)
    (n : ℕ) {I : Set ℝ} {u₀ : Space → Space} {u : Space → ℝ → Space} {p : Space → ℝ → ℝ}
    {φ : Plane → ℝ → Plane} {q : ℝ → ℝ → ℝ → ℝ}
    (he : ClassicalEulerOn α I u₀ u p) (hn : NoSwirlOn I u) (hf : IsMeridionalFlowOn I u φ)
    (hI : Icc 0 t₀ ⊆ I)
    (hrep : ∀ t∈Icc 0 t₀, (u · t) = fun x => (4*π)⁻¹ • ∫ y, biotIntegrand (azimuthalVorticity (q t)) x y)
    (hq : ∀ t∈Icc 0 t₀, Continuous (azimuthalVorticity (q t)) ∧ HasCompactSupport (azimuthalVorticity (q t)) ∧ ∀ r z, q t r (-z) = -q t r z)
    (ht : ∀ t∈Icc 0 t₀, ∀ Y∈Upper, q t (φ Y t).1 (φ Y t).2 = (φ Y t).1/Y.1*initialVorticity α χ Y.1 Y.2)
    (hcap : t₀ ≤ 2*((10:ℝ)^22*lambda α)^8)
    (hj : ∀ t∈Icc 0 t₀, -log (ringClock (labelStrain (ringMeasure α χ) φ) (n+1) t) ≤
      (1-3*beta α)*(lambda α*((2:ℝ)^(n+1)-1)))
    (hr : ∀ t∈Icc 0 t₀, ∀ Y∈upperRing α χ (n+1),
      ringClock (labelStrain (ringMeasure α χ) φ) (n+1) t * (φ Y t).1 ≤ 4*initialR α (n+1))
    (Y : Plane) {s : ℝ} (hs : s∈Icc 0 t₀) :
    let J := ringClock (labelStrain (ringMeasure α χ) φ) (n+1)
    let V := fun t => ‖transportedRingVelocity α χ (φ · t) (q t) (n+1) (meridionalEmbedding (φ Y t))‖
    IntervalIntegrable (fun t => J t * V t) volume 0 s ∧
    IntervalIntegrable (fun t => (J t)⁻¹^2 * V t) volume 0 s ∧
    (∫ t in (0:ℝ)..s, J t * V t) < exp (-110) * initialR α (n+1) ∧
    (∫ t in (0:ℝ)..s, (J t)⁻¹^2 * V t) < exp (-110) * initialZ α (n+1) := by
  let K := Icc (0:ℝ) t₀
  let J := ringClock (labelStrain (ringMeasure α χ) φ) (n+1)
  let V := fun t => ‖transportedRingVelocity α χ (φ · t) (q t) (n+1) (meridionalEmbedding (φ Y t))‖
  let b := lambda α*((2:ℝ)^(n+1)-1)
  let C := 32*exp (-2*beta α*b)
  have hC : 0≤C := by dsimp [C];positivity
  have hsub : Icc 0 s ⊆ K := Icc_subset_Icc_right hs.2
  have hplane (t : ℝ) (h : t∈K) (r : ℝ) : u (meridionalEmbedding (r,0)) t 2=0 := by
    change (u · t) _ 2=0
    rw [hrep t h];exact biotSavart_equatorial_zero (hq t h).1 (hq t h).2.1 (hq t h).2.2 r
  have geom (t : ℝ) (h : t∈K) := meridionalFlow_image he hn hf h.1 ((Icc_subset_Icc_right h.2).trans hI)
    (fun p hp' => hplane p (Icc_subset_Icc_right h.2 hp'))
  have hJ : ContinuousOn J K := ringClock_continuousOn_slab (fun i _ =>
    (labelStrain_continuousOn_interval χ hp hα i (meridionalFlow_joint_continuous he hf hI)
      (fun y hr hz t h => ((geom t h).2.2.mapsTo (show y∈Upper from ⟨hr,hz⟩)).2)).2)
  obtain ⟨F,hF,heq⟩ := measurable_transportedVelocity_on_slab χ hp hα (n+1) he hf hI hrep
    (fun t h => ⟨(hq t h).1,(hq t h).2.1⟩)
  have hV : AEStronglyMeasurable V (volume.restrict (Icc 0 s)) :=
    ((hF.comp (measurable_id.prodMk measurable_const)).norm.aestronglyMeasurable).congr
      ((ae_restrict_mem measurableSet_Icc).mono (fun t ht' => congrArg norm (heq t (hsub ht') Y)))
  have hpoint (t : ℝ) (h : t∈K) := early_cylinder_weighted_velocity χ hp hα (n+1)
    (hf.2.1 t (hI h)).continuous.continuousOn (hq t h).1 (hq t h).2.1 (hq t h).2.2
    (fun y hy => (geom t h).2.2.mapsTo ⟨hy.1,hy.2.1⟩) (fun y hy => ht t h y ⟨hy.1,hy.2.1⟩)
    (ringClock_pos _ _ t) (hj t h) (hr t h) (meridionalEmbedding (φ Y t))
  have hb : 0≤b := mul_nonneg (lambda_pos α hp hα).le (sub_nonneg.mpr (one_le_pow₀ (by norm_num)))
  have hsm : s*C < exp (-110) := early_duration_small hp hα n (hs.2.trans hcap)
  have aux (g : ℝ → ℝ) (hg : ContinuousOn g K) (hg₀ : ∀ t∈K, 0≤g t) {a : ℝ} (ha : 0<a)
      (H : ∀ t∈K, g t*V t ≤ C*a) :
      IntervalIntegrable (fun t => g t*V t) volume 0 s ∧
        (∫ t in (0:ℝ)..s, g t*V t) < exp (-110)*a := by
    have hi : IntervalIntegrable (fun t => g t*V t) volume 0 s := by
      apply (intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mpr
      apply (integrableOn_const (μ := volume) (measure_Icc_lt_top (a:=0) (b:=s)).ne (C:=C*a)).mono'
        (((hg.mono hsub).aestronglyMeasurable measurableSet_Icc).mul hV)
      apply (ae_restrict_mem measurableSet_Icc).mono
      intro t h
      change ‖g t*V t‖ ≤ C*a
      rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hg₀ t (hsub h)) (norm_nonneg _))]
      exact H t (hsub h)
    have h := intervalIntegral.integral_mono_on hs.1 hi (intervalIntegrable_const (c:=C*a)) (fun t h => H t (hsub h))
    rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul,←mul_assoc] at h
    exact ⟨hi,h.trans_lt (mul_lt_mul_of_pos_right hsm ha)⟩
  have rad := aux J hJ (fun t _ => (ringClock_pos _ _ t).le) (initialR_pos α hp hα (n+1)) (fun t h => (hpoint t h).1)
  have ax := aux (fun t => (J t)⁻¹^2) ((hJ.inv₀ (fun t _ => (ringClock_pos _ _ t).ne')).pow 2)
    (fun t _ => sq_nonneg _) (initialZ_pos α (n+1)) (fun t h => (hpoint t h).2.trans (by
      apply mul_le_mul_of_nonneg_right _ (initialZ_pos _ _).le
      apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ)≤32)
      exact exp_le_exp.mpr (by dsimp [b] at *; linarith only [mul_nonneg (beta_pos α hα).le hb])))
  exact ⟨rad.1,ax.1,rad.2,ax.2⟩

end
end EulerBlowup
