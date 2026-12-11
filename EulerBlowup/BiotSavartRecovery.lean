import EulerBlowup.CurlRegularity
import EulerBlowup.RecoveryHarmonic
import EulerBlowup.TransportedVolume
import EulerBlowup.InitialVelocityRegularity

/-! Recovery of a finite-energy Euler velocity from its compact vorticity. -/
namespace EulerBlowup
open MeasureTheory Filter Set
open scoped Topology

noncomputable section

/-- A continuously differentiable solenoidal, irrotational field of finite
energy vanishes at every point. -/
theorem eq_zero_of_curl_div_memLp_two {v : Space → Space}
    (hv : ContDiff ℝ 1 v) (h₂ : MemLp v 2 volume)
    (hdiv : ∀ x, LinearMap.trace ℝ Space (fderiv ℝ v x).toLinearMap = 0)
    (hcurl : velocityCurl v = 0) : v = 0 := by
  have hi (i : Fin 3) : MemLp (fun x => v x i) 2 volume :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' h₂
  have hz (i : Fin 3) := weaklyHarmonic_eq_zero_of_memLp_two
    ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hv.continuous) (hi i)
    (fun _ hψ hs => weak_laplacian_eq_zero_of_curl_div hv hdiv hcurl i hψ hs)
  ext x i
  exact congrFun (hz i) x

/-- On three-space the divergence and curl determine a finite-energy C¹ field. -/
theorem eq_of_div_curl_memLp_two {v w : Space → Space}
    (hv : ContDiff ℝ 1 v) (hw : ContDiff ℝ 1 w) (h₂ : MemLp v 2 volume)
    (hw₂ : MemLp w 2 volume)
    (hdiv : ∀ x, (fderiv ℝ v x).trace ℝ Space = (fderiv ℝ w x).trace ℝ Space)
    (hcurl : velocityCurl v = velocityCurl w) : v = w := by
  have hD (x : Space) : fderiv ℝ (v-w) x = fderiv ℝ v x-fderiv ℝ w x :=
    fderiv_sub (hv.differentiable one_ne_zero x) (hw.differentiable one_ne_zero x)
  have hsubdiv (x : Space) : LinearMap.trace ℝ Space (fderiv ℝ (v-w) x).toLinearMap = 0 := by
    rw [hD]
    change LinearMap.trace ℝ Space ((fderiv ℝ v x).toLinearMap-(fderiv ℝ w x).toLinearMap) = 0
    rw [map_sub,hdiv x,sub_self]
  have hsubcurl : velocityCurl (v-w) = 0 := by
    have he : velocityCurl (v-w) = velocityCurl v-velocityCurl w := by
      ext x i
      simp [velocityCurl,hD,PiLp.sub_apply]
      ring
    rw [he,hcurl,sub_self]
  exact sub_eq_zero.mp (eq_zero_of_curl_div_memLp_two (hv.sub hw) (h₂.sub hw₂) hsubdiv hsubcurl)

/-- For the classical solution class, overlap uniqueness is equivalent to
equality of the physical curls throughout each common interval. -/
theorem ClassicalEulerOn.uniqueVelocityOnOverlap_iff_curl {α T : ℝ}
    {u₀ : Space → Space} {u : Space → ℝ → Space} {p : Space → ℝ → ℝ}
    (hu : ClassicalEulerOn α (Ico 0 T) u₀ u p) :
    UniqueVelocityOnOverlap α T u₀ u ↔
      ∀ (S : ℝ) (v : Space → ℝ → Space) (q : Space → ℝ → ℝ), 0 < S →
        ClassicalEulerOn α (Ico 0 S) u₀ v q → ∀ t ∈ Ico 0 (min S T),
          velocityCurl (v · t) = velocityCurl (u · t) := by
  constructor
  · intro unique S v q hS hv t ht
    exact congrArg velocityCurl (funext fun x => unique S v q hS hv x ht)
  · intro curls S v q hS hv x t ht
    have hs := (Ico_subset_Ico_right (min_le_left S T)) ht
    have ht' := (Ico_subset_Ico_right (min_le_right S T)) ht
    obtain ⟨regV,energyV⟩ := hv.space_regular t hs
    obtain ⟨regU,energyU⟩ := hu.space_regular t ht'
    exact congrFun (eq_of_div_curl_memLp_two regV.1 regU.1 energyV energyU
      (fun y => (hv.divergence_free t hs y).trans (hu.divergence_free t ht' y).symm)
      (curls S v q hS hv t ht)) x

/-- An absolutely integrable compact source supplies inverse-square decay
of its Biot–Savart velocity outside twice its support radius. -/
theorem biotSavart_inverse_square_bound {ω : Space → Space}
    (hc : Continuous ω) (hs : HasCompactSupport ω)
    {R : ℝ} (hR : 0 < R) (hrad : ∀ y, ω y ≠ 0 → ‖y‖ ≤ R)
    (x : Space) (hx : 2*R ≤ ‖x‖) :
    ‖(4*Real.pi)⁻¹ • ∫ y, biotIntegrand ω x y‖ ≤
      (4*‖(4*Real.pi)⁻¹‖*(∫ y, ‖ω y‖)) * (‖x‖^2)⁻¹ := by
  have hx₀ : 0 < ‖x‖ := (by positivity : 0 < 2*R).trans_le hx
  let A := 4*(‖x‖^2)⁻¹
  have hi := (hc.integrable_of_hasCompactSupport (μ := volume) hs).norm.const_mul A
  have hb (y : Space) : ‖biotIntegrand ω x y‖ ≤ A*‖ω y‖ := by
    by_cases hy : ω y = 0
    · simp [biotIntegrand,hy,cartesianCross]
    · have hxy : ‖x‖/2 ≤ ‖x-y‖ := by
        have h := norm_add_le (x-y) y
        rw [sub_add_cancel] at h
        linarith only [h,hrad y hy,hx]
      refine (biotIntegrand_norm_le ω x y).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      have hh := (inv_le_inv₀ (sq_pos_of_pos ((half_pos hx₀).trans_le hxy))
        (sq_pos_of_pos (half_pos hx₀))).mpr (pow_le_pow_left₀ (half_pos hx₀).le hxy 2)
      refine hh.trans_eq ?_
      dsimp [A]
      field_simp [hx₀.ne']; ring
  rw [norm_smul]
  refine (mul_le_mul_of_nonneg_left (norm_integral_le_of_norm_le hi (Eventually.of_forall hb))
    (norm_nonneg _)).trans_eq ?_
  rw [integral_const_mul]
  dsimp [A]
  ring

/-- Every continuous compact source gives a finite-energy Biot–Savart velocity. -/
theorem biotSavart_memLp_two {ω : Space → Space} (hc : Continuous ω) (hs : HasCompactSupport ω) :
    MemLp (fun x : Space => (4*Real.pi)⁻¹ • ∫ y, biotIntegrand ω x y) 2 volume := by
  let u := fun x : Space => (4*Real.pi)⁻¹ • ∫ y, biotIntegrand ω x y
  have hmeas : AEStronglyMeasurable u volume :=
    (measurable_const.smul (biotIntegrand_measurable hc).stronglyMeasurable.integral_prod_right'.measurable).aestronglyMeasurable
  obtain ⟨M,hM⟩ := hs.isCompact.exists_bound_of_continuousOn continuous_id.continuousOn
  let R := max 1 M
  have hR : 0 < R := one_pos.trans_le (le_max_left ..)
  have hrad (y : Space) (hy : ω y ≠ 0) : ‖y‖ ≤ R :=
    (hM y ((subset_tsupport _) hy)).trans (le_max_right ..)
  obtain ⟨B,hB⟩ := biotIntegrand_integral_bounded hc hs
  let B₀ := ‖(4*Real.pi)⁻¹‖*B
  have hB₀ (x : Space) : ‖u x‖ ≤ B₀ := by
    change ‖(4*Real.pi)⁻¹ • ∫ y, biotIntegrand ω x y‖ ≤ B₀
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hB x) (norm_nonneg _)
  let C := 4*‖(4*Real.pi)⁻¹‖*(∫ y, ‖ω y‖)
  let ball := Metric.closedBall (0:Space) (2*R)
  have hball : Integrable (ball.indicator (fun _ : Space => B₀^2)) :=
    (integrableOn_const (measure_closedBall_lt_top.ne)).integrable_indicator
      Metric.isClosed_closedBall.measurableSet
  have hout := (integrable_exterior_inverse_fourth (A := 2*R) (by positivity)).const_mul (C^2)
  apply (memLp_two_iff_integrable_sq_norm hmeas).2
  apply (hball.add hout).mono' (hmeas.norm.pow 2)
  apply Eventually.of_forall
  intro x
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  change ‖u x‖^2 ≤ ball.indicator (fun _ => B₀^2) x+C^2*(if 2*R < ‖x‖ then (‖x‖^4)⁻¹ else 0)
  by_cases hx : ‖x‖ ≤ 2*R
  · have hm : x ∈ ball := by simpa only [ball,Metric.mem_closedBall,dist_zero_right] using hx
    simp only [indicator_of_mem hm,if_neg (not_lt.mpr hx),mul_zero,add_zero]
    exact pow_le_pow_left₀ (norm_nonneg _) (hB₀ x) 2
  · have hm : x ∉ ball := by simpa only [ball,Metric.mem_closedBall,dist_zero_right] using hx
    have hlt := lt_of_not_ge hx
    simp only [indicator_of_notMem hm,if_pos hlt,zero_add]
    refine (pow_le_pow_left₀ (norm_nonneg _) (biotSavart_inverse_square_bound hc hs hR hrad x hlt.le) 2).trans_eq ?_
    change (C*(‖x‖^2)⁻¹)^2 = C^2*(‖x‖^4)⁻¹
    rw [mul_pow]
    congr 1
    calc
      (((‖x‖^2)⁻¹)^2) = ((‖x‖^2)^2)⁻¹ := inv_pow _ _
      _ = _ := by simp only [← pow_mul,Nat.reduceMul]

/-- The Biot–Savart integral recovers any C¹ finite-energy velocity with
the same compact Hölder azimuthal vorticity and zero divergence. -/
theorem biotSavart_recovery {v : Space → Space} {q : ℝ → ℝ → ℝ} {α H : ℝ}
    (hα : 0 < α) (hα₁ : α < 1) (hv : ContDiff ℝ 1 v) (h₂ : MemLp v 2 volume)
    (hdiv : ∀ x, LinearMap.trace ℝ Space (fderiv ℝ v x).toLinearMap = 0)
    (hcurl : velocityCurl v = azimuthalVorticity q)
    (hc : Continuous (azimuthalVorticity q)) (hs : HasCompactSupport (azimuthalVorticity q))
    (hH : 0 ≤ H) (hh : ∀ x y, ‖azimuthalVorticity q x-azimuthalVorticity q y‖ ≤ H*‖x-y‖^α) :
    v = fun x => (4*Real.pi)⁻¹ • ∫ y, biotIntegrand (azimuthalVorticity q) x y := by
  let w := fun x : Space => (4*Real.pi)⁻¹ • ∫ y, biotIntegrand (azimuthalVorticity q) x y
  have hw : ContDiff ℝ 1 w := (biotSavart_holderVelocity hα hα₁ hc hs hH hh).1
  have hw₂ : MemLp w 2 volume := biotSavart_memLp_two hc hs
  have hwp : w = velocityCurl (newtonPotential (azimuthalVorticity q)) :=
    (funext (velocityCurl_newtonPotential hc hs)).symm
  have hwdiv (x : Space) : LinearMap.trace ℝ Space (fderiv ℝ w x).toLinearMap = 0 := by
    rw [hwp] at hw ⊢
    exact velocityCurl_divergence_free_of_contDiff (newtonPotential_contDiff_one hc hs) hw x
  have hwcurl : velocityCurl w = azimuthalVorticity q := velocityCurl_biotSavart_azimuthal hc hs hw
  exact eq_of_div_curl_memLp_two hv hw h₂ hw₂
    (fun x => (hdiv x).trans (hwdiv x).symm) (hcurl.trans hwcurl.symm)

/-- Euler slices satisfy the Biot–Savart representation whenever their
Cartesian curl is the compact Hölder azimuthal vorticity. -/
theorem ClassicalEulerOn.biotSavart_representation {α : ℝ} (hα : 0 < α) (hα₁ : α < 1)
    {I : Set ℝ} {u₀ : Space → Space} {u : Space → ℝ → Space} {p : Space → ℝ → ℝ}
    (he : ClassicalEulerOn α I u₀ u p) {q : ℝ → ℝ → ℝ → ℝ}
    (hcurl : ∀ s ∈ I, velocityCurl (u · s) = azimuthalVorticity (q s))
    (hsp : ∀ s ∈ I, HasCompactSupport (azimuthalVorticity (q s))) :
    ∀ s ∈ I, (u · s) = fun x => (4*Real.pi)⁻¹ • ∫ y, biotIntegrand (azimuthalVorticity (q s)) x y := by
  intro s hs
  have hr := (he.space_regular s hs).1.curl_regular
  rw [hcurl s hs] at hr
  obtain ⟨hc,H,hH,hh⟩ := hr
  exact biotSavart_recovery hα hα₁ (he.space_regular s hs).1.1 (he.space_regular s hs).2
    (he.divergence_free s hs) (hcurl s hs) hc (hsp s hs) hH hh

end
end EulerBlowup
