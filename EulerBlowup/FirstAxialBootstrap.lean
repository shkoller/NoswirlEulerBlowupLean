import EulerBlowup.StageFinerFlux
import EulerBlowup.RingAxialComponent

/-! The first vortex ring has no coarser sources. Its clock is identically one. -/
namespace EulerBlowup
open Set MeasureTheory Real Filter
noncomputable section
local notation "Plane" => ℝ × ℝ
local notation "Upper" => SProd.sprod (Ioi (0:ℝ)) (Ioi (0:ℝ))

/-- The full Euler velocity minus the velocity from labels of index at most n
is precisely the series at the finer indices. The equality holds at every
Cartesian observation point independently of the location of the supports. -/
theorem transportedRingVelocity_tail_eq {α : ℝ} (χ : RingCutoff) (hp : 0<α) (hα : α<1/3)
    (n : ℕ) {φ : Plane → Plane} {q : ℝ → ℝ → ℝ} (hφ : Continuous φ) (hi : Function.Injective φ)
    (hsurj : SurjOn φ Upper Upper) (hc : Continuous (azimuthalVorticity q))
    (hsp : HasCompactSupport (azimuthalVorticity q)) (ho : ∀ r z, q r (-z) = -q r z)
    (ht : ∀ Y ∈ Upper, q (φ Y).1 (φ Y).2 = (φ Y).1/Y.1*initialVorticity α χ Y.1 Y.2)
    (x : Space) :
    (4*π)⁻¹ • (∫ y, biotIntegrand (azimuthalVorticity q) x y) -
        ∑ k ∈ Finset.range (n+1), transportedRingVelocity α χ φ q k x =
      ∑' i, transportedRingVelocity α χ φ q (n+1+i) x := by
  have hs := transportedRingVelocity_hasSum χ hp hα hφ hi hsurj hc hsp ho ht x
  rw [← hs.tsum_eq, ← hs.summable.sum_add_tsum_nat_add (n+1),add_sub_cancel_left]
  exact tsum_congr (fun i => by rw [Nat.add_comm i])

/-- The sum over all sources finer than the first bounds the exterior velocity
at every Cartesian point. -/
theorem first_ring_other_velocity {α : ℝ} (χ : RingCutoff) (hp : 0<α) (hα : α<1/3)
    {φ : Plane → Plane} {q : ℝ → ℝ → ℝ} (hc : Continuous (azimuthalVorticity q))
    (hs : HasCompactSupport (azimuthalVorticity q)) (ho : ∀ r z, q r (-z) = -q r z)
    (hd : Differentiable ℝ φ) (hi : Function.Injective φ) (hmap : MapsTo φ Upper Upper)
    (hsurj : SurjOn φ Upper Upper)
    (hj : ∀ y : Plane, (φ y).1*LinearMap.det (fderiv ℝ φ y).toLinearMap = y.1)
    (ht : ∀ Y ∈ Upper, q (φ Y).1 (φ Y).2 = (φ Y).1/Y.1*initialVorticity α χ Y.1 Y.2)
    (hrad : ∀ k > 0, ∀ Y ∈ upperRing α χ k,
      (φ Y).1 ≤ 5*exp (-2*(1-3*beta α)*lambda α*((2:ℝ)^k-1))*initialZ α k) (x : Space) :
    ‖(4*π)⁻¹ • (∫ y, biotIntegrand (azimuthalVorticity q) x y) -
        transportedRingVelocity α χ φ q 0 x‖ ≤
      50*((10:ℝ)^22*lambda α*((2:ℝ)^(1+1)-1))^(2/3-2*α)*exp (-(15*beta α/α+2-7*beta α)*lambda α*((2:ℝ)^1-1)) := by
  have H := transportedRingVelocity_tail_eq χ hp hα 0 hd.continuous hi hsurj hc hs ho ht x
  simp only [Nat.zero_add,Finset.sum_range_one] at H
  rw [H]
  have E := finer_velocity_sum χ hp hα 0 hc hs ho hd hi hmap hj ht hrad x
  exact E.2.1.trans E.2.2

/-- The time cap times the uniform sum of the finer velocities at the first index. -/
theorem first_ring_finer_duration {α : ℝ} (hp : 0<α) (hα : α<1/3) :
    (2*((10:ℝ)^22*lambda α)^8) *
      (50*((10:ℝ)^22*lambda α*((2:ℝ)^(1+1)-1))^(2/3-2*α)*exp (-(15*beta α/α+2-7*beta α)*lambda α*((2:ℝ)^1-1))) <
      exp (-100:ℝ) := by
  let C := 2*((10:ℝ)^22*lambda α)^8
  let B := 50*((10:ℝ)^22*lambda α*((2:ℝ)^(1+1)-1))^(2/3-2*α)*exp (-(15*beta α/α+2-7*beta α)*lambda α*((2:ℝ)^1-1))
  have hB : 0 ≤ B := by dsimp [B];norm_num;positivity [lambda_pos α hp hα]
  have hC : 0 ≤ C := by dsimp [C];positivity
  have H := finer_angular_trial_bound hp hα 0
  have hR := initialR_le_initialZ α hp hα 0
  rw [initialZ_zero] at hR
  have h := Real.one_le_rpow_of_pos_of_le_one_of_nonpos (sq_pos_of_pos (initialR_pos α hp hα 0))
    ((pow_le_pow_left₀ (initialR_pos α hp hα 0).le hR 2).trans_eq (one_pow 2)) (by norm_num : -(1/3:ℝ) ≤ 0)
  simp only [initialZ_zero,mul_one] at H
  change C*(13*6*(initialR α 0^2)^(-(1/3:ℝ)))*B < _ at H
  have hc : 1 ≤ 13*6*(initialR α 0^2)^(-(1/3:ℝ)) := by linarith
  exact (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hC hc) hB).trans_lt H

/-- The corrected axial integral of vortex ring one satisfies BA1 with
coefficient 1.005 on the entire trial slab, including its left endpoint.
The only bootstrap premise is the radial bound at each finer source. -/
theorem euler_first_axial_bootstrap {α b : ℝ} (χ : RingCutoff) (hp : 0<α) (hα : α<1/3)
    {I : Set ℝ} {u₀ : Space → Space} {u : Space → ℝ → Space} {p : Space → ℝ → ℝ}
    {φ : Plane → ℝ → Plane} {q : ℝ → ℝ → ℝ → ℝ}
    (he : ClassicalEulerOn α I u₀ u p) (hn : NoSwirlOn I u) (hf : IsMeridionalFlowOn I u φ)
    (hI : Icc 0 b ⊆ I)
    (hrep : ∀ t ∈ Icc 0 b, (u · t) = fun x => (4*π)⁻¹ • ∫ y, biotIntegrand (azimuthalVorticity (q t)) x y)
    (hq : ∀ t ∈ Icc 0 b, Continuous (azimuthalVorticity (q t)) ∧ HasCompactSupport (azimuthalVorticity (q t)) ∧ ∀ r z, q t r (-z) = -q t r z)
    (ht : ∀ t ∈ Icc 0 b, ∀ Y ∈ Upper, q t (φ Y t).1 (φ Y t).2 = (φ Y t).1/Y.1*initialVorticity α χ Y.1 Y.2)
    (hrad : ∀ t ∈ Icc 0 b, ∀ k > 0, ∀ Y ∈ upperRing α χ k,
      (φ Y t).1 ≤ 5*exp (-2*(1-3*beta α)*lambda α*((2:ℝ)^k-1))*initialZ α k)
    (hcap : b ≤ 2*((10:ℝ)^22*lambda α)^8) {s : ℝ} (hs : s ∈ Icc 0 b) :
    let μ := ringMeasure α χ 0
    (∫ Y, (φ Y s).2 ∂μ) - (∫ t in (0:ℝ)..s, ∫ Y,
        transportedRingVelocity α χ (φ · t) (q t) 0 (meridionalEmbedding (φ Y t)) 2 ∂μ)
      < 1.005*(∫ Y : Plane, Y.2 ∂μ) := by
  let K := Icc (0:ℝ) b
  let μ := ringMeasure α χ 0
  letI := ringMeasure_isFiniteMeasure α χ 0 hp hα
  let C := 2*((10:ℝ)^22*lambda α)^8
  let B := 50*((10:ℝ)^22*lambda α*((2:ℝ)^(1+1)-1))^(2/3-2*α)*exp (-(15*beta α/α+2-7*beta α)*lambda α*((2:ℝ)^1-1))
  let M := clockCorrectedAxialMean μ φ (fun _ => 1)
  let v := fun t Y => transportedRingVelocity α χ (φ · t) (q t) 0 (meridionalEmbedding (φ Y t))
  let m := μ.real univ
  let Z := ∫ Y : Plane, Y.2 ∂μ
  have hm : 0<m := lt_of_lt_of_le (by positivity [initialR_pos α hp hα 0,initialZ_pos α 0] : 0 < initialR α 0^(1+α)*initialZ α 0/16) (ringMeasure_mass_lower α χ 0 hp hα)
  have hZ : m ≤ Z := by
    have hi := integrable_continuous_ringMeasure χ hp hα 0 continuous_snd
    have H := integral_mono_ae (integrable_const (μ:=μ) (1:ℝ)) hi ((ringMeasure_ae_mem_upperRing α χ 0).mono
      (fun y hy => by simpa using (upperRing_axial_bounds hy).1.le))
    simpa [m,Z] using H
  have hB : 0 ≤ B := by dsimp [B];norm_num;positivity [lambda_pos α hp hα]
  have hCB : C*B < exp (-100:ℝ) := first_ring_finer_duration hp hα
  have plane (t : ℝ) (h:t∈K) (r : ℝ) : u (meridionalEmbedding (r,0)) t 2 = 0 := by
    change (u · t) _ 2=0
    rw [hrep t h];exact biotSavart_equatorial_zero (hq t h).1 (hq t h).2.1 (hq t h).2.2 r
  have geom (t) (h:t∈K) := meridionalFlow_image he hn hf h.1 ((Icc_subset_Icc_right h.2).trans hI)
    (fun t' h' => plane t' (Icc_subset_Icc_right h.2 h'))
  have pos (t) (h:t∈K) (Y) (hy:Y∈upperRing α χ 0) := (geom t h).2.2.mapsTo ⟨hy.1,hy.2.1⟩
  have eqv (t) (h:t∈K) : (fun Y => v t Y 2) =ᵐ[μ] verticalPairVelocity μ (φ · t) :=
    (ringMeasure_ae_mem_upperRing α χ 0).mono (fun Y hy => transportedRingVelocity_vertical_eq χ hp hα 0
      (hq t h).1 (hq t h).2.1 (hq t h).2.2 (fun y _ => (hf.2.1 t (hI h)).differentiable one_ne_zero y)
      (geom t h).2.1.injOn (pos t h) (fun y _ => euler_meridional_volume he hn hf hI y h)
      (fun y hh => ht t h y ⟨hh.1,hh.2.1⟩) hy)
  obtain ⟨c,hc,hsep⟩ := meridionalFlow_uniform_separation he hf hI
  let V := fun t Y => u (meridionalEmbedding (φ Y t)) t 2 - verticalPairVelocity μ (φ · t) Y
  let d := fun t => ∫ Y, V t Y ∂μ
  have hd (t) (h:t∈K) : HasDerivWithinAt M (d t) K t := by
    have H := clockCorrectedAxialMean_hasDerivWithinAt χ hp hα 0 h he hf hI (meridionalFlow_joint_continuous he hf hI)
      pos hc (fun t' h' x _ y _ => hsep t' h' x y) (W := fun _ _ => 0) (fun _ hi => by omega)
    have e : ringClock (fun _ _ => 0) 0 = fun _ => 1 := funext (ringClock_empty _)
    simpa [e,M,d,V] using H
  have hdb (t) (h:t∈K) : d t ≤ B*m := by
    have H : ∀ᵐ Y ∂μ, ‖V t Y‖ ≤ B := by
      filter_upwards [eqv t h] with Y hy
      let x := meridionalEmbedding (φ Y t)
      have G := geom t h
      have htail := first_ring_other_velocity χ hp hα (hq t h).1 (hq t h).2.1 (hq t h).2.2
        ((hf.2.1 t (hI h)).differentiable one_ne_zero) G.2.1 G.2.2.mapsTo G.2.2.surjOn
        (fun y => euler_meridional_volume he hn hf hI y h) (ht t h) (hrad t h) x
      rw [←congrFun (hrep t h) x] at htail
      change ‖u x t 2 - verticalPairVelocity μ (φ · t) Y‖ ≤ B
      rw [←hy]
      exact (PiLp.norm_apply_le ((u x t)-(v t Y)) 2).trans htail
    exact (le_abs_self (d t)).trans ((norm_integral_le_of_norm_le (integrable_const (μ:=μ) B) H).trans_eq (by simp [m,smul_eq_mul,mul_comm]))
  have hadd : M s-M 0 ≤ (B*m)*s := by
    rcases eq_or_lt_of_le hs.1 with h | h
    · simp [←h]
    obtain ⟨t,ht',htd⟩ := exists_deriv_eq_slope M h (fun t ht' => (hd t (Icc_subset_Icc_right hs.2 ht')).continuousWithinAt.mono (Icc_subset_Icc_right hs.2))
      (fun t ht' => ((hd t (Icc_subset_Icc_right hs.2 (Ioo_subset_Icc_self ht'))).hasDerivAt
        (mem_of_superset (Ioo_mem_nhds ht'.1 ht'.2) (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right hs.2)))).differentiableAt.differentiableWithinAt)
    have H := (hd t (Icc_subset_Icc_right hs.2 (Ioo_subset_Icc_self ht'))).hasDerivAt
      (mem_of_superset (Ioo_mem_nhds ht'.1 ht'.2) (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right hs.2)))
    rw [H.deriv,sub_zero] at htd
    exact (div_le_iff₀ h).mp (htd ▸ hdb t (Icc_subset_Icc_right hs.2 (Ioo_subset_Icc_self ht')))
  have heq : M s = (∫ Y, (φ Y s).2 ∂μ) - (∫ t in (0:ℝ)..s, ∫ Y, v t Y 2 ∂μ) := by
    simp only [M, clockCorrectedAxialMean,one_pow,div_one]
    congr 1
    apply intervalIntegral.integral_congr
    intro t ht'; rw [uIcc_of_le hs.1] at ht'
    exact integral_congr_ae (eqv t (Icc_subset_Icc_right hs.2 ht')).symm
  have h0 : M 0=Z := by simp [M,clockCorrectedAxialMean,hf.1,Z]
  have hsmall : exp (-100:ℝ) < 0.005 := by
    rw [exp_neg];apply (inv_lt_comm₀ (exp_pos 100) (by norm_num : 0 < (0.005:ℝ))).mpr
    exact lt_of_lt_of_le (by norm_num : (0.005:ℝ)⁻¹ < 201) (by nlinarith [Real.quadratic_le_exp_of_nonneg (by norm_num : (0:ℝ)≤100)])
  change _ < 1.005*Z
  rw [←heq]
  rw [h0] at hadd
  have h' := mul_lt_mul_of_pos_right ((mul_le_mul_of_nonneg_right (hs.2.trans hcap) hB).trans_lt hCB) hm
  nlinarith only [hadd,h',mul_le_mul_of_nonneg_right hZ (by norm_num : (0:ℝ) ≤ 0.005),mul_le_mul_of_nonneg_right hsmall.le hm.le]

end
end EulerBlowup
