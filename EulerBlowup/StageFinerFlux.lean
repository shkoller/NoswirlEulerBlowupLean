import EulerBlowup.FinerAngular
import EulerBlowup.MovingRingVelocity
import EulerBlowup.GreenTailStrain

/-! The finer vortex rings in the time-integrated angular inequality of Section 6. -/
namespace EulerBlowup
open Set MeasureTheory Filter Real
open scoped Topology
noncomputable section
local notation "Plane" => ℝ × ℝ
local notation "Upper" => SProd.sprod (Ioi (0:ℝ)) (Ioi (0:ℝ))

/-- Step 5b. The fine-source hypothesis is evaluated at each integration
time, on every source finer than the observing vortex ring. -/
theorem euler_stage_finer_angular {α b : ℝ} (χ : RingCutoff) (hp : 0<α) (hα : α<1/3)
    (n : ℕ) {I : Set ℝ} {u₀ : Space → Space} {u : Space → ℝ → Space} {p : Space → ℝ → ℝ}
    {φ : Plane → ℝ → Plane} {q : ℝ → ℝ → ℝ → ℝ}
    (he : ClassicalEulerOn α I u₀ u p) (hn : NoSwirlOn I u) (hf : IsMeridionalFlowOn I u φ)
    (hI : Icc 0 b ⊆ I)
    (hrep : ∀ t ∈ Icc 0 b, (u · t) = fun x => (4*Real.pi)⁻¹ • ∫ y, biotIntegrand (azimuthalVorticity (q t)) x y)
    (hq : ∀ t ∈ Icc 0 b, Continuous (azimuthalVorticity (q t)) ∧ HasCompactSupport (azimuthalVorticity (q t)) ∧ ∀ r z, q t r (-z) = -q t r z)
    (ht : ∀ t ∈ Icc 0 b, ∀ Y ∈ Upper, q t (φ Y t).1 (φ Y t).2 = (φ Y t).1/Y.1*initialVorticity α χ Y.1 Y.2)
    (hrad : ∀ t ∈ Icc 0 b, ∀ k > n, ∀ Y ∈ upperRing α χ k,
      (φ Y t).1 ≤ 5*exp (-2*(1-3*beta α)*lambda α*((2:ℝ)^k-1))*initialZ α k)
    (hcap : b ≤ 2*((10:ℝ)^22*lambda α)^8) {s : ℝ} (hs : s ∈ Icc 0 b) :
    let μ := ringMeasure α χ n
    let v := fun t Y => ∑' i : ℕ, transportedRingVelocity α χ (φ · t) (q t) (n+1+i) (meridionalEmbedding (φ Y t))
    let F := fun t => ∫ Y, angularMultiplier ((φ Y t).1/(φ Y t).2) *
      (((φ Y t).2*v t Y 0-(φ Y t).1*v t Y 2)/(φ Y t).2^2) ∂μ
    IntervalIntegrable F volume 0 s ∧ (∫ t in (0:ℝ)..s, |F t|)/μ.real univ < exp (-100) := by
  classical
  let μ := ringMeasure α χ n
  letI := ringMeasure_isFiniteMeasure α χ n hp hα
  let K := Icc (0:ℝ) b
  let R := initialR α n
  let Z := initialZ α n
  let B := 50*((10:ℝ)^22*lambda α*((2:ℝ)^(n+1+1)-1))^(2/3-2*α)*
    exp (-(15*beta α/α+2-7*beta α)*lambda α*((2:ℝ)^(n+1)-1))
  let S := fun t Y i => transportedRingVelocity α χ (φ · t) (q t) (n+1+i) (meridionalEmbedding (φ Y t))
  let V := fun t Y => ∑' i, S t Y i
  let flux := fun z : ℝ × Plane => angularMultiplier ((φ z.2 z.1).1/(φ z.2 z.1).2) *
    (((φ z.2 z.1).2*V z.1 z.2 0-(φ z.2 z.1).1*V z.1 z.2 2)/(φ z.2 z.1).2^2)
  let F := fun t => ∫ Y, flux (t,Y) ∂μ
  have hR : 0<R := initialR_pos α hp hα n
  have hZ : 0<Z := initialZ_pos α n
  have hm : 0 < μ.real univ := lt_of_lt_of_le (by positivity [hR,hZ] : 0<R^(1+α)*Z/16) (ringMeasure_mass_lower α χ n hp hα)
  have hB : 0 ≤ B := by dsimp [B];positivity [lambda_pos α hp hα,sub_nonneg.mpr (one_le_pow₀ (n := n+1+1) (by norm_num : (1:ℝ)≤2))]
  have plane (t : ℝ) (ht' : t ∈ K) (r : ℝ) : u (meridionalEmbedding (r,0)) t 2 = 0 := by
    change (u · t) _ 2=0
    rw [hrep t ht']; exact biotSavart_equatorial_zero (hq t ht').1 (hq t ht').2.1 (hq t ht').2.2 r
  have geom (t : ℝ) (ht' : t ∈ K) := meridionalFlow_image he hn hf ht'.1 ((Icc_subset_Icc_right ht'.2).trans hI)
    (fun t' h => plane t' (Icc_subset_Icc_right ht'.2 h))
  have hsum (t : ℝ) (ht' : t ∈ K) (Y : Plane) : Summable (S t Y) ∧ ‖V t Y‖ ≤ B := by
    have h := finer_velocity_sum χ hp hα n (hq t ht').1 (hq t ht').2.1 (hq t ht').2.2
      ((hf.2.1 t (hI ht')).differentiable one_ne_zero) (geom t ht').2.1 (geom t ht').2.2.mapsTo
      (fun y => euler_meridional_volume he hn hf hI y ht') (ht t ht') (hrad t ht') (meridionalEmbedding (φ Y t))
    exact ⟨h.1.of_norm,h.2.1.trans h.2.2⟩
  choose v hv hev using fun i : ℕ => measurable_transportedVelocity_on_slab χ hp hα (n+1+i) he hf hI hrep
    (fun t h => ⟨(hq t h).1,(hq t h).2.1⟩)
  let D : Set (ℝ × Plane) := K ×ˢ univ
  have hD : MeasurableSet D := measurableSet_Icc.prod MeasurableSet.univ
  let w := fun i : ℕ => D.indicator (v i)
  have hwi (i : ℕ) : Measurable (w i) := (hv i).indicator hD
  have hws (z : ℝ × Plane) : Summable (fun i => w i z) := by
    by_cases h : z ∈ D
    · simpa only [w,indicator_of_mem h,hev _ _ h.1] using (hsum z.1 h.1 z.2).1
    · simp [w,h]
  let W := fun z => ∑' i, w i z
  have hW : Measurable W := measurable_of_tendsto_metrizable
    (f := fun N z => ∑ i ∈ Finset.range N, w i z)
    (fun N => Finset.measurable_sum _ (fun i _ => hwi i)) (tendsto_pi_nhds.mpr fun z => (hws z).hasSum.tendsto_sum_nat)
  have heW (t : ℝ) (ht' : t ∈ K) (Y : Plane) : W (t,Y)= V t Y := by
    simp only [W,V,w,indicator_of_mem (show (t,Y)∈D from ⟨ht',mem_univ _⟩),hev _ _ ht',S]
  let Φ := D.piecewise (fun z : ℝ × Plane => φ z.2 z.1) (fun _ => 0)
  have hΦ : Measurable Φ := ((meridionalFlow_joint_continuous he hf hI).comp
    (continuous_snd.prodMk continuous_fst).continuousOn (fun z (h : z∈D) => ⟨mem_univ _,h.1⟩)).measurable_piecewise continuousOn_const hD
  let H := fun z : ℝ × Plane => angularMultiplier ((Φ z).1/(Φ z).2) *
    (((Φ z).2*W z 0-(Φ z).1*W z 2)/(Φ z).2^2)
  have hH : Measurable H := (angularMultiplier_continuous.measurable.comp (hΦ.fst.div hΦ.snd)).mul
    (((hΦ.snd.mul ((PiLp.continuous_apply 2 _ (0:Fin 3)).measurable.comp hW)).sub
      (hΦ.fst.mul ((PiLp.continuous_apply 2 _ (2:Fin 3)).measurable.comp hW))).div (hΦ.snd.pow_const 2))
  have eqH (t : ℝ) (ht' : t ∈ K) (Y : Plane) : H (t,Y) = flux (t,Y) := by
    simp [H,flux,heW t ht' Y,Φ,show (t,Y)∈D from ⟨ht',mem_univ _⟩]
  have hFmeas : AEStronglyMeasurable F (volume.restrict K) := by
    apply (hH.stronglyMeasurable.integral_prod_right' (ν := μ)).aestronglyMeasurable.congr
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := (0:ℝ)) (b := b))] with t ht'
    exact integral_congr_ae (ae_of_all _ (eqH t ht'))
  let c := 13*6*(R^2*Z)^(-(1/3:ℝ))*B
  have hc : 0≤c := by dsimp [c];positivity
  have hpoint (t : ℝ) (ht' : t ∈ K) : |F t| ≤ c*μ.real univ := by
    let A := upperRing α χ n
    let f := fun y => (meridionalRadius (φ y t))⁻¹
    have hpos (y) (hy : y∈A) : 0 < (φ y t).1 ∧ 0 < (φ y t).2 := (geom t ht').2.2.mapsTo ⟨hy.1,hy.2.1⟩
    have hf' : ContinuousOn f A := ((continuous_meridionalRadius.comp (hf.2.1 t (hI ht')).continuous).continuousOn).inv₀
      (fun y hy => (meridionalRadius_pos (fun h => (hpos y hy).1.ne' (by simp [h]))).ne')
    have hfi := hf'.integrableOn_compact (μ := μ) (isCompact_upperRing χ n hp hα)
    rw [IntegrableOn,Measure.restrict_eq_self_of_ae_mem (ringMeasure_ae_mem_upperRing α χ n)] at hfi
    have hbound := angular_inverseRadius_normalized χ hp hα n (hf.2.1 t (hI ht')).continuous
      (fun y _ => (hf.2.1 t (hI ht')).differentiable one_ne_zero y) (geom t ht').2.1.injOn hpos
      (fun y _ => euler_meridional_volume he hn hf hI y ht')
    change (∫ y, f y ∂μ)/μ.real univ ≤ _ at hbound
    have H' : ∀ᵐ y ∂μ, ‖flux (t,y)‖ ≤ 13*B*f y := by
      filter_upwards [ringMeasure_ae_mem_upperRing α χ n] with y hy
      rw [Real.norm_eq_abs]
      exact (angular_velocity_bound _ (hpos y hy).2 _).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hsum t ht' y).2 (by norm_num)) (inv_nonneg.mpr (norm_nonneg _)))
    have h := norm_integral_le_of_norm_le (hfi.const_mul (13*B)) H'
    rw [Real.norm_eq_abs,integral_const_mul] at h
    exact h.trans ((mul_le_mul_of_nonneg_left ((div_le_iff₀ hm).mp hbound) (by positivity : 0≤13*B)).trans_eq (by dsimp [c,R,Z];ring))
  have hsub : Icc 0 s ⊆ K := Icc_subset_Icc_right hs.2
  have hFi : IntervalIntegrable F volume 0 s := by
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mpr
    apply (integrableOn_const (μ := volume) (measure_Icc_lt_top (a := (0:ℝ)) (b := s)).ne (C := c*μ.real univ)).mono'
      (hFmeas.mono_measure (Measure.restrict_mono_set _ hsub))
    exact (ae_restrict_mem measurableSet_Icc).mono fun t ht' => by simpa only [Real.norm_eq_abs] using hpoint t (hsub ht')
  refine ⟨hFi,?_⟩
  have H' := intervalIntegral.integral_mono_on hs.1 hFi.abs (intervalIntegrable_const (c := c*μ.real univ))
    (fun t ht' => hpoint t (hsub ht'))
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at H'
  apply (div_le_div_of_nonneg_right H' hm.le).trans_lt
  rw [show s*(c*μ.real univ)/μ.real univ = s*c by field_simp [hm.ne']]
  exact (mul_le_mul_of_nonneg_right (hs.2.trans hcap) hc).trans_lt
    ((show (2*((10:ℝ)^22*lambda α)^8)*c =
        (2*((10:ℝ)^22*lambda α)^8)*(13*6*(R^2*Z)^(-(1/3:ℝ)))*B by dsimp [c];ring) ▸ finer_angular_trial_bound hp hα n)

end
end EulerBlowup
