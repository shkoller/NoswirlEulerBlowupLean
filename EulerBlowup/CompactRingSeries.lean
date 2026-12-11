import EulerBlowup.VelocitySeries
import EulerBlowup.PartialCompression
import EulerBlowup.EulerCompression
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-! Uniform summation of the velocity and strain series on compact time intervals. -/
namespace EulerBlowup
open Set MeasureTheory Filter
open scoped Topology
noncomputable section
local notation "Plane" => ℝ × ℝ
local notation "Upper" => SProd.sprod (Ioi (0:ℝ)) (Ioi (0:ℝ))

theorem radial_growth_on_slab {α b : ℝ} {I : Set ℝ} {u₀ : Space → Space}
    {u : Space → ℝ → Space} {p : Space → ℝ → ℝ} {φ : Plane → ℝ → Plane}
    (he : ClassicalEulerOn α I u₀ u p) (hn : NoSwirlOn I u) (hf : IsMeridionalFlowOn I u φ)
    (hI : Icc 0 b ⊆ I) (hplane : ∀ s ∈ Icc 0 b, ∀ r : ℝ, u (meridionalEmbedding (r,0)) s 2 = 0) :
    ∃ A : ℝ, 0 < A ∧ ∀ t ∈ Icc 0 b, ∀ y : Plane, ‖(φ y t).1‖ ≤ A*‖y.1‖ := by
  obtain ⟨K,hK⟩ := projected_component_bounds he hn hI hplane
  refine ⟨Real.exp (max K 0*b),Real.exp_pos _,?_⟩
  intro t ht y
  let U := fun s => u (meridionalEmbedding (φ y s)) s 0
  have hd (s : ℝ) (hs : s ∈ Icc 0 b) : HasDerivWithinAt (fun s => (φ y s).1) (U s) (Icc 0 b) s := by
    simpa [U,meridionalEmbedding_coords] using (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt s
      ((hf.2.2 s (hI hs) y).mono hI)
  have h := norm_le_gronwallBound_of_norm_deriv_right_le (f' := U) (K := K) (ε := 0)
    (fun s hs => (hd s hs).continuousWithinAt)
    (fun s hs => (hd s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hs))
    (by rw [hf.1] : ‖(φ y 0).1‖ ≤ ‖y.1‖)
    (fun s hs => by simpa using (hK s (Ico_subset_Icc_self hs) (φ y s)).1) t ht
  rw [gronwallBound_ε0,sub_zero,mul_comm] at h
  exact h.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul (le_max_left ..) ht.2 ht.1 (le_max_right ..)))
    (norm_nonneg _))

private theorem axialKernel_le_volume {v : Plane} (hr : 0 < v.1) (hz : 0 < v.2) :
    axialKernel v.1 v.2 ≤ 3/‖v‖^2 := by
  let S := v.1^2 + v.2^2
  have hS : 0 < S := by dsimp [S]; positivity
  have hv : 0 < ‖v‖ := norm_pos_iff.mpr (fun h => by simp [h] at hr)
  have hl : ‖v‖^2 ≤ S := by
    rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hr,abs_of_pos hz]
    rcases le_total v.1 v.2 with h | h
    · rw [max_eq_right h]; dsimp [S]; linarith [sq_nonneg v.1]
    · rw [max_eq_left h]; dsimp [S]; linarith [sq_nonneg v.2]
  have hroot : v.2 ≤ Real.sqrt S := (Real.le_sqrt hz.le hS.le).mpr (by dsimp [S]; linarith [sq_nonneg v.1])
  have hp : S^(5/2:ℝ) = S^2*Real.sqrt S := by
    rw [show (5/2:ℝ) = 2+(1/2:ℝ) by norm_num,Real.rpow_add hS,← Real.sqrt_eq_rpow,Real.rpow_two]
  unfold axialKernel
  change 3*v.1^2*v.2/S^(5/2:ℝ) ≤ _
  apply le_trans ?_ (div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 3) (sq_pos_of_pos hv) hl)
  rw [hp,div_le_div_iff₀ (by positivity) hS]
  have h := mul_le_mul (show v.1^2 ≤ S by dsimp [S]; linarith [sq_nonneg v.2]) hroot hz.le hS.le
  nlinarith [mul_le_mul_of_nonneg_right h hS.le]

/-- Explicit geometric majorants uniform for every label set, time on the
compact slab, and Cartesian observation point. The actual strain series
therefore converges uniformly even near its initial endpoint. -/
theorem euler_ring_series_majorants {α b : ℝ} (χ : RingCutoff) (hp : 0 < α) (hα : α < 1/3)
    {I : Set ℝ} {u₀ : Space → Space} {u : Space → ℝ → Space} {p : Space → ℝ → ℝ}
    {φ : Plane → ℝ → Plane} {q : ℝ → ℝ → ℝ → ℝ}
    (he : ClassicalEulerOn α I u₀ u p) (hn : NoSwirlOn I u) (hf : IsMeridionalFlowOn I u φ)
    (hI : Icc 0 b ⊆ I) (hplane : ∀ s ∈ Icc 0 b, ∀ r : ℝ, u (meridionalEmbedding (r,0)) s 2 = 0)
    (hq : ∀ s ∈ Icc 0 b, Continuous (azimuthalVorticity (q s)) ∧ HasCompactSupport (azimuthalVorticity (q s)) ∧
      ∀ r z, q s r (-z) = -q s r z)
    (ht : ∀ s ∈ Icc 0 b, ∀ y ∈ Upper, q s (φ y s).1 (φ y s).2 = (φ y s).1/y.1 * initialVorticity α χ y.1 y.2) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ s ∈ Icc 0 b, ∀ n : ℕ,
      (∀ x : Space, ‖transportedRingVelocity α χ (φ · s) (q s) n x‖ ≤ A*(1/2:ℝ)^n) ∧
      ‖labelStrain (ringMeasure α χ) φ n s‖ ≤ B*((1/2:ℝ)^α)^n := by
  obtain ⟨L,hL,hgrowth⟩ := radial_growth_on_slab he hn hf hI hplane
  obtain ⟨c,hc,hsep⟩ := meridionalFlow_uniform_separation he hf hI
  refine ⟨6*L,6/c^2,by positivity,by positivity,?_⟩
  intro s hs n
  let R := initialR α n
  let Z := initialZ α n
  have hgeom := meridionalFlow_image he hn hf hs.1 ((Icc_subset_Icc_right hs.2).trans hI)
    (fun t ht' => hplane t ((Icc_subset_Icc_right hs.2) ht'))
  have hpos (y : Plane) (hy : y ∈ upperRing α χ n) : 0 < (φ y s).1 ∧ 0 < (φ y s).2 :=
    hgeom.2.2.mapsTo ⟨hy.1,hy.2.1⟩
  have hr : 0 < R := initialR_pos α hp hα n
  have hz : 0 < Z := initialZ_pos α n
  have hRZ : R ≤ Z := initialR_le_initialZ α hp hα n
  have hZn : Z ≤ (1/2:ℝ)^n := initialZ_le_geometric α hp hα n
  have hZ1 := hZn.trans (pow_le_one₀ (by norm_num) (by norm_num))
  let μ := ringMeasure α χ n
  letI := ringMeasure_isFiniteMeasure α χ n hp hα
  constructor
  · intro x
    have hrad (y : Plane) (hy : y ∈ upperRing α χ n) : (φ y s).1 ≤ L*(2*R) := by
      apply (le_abs_self _).trans
      simpa only [Real.norm_eq_abs,abs_of_pos hy.1] using (hgrowth s hs y).trans (mul_le_mul_of_nonneg_left
        (show ‖y.1‖ ≤ 2*R by simpa [Real.norm_eq_abs,abs_of_pos hy.1] using (upperRing_radial_bounds hp hα hy).2.le) hL.le)
    have hw := transportedRingVelocity_bound χ hp hα (hq s hs).1 (hq s hs).2.1 (hq s hs).2.2 n
      (fun y _ => (hf.2.1 s (hI hs)).differentiable one_ne_zero y) hgeom.2.1.injOn hpos
      (fun y _ => euler_meridional_volume he hn hf hI y hs) (fun y hy => ht s hs y ⟨hy.1,hy.2.1⟩) hrad x
    calc
      _ ≤ _ := hw
      _ = (2*L)*(R^α*transportedRingVolumeRadius α χ n) := by
        change R^(α-1)*(L*(2*R))*_ = _
        rw [Real.rpow_sub_one hr.ne']; field_simp [hr.ne']
      _ ≤ (2*L)*(1*(3*Z)) := mul_le_mul_of_nonneg_left (mul_le_mul
        (Real.rpow_le_one hr.le (hRZ.trans hZ1) hp.le) (transportedRingVolumeRadius_le χ hp hα n)
        (transportedRingVolumeRadius_pos χ hp hα n).le zero_le_one) (by positivity)
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hZn hL.le]
  · let f := fun y : Plane => axialKernel (φ y s).1 (φ y s).2
    have hf' := (labelStrain_continuousOn_interval χ hp hα n (meridionalFlow_joint_continuous he hf hI)
      (fun y hr hz t ht' => (meridionalFlow_positive_quadrant he hn hf hI hplane ht' hr hz).2)).1 s hs
    have hybound (y : Plane) (hy : y ∈ upperRing α χ n) : f y ≤ 3/(c*Z)^2 := by
      have h := hsep s hs y (0,0)
      rw [hgeom.1] at h
      simp only [show ((0,0):Plane) = 0 from rfl,sub_zero] at h
      have hlow : Z ≤ ‖y‖ := (upperRing_axial_bounds hy).1.le.trans ((le_abs_self _).trans (norm_snd_le y))
      exact (axialKernel_le_volume (hpos y hy).1 (hpos y hy).2).trans (div_le_div_of_nonneg_left
        (by norm_num) (sq_pos_of_pos (mul_pos hc hz)) (pow_le_pow_left₀ (mul_nonneg hc.le hz.le)
          ((mul_le_mul_of_nonneg_left hlow hc.le).trans h) 2))
    have h0 : 0 ≤ ∫ y, f y ∂μ := integral_nonneg_of_ae ((ringMeasure_ae_mem_upperRing α χ n).mono
      fun y hy => by dsimp [f,axialKernel]; positivity [(hpos y hy).2])
    have hsum := integral_mono_ae (μ := μ) hf' (integrable_const (3/(c*Z)^2))
      ((ringMeasure_ae_mem_upperRing α χ n).mono hybound)
    rw [integral_const,smul_eq_mul] at hsum
    change ‖-(∫ y, f y ∂μ)‖ ≤ _
    rw [norm_neg,Real.norm_eq_abs,abs_of_nonneg h0]
    have hm := ringMeasure_mass_upper α χ n hp hα
    calc
      _ ≤ μ.real univ*(3/(c*Z)^2) := hsum
      _ ≤ (2*R^(1+α)*Z)*(3/(c*Z)^2) := mul_le_mul_of_nonneg_right hm (by positivity)
      _ ≤ (2*Z^(1+α)*Z)*(3/(c*Z)^2) := by gcongr
      _ = (6/c^2)*Z^α := by rw [Real.rpow_add hz,Real.rpow_one]; field_simp [hc.ne',hz.ne']; ring
      _ ≤ _ := by
        have hpow := Real.rpow_le_rpow hz.le hZn hp.le
        rw [← Real.rpow_natCast_mul (by norm_num : 0 ≤ (1/2:ℝ)),mul_comm,Real.rpow_mul (by norm_num : 0 ≤ (1/2:ℝ)),Real.rpow_natCast] at hpow
        exact mul_le_mul_of_nonneg_left hpow (by positivity)

/-- On a compact classical time interval, the partial sums converge to the Euler velocity
uniformly in space and time, and the signed axial strains converge uniformly to the axial
derivative of that same velocity at the origin. -/
theorem euler_ring_series_uniform {α b : ℝ} (χ : RingCutoff) (hp : 0 < α) (hα : α < 1/3)
    {I : Set ℝ} {u₀ : Space → Space} {u : Space → ℝ → Space} {p : Space → ℝ → ℝ}
    {φ : Plane → ℝ → Plane} {q : ℝ → ℝ → ℝ → ℝ}
    (he : ClassicalEulerOn α I u₀ u p) (hn : NoSwirlOn I u) (hf : IsMeridionalFlowOn I u φ)
    (hI : Icc 0 b ⊆ I)
    (hrep : ∀ s ∈ Icc 0 b, (u · s) = fun x => (4*Real.pi)⁻¹ • ∫ y, biotIntegrand (azimuthalVorticity (q s)) x y)
    (hq : ∀ s ∈ Icc 0 b, Measurable (Function.uncurry (q s)) ∧ Continuous (azimuthalVorticity (q s)) ∧
      HasCompactSupport (azimuthalVorticity (q s)) ∧ (∀ r z, q s r (-z) = -q s r z) ∧
      ∃ H : ℝ, 0 ≤ H ∧ ∀ x y, ‖azimuthalVorticity (q s) x-azimuthalVorticity (q s) y‖ ≤ H*‖x-y‖^α)
    (ht : ∀ s ∈ Icc 0 b, ∀ y ∈ Upper, q s (φ y s).1 (φ y s).2 = (φ y s).1/y.1 * initialVorticity α χ y.1 y.2) :
    TendstoUniformlyOn (fun N (xs : Space × ℝ) => ∑ n ∈ Finset.range N,
      transportedRingVelocity α χ (φ · xs.2) (q xs.2) n xs.1) (fun xs => u xs.1 xs.2) atTop (univ ×ˢ Icc 0 b) ∧
    TendstoUniformlyOn (fun N s => ∑ n ∈ Finset.range N, labelStrain (ringMeasure α χ) φ n s)
      (fun s => fderiv ℝ (u · s) 0 axialUnitVector 2) atTop (Icc 0 b) := by
  have hplane (s : ℝ) (hs : s ∈ Icc 0 b) (r : ℝ) : u (meridionalEmbedding (r,0)) s 2 = 0 := by
    obtain ⟨_,hc,hsp,ho,_⟩ := hq s hs
    change (u · s) _ 2 = 0
    rw [hrep s hs]
    exact biotSavart_equatorial_zero hc hsp ho r
  obtain ⟨A,B,_,_,hbound⟩ := euler_ring_series_majorants χ hp hα he hn hf hI hplane
    (fun s hs => ⟨(hq s hs).2.1,(hq s hs).2.2.1,(hq s hs).2.2.2.1⟩) ht
  have geom (s : ℝ) (hs : s ∈ Icc 0 b) := meridionalFlow_image he hn hf hs.1
    ((Icc_subset_Icc_right hs.2).trans hI) (fun t ht' => hplane t ((Icc_subset_Icc_right hs.2) ht'))
  constructor
  · apply (tendstoUniformlyOn_tsum_nat ((summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
        (by norm_num)).mul_left A)
      (fun n (xs : Space × ℝ) (hxs : xs ∈ univ ×ˢ Icc 0 b) => (hbound _ hxs.2 n).1 xs.1)).congr_right
    intro xs hxs
    obtain ⟨_,hc,hsp,ho,_⟩ := hq xs.2 hxs.2
    have h := geom xs.2 hxs.2
    change _ = (u · xs.2) xs.1
    rw [hrep xs.2 hxs.2]
    exact (transportedRingVelocity_hasSum χ hp hα (hf.2.1 _ (hI hxs.2)).continuous h.2.1 h.2.2.surjOn
      hc hsp ho (ht _ hxs.2) xs.1).tsum_eq
  · apply (tendstoUniformlyOn_tsum_nat ((summable_geometric_of_lt_one
        (Real.rpow_nonneg (by norm_num : (0:ℝ) ≤ 1/2) α) (Real.rpow_lt_one (by norm_num) (by norm_num) hp)).mul_left B)
      (fun n s hs => (hbound s hs n).2)).congr_right
    intro s hs
    obtain ⟨hm,hc,hsp,ho,H,hH,hhold⟩ := hq s hs
    have h := geom s hs
    change _ = fderiv ℝ (u · s) 0 axialUnitVector 2
    rw [hrep s hs,axial_derivative_eq_quadrant hc hsp hp hH hhold ho]
    exact (axial_strain_hasSum_labelStrain χ hp hα s (integrableOn_axial_quadrant hm hc hsp hp hH hhold)
      (hf.2.1 _ (hI hs)).continuous h.2.1 h.2.2 (fun y _ => (hf.2.1 _ (hI hs)).differentiable one_ne_zero y)
      (fun y _ => euler_meridional_volume he hn hf hI y hs) (ht s hs)).tsum_eq

private theorem log_ringClock_ratio_uniform {b : ℝ} {J W : ℝ → ℝ} {w : ℕ → ℝ → ℝ}
    (hc : ContinuousOn W (Icc 0 b)) (hw : ∀ n, ContinuousOn (w n) (Icc 0 b))
    (hJ : ∀ t ∈ Icc 0 b, J t = Real.exp ((∫ s in (0:ℝ)..t, W s)/2))
    (h : TendstoUniformlyOn (fun N s => ∑ i ∈ Finset.range N, w i s) W atTop (Icc 0 b)) :
    TendstoUniformlyOn (fun N t => Real.log (ringClock w N t/J t)) (fun _ => 0) atTop (Icc 0 b) := by
  rw [Metric.tendstoUniformlyOn_iff] at h ⊢
  intro ε hε
  let δ := ε/(|b|+1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  filter_upwards [h δ hδ] with N hN t ht
  have hs : Icc 0 t ⊆ Icc 0 b := Icc_subset_Icc_right ht.2
  let f := fun s => ∑ i ∈ Finset.range N, w i s
  have hf : ContinuousOn f (Icc 0 t) := continuousOn_finset_sum _ (fun i _ => (hw i).mono hs)
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t)
    (f := fun s => W s-f s) (C := δ) (fun x hx => by
      have hx' := uIoc_subset_uIcc hx
      rw [uIcc_of_le ht.1] at hx'
      exact (hN x (hs hx')).le)
  rw [intervalIntegral.integral_sub ((hc.mono hs).intervalIntegrable_of_Icc ht.1)
    (hf.intervalIntegrable_of_Icc ht.1),sub_zero,abs_of_nonneg ht.1] at hi
  have heq : (∫ s in (0:ℝ)..t, f s) = ∑ i ∈ Finset.range N, ∫ s in (0:ℝ)..t, w i s :=
    intervalIntegral.integral_finset_sum (fun i _ => ((hw i).mono hs).intervalIntegrable_of_Icc ht.1)
  have hsmall : δ*t < ε := by
    have hmul : δ*(|b|+1)=ε := div_mul_cancel₀ _ (by positivity)
    rw [← hmul]
    exact mul_lt_mul_of_pos_left (by linarith [le_abs_self b,ht.2]) hδ
  rw [hJ t ht,ringClock,Real.log_div (Real.exp_pos _).ne' (Real.exp_pos _).ne',Real.log_exp,Real.log_exp,
    ← heq,Real.dist_eq,zero_sub,abs_neg,← sub_div,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2),abs_sub_comm]
  rw [Real.norm_eq_abs] at hi
  linarith

/-- On every compact classical time slab the logarithm of the quotient of the vortex
ring clock by the meridional determinant converges uniformly to zero. -/
theorem euler_log_ringClock_ratio_uniform {α b : ℝ} (χ : RingCutoff) (hp : 0 < α) (hα : α < 1/3)
    {I : Set ℝ} {u₀ : Space → Space} {u : Space → ℝ → Space} {p : Space → ℝ → ℝ}
    {φ : Plane → ℝ → Plane} {q : ℝ → ℝ → ℝ → ℝ}
    (he : ClassicalEulerOn α I u₀ u p) (hn : NoSwirlOn I u) (hf : IsMeridionalFlowOn I u φ)
    (hI : Icc 0 b ⊆ I)
    (hrep : ∀ s ∈ Icc 0 b, (u · s) = fun x => (4*Real.pi)⁻¹ • ∫ y, biotIntegrand (azimuthalVorticity (q s)) x y)
    (hq : ∀ s ∈ Icc 0 b, Measurable (Function.uncurry (q s)) ∧ Continuous (azimuthalVorticity (q s)) ∧
      HasCompactSupport (azimuthalVorticity (q s)) ∧ (∀ r z, q s r (-z) = -q s r z) ∧
      ∃ H : ℝ, 0 ≤ H ∧ ∀ x y, ‖azimuthalVorticity (q s) x-azimuthalVorticity (q s) y‖ ≤ H*‖x-y‖^α)
    (ht : ∀ s ∈ Icc 0 b, ∀ y ∈ Upper, q s (φ y s).1 (φ y s).2 = (φ y s).1/y.1 * initialVorticity α χ y.1 y.2) :
    TendstoUniformlyOn (fun N t => Real.log (ringClock (labelStrain (ringMeasure α χ) φ) N t/meridionalClock φ t))
      (fun _ => 0) atTop (Icc 0 b) := by
  have plane (s : ℝ) (hs : s ∈ Icc 0 b) (r : ℝ) : u (meridionalEmbedding (r,0)) s 2 = 0 := by
    change (u · s) _ 2 = 0
    rw [hrep s hs]
    exact biotSavart_equatorial_zero (hq s hs).2.1 (hq s hs).2.2.1 (hq s hs).2.2.2.1 r
  have geom (s : ℝ) (hs : s ∈ Icc 0 b) := meridionalFlow_image he hn hf hs.1
    ((Icc_subset_Icc_right hs.2).trans hI) (fun t ht' => plane t ((Icc_subset_Icc_right hs.2) ht'))
  apply log_ringClock_ratio_uniform (he.continuousOn_axial_strain.mono hI) _ _
    (euler_ring_series_uniform χ hp hα he hn hf hI hrep hq ht).2
  · exact fun n => (labelStrain_continuousOn_interval χ hp hα n (meridionalFlow_joint_continuous he hf hI)
      (fun y hr hz s hs => ((geom s hs).2.2.mapsTo ⟨hr,hz⟩).2)).2
  · intro s hs
    have sub : Icc 0 s ⊆ Icc 0 b := Icc_subset_Icc_right hs.2
    exact eulerClock_eq_exp_axial_strain he hn hf hs.1 (sub.trans hI)
      (meridionalFlow_joint_continuous he hf (sub.trans hI))
      (meridionalFlow_derivative_joint_continuous he hf (sub.trans hI)) (fun t h => (geom t (sub h)).1)

end
end EulerBlowup
