import EulerBlowup.EarlyFlowGeometry

/-! Strict improvement of the corrected axial average at positive coarse index. -/
namespace EulerBlowup
open Set MeasureTheory Real Filter
noncomputable section
local notation "Plane" => ℝ × ℝ
local notation "Upper" => SProd.sprod (Ioi (0:ℝ)) (Ioi (0:ℝ))
/-- The derivative comparison is integrated with the clock itself as primitive.
The bound at a first equality is independent of the endpoint. -/
theorem axial_bootstrap_of_clock_slope {n : ℕ} {W : ℕ → ℝ → ℝ} {M V : ℝ → ℝ}
    {b s D L T : ℝ} (hs : s∈Icc 0 b) (hD : 0<D) (hL : 0<L) (hT : 0<T) (hb : b≤T)
    (hw : ∀ i<n, ContinuousOn (W i) (Icc 0 b)) (h0 : M 0=D)
    (hc : ContinuousOn M (Icc 0 b)) (hd : ∀ t∈Ioo 0 b, HasDerivAt M (V t) t)
    (hclock : -log (ringClock W n s) ≤ L)
    (hV : ∀ t∈Ioo 0 b, V t ≤
      (32400/(4000*sqrt L)^2)*(-(∑ i∈Finset.range n, W i t)/2)*D +
      (3*exp (-103)+exp (-110))/T*D) : M s < 1.005*D := by
  let J := ringClock W n
  let c := 32400/(4000*sqrt L)^2*D
  let d := (3*exp (-103)+exp (-110))/T*D
  let g := fun t => M t+c*log (J t)-d*t
  have hj : ContinuousOn J (Icc 0 b) := ringClock_continuousOn_slab hw
  have hg : ContinuousOn g (Icc 0 b) := (hc.add (continuousOn_const.mul (hj.log (fun t _ => (ringClock_pos ..).ne')))).sub
    (continuousOn_const.mul continuous_id.continuousOn)
  have hdiff (t) (h : t∈Ioo 0 b) : HasDerivAt g (V t+c*((∑ i∈Finset.range n,W i t)/2)-d) t := by
    have H := ringClock_hasDerivAt (fun i hi => (hw i hi).mono Ico_subset_Icc_self) h
    have hh := (H.log (ringClock_pos ..).ne')
    rw [mul_div_cancel_left₀ _ (ringClock_pos ..).ne'] at hh
    simpa [g] using ((hd t h).add (hh.const_mul c)).sub ((hasDerivAt_id t).const_mul d)
  have hanti : AntitoneOn g (Icc 0 b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) hg
    · rw [interior_Icc];exact fun t ht => (hdiff t ht).differentiableAt.differentiableWithinAt
    · rw [interior_Icc];intro t ht';rw [(hdiff t ht').deriv];dsimp only [c,d]
      linarith only [hV t ht']
  have H := hanti ⟨le_rfl,hs.1.trans hs.2⟩ hs hs.1
  dsimp only [g,J] at H
  rw [ringClock_initial,log_one,h0,mul_zero,mul_zero,add_zero,sub_zero] at H
  have hC : (4000*sqrt L)^2=16000000*L := by rw [mul_pow,sq_sqrt hL.le];norm_num
  have hcl : c≥0 := mul_nonneg (div_nonneg (by norm_num) (sq_nonneg _)) hD.le
  have hcoef : c*L=0.002025*D := by dsimp [c];rw [hC];field_simp;ring
  have hd' : d*T=(3*exp (-103)+exp (-110))*D := by dsimp [d];field_simp
  have hdt : 0≤d := by dsimp [d]; positivity
  have he : exp (-103:ℝ) < 0.0005 := by
    rw [exp_neg, inv_lt_comm₀ (exp_pos _) (by norm_num)]
    exact lt_of_lt_of_le (by norm_num : (0.0005:ℝ)⁻¹ < 1+103+103^2/2)
      (by nlinarith [quadratic_le_exp_of_nonneg (by norm_num : (0:ℝ)≤103)])
  have he' : exp (-110:ℝ)≤exp (-103:ℝ) := exp_le_exp.mpr (by norm_num)
  nlinarith only [H,hD,mul_le_mul_of_nonneg_left hclock hcl,hcoef,hd',
    mul_le_mul_of_nonneg_left (hs.2.trans hb) hdt,mul_lt_mul_of_pos_right he hD,
    mul_le_mul_of_nonneg_right he' hD.le]

/-- The source and radius estimates imply BA1 on the closed interval.
At a hypothetical first equality with coefficient 2, the differential
comparison gives the strictly smaller coefficient 1.005. -/
theorem euler_active_axial_bootstrap {α b : ℝ} (χ : RingCutoff) (hp : 0<α) (hα : α<1/3)
    (n : ℕ) {I : Set ℝ} {u₀ : Space → Space} {u : Space → ℝ → Space} {p : Space → ℝ → ℝ}
    {φ : Plane → ℝ → Plane} {q : ℝ → ℝ → ℝ → ℝ}
    (he : ClassicalEulerOn α I u₀ u p) (hn : NoSwirlOn I u) (hf : IsMeridionalFlowOn I u φ)
    (hI : Icc 0 b ⊆ I)
    (hrep : ∀ s∈Icc 0 b, (u · s) = fun x => (4*π)⁻¹ • ∫ y, biotIntegrand (azimuthalVorticity (q s)) x y)
    (hq : ∀ s∈Icc 0 b, Measurable (Function.uncurry (q s)) ∧ Continuous (azimuthalVorticity (q s)) ∧
      HasCompactSupport (azimuthalVorticity (q s)) ∧ ∀ r z, q s r (-z) = -q s r z)
    (ht : ∀ s∈Icc 0 b, ∀ Y∈Upper, q s (φ Y s).1 (φ Y s).2=(φ Y s).1/Y.1*initialVorticity α χ Y.1 Y.2)
    (hclock : ∀ s∈Icc 0 b, -log (ringClock (labelStrain (ringMeasure α χ) φ) (n+1) s)≤lambda α*((2:ℝ)^(n+1)-1)+1)
    (hfine : ∀ s∈Icc 0 b, ∀ k>n+1, ∀ Y∈upperRing α χ k, (φ Y s).1≤5*supportClockFloor α k*initialZ α k)
    (hsource : ∀ s∈Icc 0 b, let J := ringClock (labelStrain (ringMeasure α χ) φ) (n+1) s
      let ρ := stageInteriorRadius α n J
      let K := 5*(4000*sqrt (lambda α*((2:ℝ)^(n+2)-1)))*(initialR α n^(α-1)*supportClockFloor α n*initialZ α (n+1))
      ∀ y∈reflectedCylindricalRing (coarseInteriorImage α χ (φ · s) n ρ), ‖y‖<ρ ∧ ‖azimuthalVorticity (q s) y‖*ρ ≤ K*cylindricalRadius y)
    (hrad : ∀ s∈Icc 0 b, ∀ Y∈upperRing α χ (n+1),
      meridionalRadius (φ Y s)≤5*max ((ringClock (labelStrain (ringMeasure α χ) φ) (n+1) s)^2)
        (supportClockFloor α (n+1))*initialZ α (n+1))
    (hcap : b≤2*((10:ℝ)^22*lambda α)^8) {s : ℝ} (hs : s∈Icc 0 b) :
    let μ := ringMeasure α χ (n+1)
    clockCorrectedAxialMean μ φ (ringClock (labelStrain (ringMeasure α χ) φ) (n+1)) s < 1.005*(∫ Y : Plane, Y.2 ∂μ) := by
  let K := Icc (0:ℝ) b
  let μ := ringMeasure α χ (n+1)
  letI := ringMeasure_isFiniteMeasure α χ (n+1) hp hα
  let m := μ.real univ
  let Z := initialZ α (n+1)
  let D := ∫ Y : Plane, Y.2 ∂μ
  let L := lambda α*((2:ℝ)^(n+2)-1)
  let C := 4000*sqrt L
  let T := 2*((10:ℝ)^22*lambda α)^8
  let W := labelStrain (ringMeasure α χ) φ
  let J := ringClock W (n+1)
  let M := clockCorrectedAxialMean μ φ J
  let V := fun t => (∫ Y, u (meridionalEmbedding (φ Y t)) t 2-verticalPairVelocity μ (φ · t) Y-
      (∑ i ∈ Finset.range (n+1), W i t)*(φ Y t).2 ∂μ)/(J t)^2
  have hl := lambda_pos α hp hα
  have hZ : 0<Z := initialZ_pos α _
  have hL : 0<L := mul_pos hl (sub_pos.mpr (one_lt_pow₀ (by norm_num) (by omega)))
  have hT : 0<T := by dsimp [T];positivity
  have hm : 0<m := lt_of_lt_of_le (by positivity [initialR_pos α hp hα (n+1),hZ] : 0 < initialR α (n+1)^(1+α)*Z/16)
    (ringMeasure_mass_lower α χ (n+1) hp hα)
  have Hm : Z*m ≤ D := by
    have h := integral_mono_ae (integrable_const (μ:=μ) Z) (integrable_continuous_ringMeasure χ hp hα (n+1) continuous_snd)
      ((ringMeasure_ae_mem_upperRing α χ (n+1)).mono fun Y hY => (upperRing_axial_bounds hY).1.le)
    simpa [m,D,smul_eq_mul,mul_comm] using h
  have hD : 0<D := (mul_pos hZ hm).trans_le Hm
  have hplane (t) (ht' : t∈K) (r : ℝ) : u (meridionalEmbedding (r,0)) t 2=0 := by
    change (u · t) _ 2=0
    rw [hrep t ht'];exact biotSavart_equatorial_zero (hq t ht').2.1 (hq t ht').2.2.1 (hq t ht').2.2.2 r
  have geom (t) (h : t∈K) := meridionalFlow_image he hn hf h.1 ((Icc_subset_Icc_right h.2).trans hI)
    (fun t' h' => hplane t' (Icc_subset_Icc_right h.2 h'))
  have pos (t) (h:t∈K) (l) (Y) (hY:Y∈upperRing α χ l) := (geom t h).2.2.mapsTo ⟨hY.1,hY.2.1⟩
  have hφ := meridionalFlow_joint_continuous he hf hI
  have hw (i : ℕ) : ContinuousOn (W i) K := (labelStrain_continuousOn_interval χ hp hα i hφ
    (fun y hr hz t ht' => ((geom t ht').2.2.mapsTo ⟨hr,hz⟩).2)).2
  obtain ⟨c,hc,hsep⟩ := meridionalFlow_uniform_separation he hf hI
  have hd t (h:t∈K) : HasDerivWithinAt M (V t) K t :=
    clockCorrectedAxialMean_hasDerivWithinAt χ hp hα (n+1) h he hf hI hφ
      (fun t h => pos t h _) hc (fun t h x _ y _ => hsep t h x y) (fun i _ => hw i)
  have hneg (t) (h:t∈K) (i) : W i t≤0 := by
    unfold W labelStrain
    exact neg_nonpos.mpr (integral_nonneg_of_ae ((ringMeasure_ae_mem_upperRing α χ i).mono (fun y hy => by
      have hz : 0 < (φ y t).2 := (pos t h i y hy).2
      change 0 ≤ axialKernel (φ y t).1 (φ y t).2
      unfold axialKernel; positivity)))
  have hbound (t) (h:t∈Ioo 0 b) (hweak : M t ≤ 2*D) : V t ≤ (32400/C^2)*(-(∑ i∈Finset.range (n+1),W i t)/2)*D +
      (3*exp (-103)+exp (-110))/T*D := by
    let S := ∑ i∈Finset.range (n+1), W i t
    let a := (16200/C^2)*(-S/2)+exp (-103)/T
    let e := (exp (-103)+exp (-110))/T
    let f := fun Y => (u (meridionalEmbedding (φ Y t)) t 2 - verticalPairVelocity μ (φ · t) Y - S*(φ Y t).2)/(J t)^2
    have hk := Ioo_subset_Icc_self h
    have G := geom t hk
    have H₀ : S≤0 := Finset.sum_nonpos fun i _ => hneg t hk i
    have ha : 0≤a := by dsimp only [a];positivity [neg_nonneg.mpr H₀]
    have he' : 0≤e := by dsimp [e];positivity
    have hj := ringClock_pos W (n+1) t
    have hj₁ : J t≤1 := by
      have HH := ringClock_le_earlier (W:=W) (k:=n+1) (s:=0) le_rfl hk.1
        (fun i _ => (hw i).mono (Icc_subset_Icc_right hk.2)) (fun i _ v hv => hneg v (Icc_subset_Icc_right hk.2 hv) i)
      simpa using HH
    have hpoint : ∀ᵐ Y ∂μ, ‖f Y‖ ≤ a*((φ Y t).2/(J t)^2)+e*Z := by
      filter_upwards [ringMeasure_ae_mem_upperRing α χ (n+1)] with Y hY
      have H := active_axial_flow_error χ hp hα n ((hf.2.1 t (hI hk)).differentiable one_ne_zero)
        G.2.1 G.2.2.surjOn G.2.2.mapsTo (fun y => euler_meridional_volume he hn hf hI y hk)
        (ht t hk) (hq t hk).2.1 (hq t hk).2.2.1 (hq t hk).2.2.2 (hq t hk).1 (J t) hj hj₁
        (hclock t hk) (hfine t hk) (hsource t hk) Y hY (hrad t hk Y hY)
      have ev := transportedRingVelocity_vertical_eq χ hp hα (n+1) (hq t hk).2.1 (hq t hk).2.2.1 (hq t hk).2.2.2
        (fun y _ => (hf.2.1 t (hI hk)).differentiable one_ne_zero y) G.2.1.injOn (pos t hk _)
        (fun y _ => euler_meridional_volume he hn hf hI y hk) (fun y hy => ht t hk y ⟨hy.1,hy.2.1⟩) hY
      dsimp only [f]
      rw [Real.norm_eq_abs,abs_div,abs_of_nonneg (sq_nonneg (J t)),←ev,congrFun (hrep t hk) (meridionalEmbedding (φ Y t))]
      exact H
    have hi := (integrable_continuous_ringMeasure χ hp hα (n+1) (hf.2.1 t (hI hk)).continuous.snd).div_const ((J t)^2)
    have hh := norm_integral_le_of_norm_le ((hi.const_mul a).add (integrable_const (μ:=μ) (e*Z))) hpoint
    simp only [Pi.add_apply] at hh
    rw [integral_add (hi.const_mul a) (integrable_const _),integral_const_mul,integral_div ((J t)^2) (fun Y => (φ Y t).2),integral_const,smul_eq_mul] at hh
    have heq : V t=(∫ Y, f Y ∂μ) := by dsimp only [V,f,S];rw [integral_div]
    have upper := (clockCorrectedAxialMean_ge χ hp hα (n+1) hk hφ (fun t h => pos t h _)
      hc (fun t h x _ y _ => hsep t h x y) (W:=W) (fun i _ => hw i)).trans hweak
    rw [Real.norm_eq_abs,←heq] at hh
    have HH := (le_abs_self (V t)).trans hh
    change _ ≤ (32400/C^2)*(-S/2)*D+_
    change V t ≤ a*((∫ Y, (φ Y t).2 ∂μ)/(J t)^2)+m*(e*Z) at HH
    change (∫ Y, (φ Y t).2 ∂μ)/(J t)^2 ≤ 2*D at upper
    calc _ ≤ a*(2*D)+e*D := HH.trans (by
           nlinarith only [mul_le_mul_of_nonneg_left upper ha,mul_le_mul_of_nonneg_left Hm he'])
         _ = _ := by dsimp only [a,e];ring
  have hclk (t : ℝ) (h : t∈K) : -log (J t)≤L := by
    apply (hclock t h).trans
    dsimp [L];rw [pow_succ (2:ℝ) (n+1)]
    have hβ : beta α≤1 := by unfold beta;linarith
    have hlambda₁ : 1≤lambda α := by linarith [beta_mul_lambda_ge α hp hα,mul_le_of_le_one_left hl.le hβ]
    nlinarith only [mul_le_mul_of_nonneg_left (one_le_pow₀ (n:=n+1) (by norm_num : (1:ℝ)≤2)) hl.le,hlambda₁]
  have hM : ContinuousOn M K := fun t h => (hd t h).continuousWithinAt
  have h₀ : M 0 = D := by simp [M,D,clockCorrectedAxialMean,hf.1,J]
  have improve (v : ℝ) (hv : v∈K) (hweak : ∀ t∈Icc 0 v, M t ≤ 2*D) : M v < 1.005*D := by
    have sub : Icc 0 v ⊆ K := Icc_subset_Icc_right hv.2
    have sub' : Ioo 0 v ⊆ Ioo 0 b := fun _ h => ⟨h.1,h.2.trans_le hv.2⟩
    exact axial_bootstrap_of_clock_slope (right_mem_Icc.mpr hv.1) hD hL hT (hv.2.trans hcap)
      (fun i _ => (hw i).mono sub) h₀ (hM.mono sub)
      (fun t h => (hd t (sub (Ioo_subset_Icc_self h))).hasDerivAt (Icc_mem_nhds (sub' h).1 (sub' h).2))
      (hclk v hv) (fun t h => hbound t (sub' h) (hweak t (Ioo_subset_Icc_self h)))
  exact close_uniform_barrier (A:={(0:Plane)}) (f:=fun _ t => M t) isCompact_singleton
    (hM.comp continuous_snd.continuousOn (fun _ h => h.2)) (fun _ _ => by change M 0 < 2*D; rw [h₀];linarith only [hD])
    (show 1.005*D≤2*D by linarith only [hD]) (fun t h weak _ _ =>
      improve t h (fun v hv => weak v hv 0 (mem_singleton _))) s hs 0 (mem_singleton _)

end
end EulerBlowup
