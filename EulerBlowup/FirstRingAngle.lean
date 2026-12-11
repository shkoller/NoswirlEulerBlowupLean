import EulerBlowup.FirstRingEnergy
import EulerBlowup.ActiveFlowEstimates
import EulerBlowup.AngularFlux
import EulerBlowup.AngularSelfStage
import EulerBlowup.GreenVirialSource

/-! The integrated angular inequality before the first stopping time. -/
namespace EulerBlowup
open Set MeasureTheory Real
noncomputable section
local notation "Plane" => ℝ × ℝ
local notation "Upper" => SProd.sprod (Ioi (0:ℝ)) (Ioi (0:ℝ))

/-- Before the first threshold the set of labels which reach r>4z has measure
strictly less than one quarter of the first vortex ring. The Green estimate
is propagated on the trial interval from the finer radial bounds. -/
theorem euler_first_ring_angle {α b : ℝ} (χ : RingCutoff) (hp : 0<α) (hα : α<1/3)
    {I : Set ℝ} {T : WithTop ℝ} {u : Space → ℝ → Space} {p : Space → ℝ → ℝ}
    {φ : Plane → ℝ → Plane} {q : ℝ → ℝ → ℝ → ℝ}
    (he : ClassicalEulerOn α I (initialVelocity α χ) u p) (hn : NoSwirlOn I u) (hf : IsMeridionalFlowOn I u φ)
    (hI : Icc 0 b ⊆ I)
    (hrep : ∀ t∈Icc 0 b, (u · t) = fun x => (4*π)⁻¹ • ∫ y, biotIntegrand (azimuthalVorticity (q t)) x y)
    (hq : ∀ t∈Icc 0 b, Continuous (azimuthalVorticity (q t)) ∧ HasCompactSupport (azimuthalVorticity (q t)) ∧ ∀ r z, q t r (-z) = -q t r z)
    (ht : ∀ t∈Icc 0 b, ∀ Y∈Upper, q t (φ Y t).1 (φ Y t).2 = (φ Y t).1/Y.1*initialVorticity α χ Y.1 Y.2)
    (hrad : ∀ t∈Icc 0 b, ∀ k > 0, ∀ Y∈upperRing α χ k,
      (φ Y t).1 ≤ 5*exp (-2*(1-3*beta α)*lambda α*((2:ℝ)^k-1))*initialZ α k)
    (hcap : b ≤ 2*((10:ℝ)^22*lambda α)^8) {s : ℝ} (hs : s∈Icc 0 b)
    (hbT : (b:WithTop ℝ)<T) (hstop : (s:WithTop ℝ) ≤ thresholdStop α T (nextLabelClock α χ φ) 0) :
    let μ := ringMeasure α χ 0
    μ.real {Y | 4*(φ Y s).2 < (φ Y s).1} < μ.real univ/4 := by
  let μ := ringMeasure α χ 0
  letI := ringMeasure_isFiniteMeasure α χ 0 hp hα
  let m := μ.real univ
  have hm : 0<m := lt_of_lt_of_le (by positivity [initialR_pos α hp hα 0,initialZ_pos α 0] : 0 < initialR α 0^(1+α)*initialZ α 0/16) (ringMeasure_mass_lower α χ 0 hp hα)
  let X := fun t Y => meridionalEmbedding (φ Y t)
  let U := fun t Y => u (X t Y) t
  let W := fun t Y => transportedRingVelocity α χ (φ · t) (q t) 0 (X t Y)
  let V := fun t Y => ∑' i : ℕ, transportedRingVelocity α χ (φ · t) (q t) (0+1+i) (X t Y)
  let f := fun t Y (v : Space) => angularMultiplier ((φ Y t).1/(φ Y t).2) *
    (((φ Y t).2*v 0-(φ Y t).1*v 2)/(φ Y t).2^2)
  let F := fun t => ∫ Y, f t Y (W t Y) ∂μ
  let H := fun t => ∫ Y, f t Y (V t Y) ∂μ
  have hclock : -log (ringClock (labelStrain (ringMeasure α χ) φ) 0 b) ≤ lambda α*((2:ℝ)^0-1)+1e-40 := by
    rw [ringClock_empty];norm_num
  have hE (t : ℝ) (h : t∈Icc 0 b) := euler_first_ring_energy χ hp hα he hn hf hI hrep hq ht hrad hcap h
  have hself := euler_angular_self_stage χ hp hα 0 he hn hf hI hs hbT hstop hrep hq
    (fun t h Y hy => ht t h Y ⟨hy.1,hy.2.1⟩) hclock (fun t h => by
      simp only [ringClock_empty,one_pow,one_mul]
      apply (hE t h).le.trans
      apply mul_le_mul_of_nonneg_right _ measureReal_nonneg
      apply mul_le_mul_of_nonneg_right _ (rpow_nonneg (initialR_pos α hp hα 0).le _)
      linarith [exp_le_one_iff.mpr (by norm_num : (-100:ℝ)≤0)])
  have hfine := euler_stage_finer_angular χ hp hα 0 he hn hf hI hrep hq ht hrad hcap hs
  change IntervalIntegrable F volume 0 s ∧ (∫ t in (0:ℝ)..s, |F t|)/m < 1e-13 at hself
  change IntervalIntegrable H volume 0 s ∧ (∫ t in (0:ℝ)..s, |H t|)/m < exp (-100) at hfine
  have hplane (t : ℝ) (h : t∈Icc 0 b) (r : ℝ) : u (meridionalEmbedding (r,0)) t 2=0 := by
    change (u · t) _ 2=0
    rw [hrep t h];exact biotSavart_equatorial_zero (hq t h).1 (hq t h).2.1 (hq t h).2.2 r
  have geom (t) (h : t∈Icc 0 b) := meridionalFlow_image he hn hf h.1 ((Icc_subset_Icc_right h.2).trans hI)
    (fun t' h' => hplane t' (Icc_subset_Icc_right h.2 h'))
  have hsplit (t : ℝ) (h : t∈Icc 0 b) :
      (∫ Y, f t Y (U t Y) ∂μ) = F t+H t := by
    let A := upperRing α χ 0
    have G := geom t h
    have hφ := hf.2.1 t (hI h)
    have hpos (Y) (hy : Y∈A) := G.2.2.mapsTo (show Y∈Upper from ⟨hy.1,hy.2.1⟩)
    have hsub (Y : Plane) : U t Y-W t Y=V t Y := by
      have E := transportedRingVelocity_tail_eq χ hp hα 0 hφ.continuous G.2.1 G.2.2.surjOn
        (hq t h).1 (hq t h).2.1 (hq t h).2.2 (ht t h) (X t Y)
      rw [←congrFun (hrep t h) (X t Y)] at E
      simpa only [U,W,V,Finset.sum_range_one,Nat.zero_add] using E
    have hX : Continuous (X t) := meridionalEmbedding.continuous.comp hφ.continuous
    have hU : Continuous (U t) := (he.space_regular t (hI h)).1.1.continuous.comp hX
    have hW : Continuous (W t) := by
      have hsource := transported_isolatedRing_source_contDiff χ hp hα 0 hφ G.2.1 hpos
        (fun y _ => euler_meridional_volume he hn hf hI y h) (fun y hy => ht t h y ⟨hy.1,hy.2.1⟩) (hq t h).2.2
      dsimp only [W]
      rw [transportedRingVelocity_eq_isolated χ hp hα 0 hφ.continuous]
      exact (isolated_biotSavart_contDiff hsource.1 hsource.2).continuous.comp hX
    have hV : Continuous (V t) := (hU.sub hW).congr (fun x => hsub x)
    have hint (v : Plane → Space) (hv : Continuous v) : Integrable (fun Y => f t Y (v Y)) μ := by
      have hr := hφ.continuous.fst.continuousOn (s:=A)
      have hz := hφ.continuous.snd.continuousOn (s:=A)
      have hzp (y : Plane) (hy : y∈A) : (φ y t).2 ≠ 0 := (show 0<(φ y t).2 from (hpos y hy).2).ne'
      have hv' (i : Fin 3) := ((PiLp.continuous_apply 2 _ i).comp hv).continuousOn (s:=A)
      have hc : ContinuousOn (fun Y => f t Y (v Y)) A :=
        (angularMultiplier_continuous.comp_continuousOn (hr.div hz hzp)).mul
          (((hz.mul (hv' 0)).sub (hr.mul (hv' 2))).div (hz.pow 2) (fun y hy => pow_ne_zero _ (hzp y hy)))
      have hi := hc.integrableOn_compact (μ:=μ) (isCompact_upperRing χ 0 hp hα)
      rwa [IntegrableOn,Measure.restrict_eq_self_of_ae_mem (ringMeasure_ae_mem_upperRing α χ 0)] at hi
    change _ = (∫ Y, f t Y (W t Y) ∂μ)+(∫ Y, f t Y (V t Y) ∂μ)
    rw [←integral_add (hint _ hW) (hint _ hV)]
    apply integral_congr_ae
    apply ae_of_all
    intro y
    change f t y (U t y) = f t y (W t y) + f t y (V t y)
    rw [←hsub y]
    simp only [f,PiLp.sub_apply]
    ring
  have incl : Icc 0 s ⊆ Icc 0 b := Icc_subset_Icc_right hs.2
  have hmass := angular_exit_mass_le_euler_flux χ hp hα 0 he hf (incl.trans hI) hs.1
    (fun Y hy t h => ((geom t (incl h)).2.2.mapsTo (show Y∈Upper from ⟨hy.1,hy.2.1⟩)).2)
  have heq : (∫ t in (0:ℝ)..s, ∫ Y, angularMultiplier ((φ Y t).1/(φ Y t).2) *
      ((U t Y 0*(φ Y t).2-(φ Y t).1*U t Y 2)/(φ Y t).2^2) ∂μ) = ∫ t in (0:ℝ)..s, F t+H t := by
    apply intervalIntegral.integral_congr
    intro t h; rw [uIcc_of_le hs.1] at h
    dsimp only
    rw [←hsplit t (incl h)]
    apply integral_congr_ae
    exact ae_of_all _ (fun y => by dsimp only [f];rw [mul_comm (U t y 0)])
  change μ.real _ ≤ _ at hmass
  rw [heq,intervalIntegral.integral_add hself.1 hfine.1] at hmass
  have h₁ := intervalIntegral.integral_mono_on hs.1 hself.1 hself.1.abs (fun t _ => le_abs_self (F t))
  have h₂ := intervalIntegral.integral_mono_on hs.1 hfine.1 hfine.1.abs (fun t _ => le_abs_self (H t))
  have hsmall : exp (-100:ℝ) ≤ 1/101 := by
    rw [exp_neg,one_div]
    exact inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp (100:ℝ)])
  have H₁ := (div_lt_iff₀ hm).mp hself.2
  have H₂ := (div_lt_iff₀ hm).mp hfine.2
  change μ.real _ < m/4
  linarith only [hmass,h₁,h₂,H₁,H₂,mul_le_mul_of_nonneg_right hsmall hm.le,hm]

/-- The first vortex ring supplies the active label mass in Section 6a on its
entire trial interval. The trial hypotheses concern only the finer radii. -/
theorem euler_first_ring_active_mass {α b : ℝ} (χ : RingCutoff) (hp : 0<α) (hα : α<1/3)
    {I : Set ℝ} {T : WithTop ℝ} {u : Space → ℝ → Space} {p : Space → ℝ → ℝ}
    {φ : Plane → ℝ → Plane} {q : ℝ → ℝ → ℝ → ℝ}
    (he : ClassicalEulerOn α I (initialVelocity α χ) u p) (hn : NoSwirlOn I u) (hf : IsMeridionalFlowOn I u φ)
    (hI : Icc 0 b ⊆ I)
    (hrep : ∀ t∈Icc 0 b, (u · t) = fun x => (4*π)⁻¹ • ∫ y, biotIntegrand (azimuthalVorticity (q t)) x y)
    (hq : ∀ t∈Icc 0 b, Continuous (azimuthalVorticity (q t)) ∧ HasCompactSupport (azimuthalVorticity (q t)) ∧ ∀ r z, q t r (-z) = -q t r z)
    (ht : ∀ t∈Icc 0 b, ∀ Y∈Upper, q t (φ Y t).1 (φ Y t).2 = (φ Y t).1/Y.1*initialVorticity α χ Y.1 Y.2)
    (hrad : ∀ t∈Icc 0 b, ∀ k > 0, ∀ Y∈upperRing α χ k,
      (φ Y t).1 ≤ 5*exp (-2*(1-3*beta α)*lambda α*((2:ℝ)^k-1))*initialZ α k)
    (hcap : b ≤ 2*((10:ℝ)^22*lambda α)^8) {s : ℝ} (hs : s∈Icc 0 b)
    (hbT : (b:WithTop ℝ)<T) (hstop : (s:WithTop ℝ) ≤ thresholdStop α T (nextLabelClock α χ φ) 0) :
    let μ := ringMeasure α χ 0
    let good := activeLabels φ s (initialR α 0) (initialZ α 0) 1
    5/16*μ.real univ ≤ μ.real good ∧ initialR α 0^(1+α)*initialZ α 0/64 ≤ μ.real good := by
  let μ := ringMeasure α χ 0
  letI := ringMeasure_isFiniteMeasure α χ 0 hp hα
  have hplane (t : ℝ) (h : t∈Icc 0 b) (r : ℝ) : u (meridionalEmbedding (r,0)) t 2=0 := by
    change (u · t) _ 2=0
    rw [hrep t h];exact biotSavart_equatorial_zero (hq t h).1 (hq t h).2.1 (hq t h).2.2 r
  have geom (t) (h : t∈Icc 0 b) := meridionalFlow_image he hn hf h.1 ((Icc_subset_Icc_right h.2).trans hI)
    (fun t' h' => hplane t' (Icc_subset_Icc_right h.2 h'))
  have pos (t) (h : t∈Icc 0 b) (Y) (hy : Y∈upperRing α χ 0) := (geom t h).2.2.mapsTo (show Y∈Upper from ⟨hy.1,hy.2.1⟩)
  have angle := euler_first_ring_angle χ hp hα he hn hf hI hrep hq ht hrad hcap hs hbT hstop
  have axial := euler_first_axial_bootstrap χ hp hα he hn hf hI hrep hq ht hrad hcap hs
  obtain ⟨c,hc,hsep⟩ := meridionalFlow_uniform_separation he hf hI
  let w := fun t Y => transportedRingVelocity α χ (φ · t) (q t) 0 (meridionalEmbedding (φ Y t)) 2
  have hneg : (∫ t in (0:ℝ)..s, ∫ Y, w t Y ∂μ) ≤ 0 := by
    rw [intervalIntegral.integral_of_le hs.1]
    apply setIntegral_nonpos measurableSet_Ioc
    intro t h
    have h' : t∈Icc 0 b := ⟨h.1.le,h.2.trans hs.2⟩
    have hc' := hf.2.1 t (hI h')
    have heq : w t =ᵐ[μ] verticalPairVelocity μ (φ · t) :=
      (ringMeasure_ae_mem_upperRing α χ 0).mono (fun y hy => transportedRingVelocity_vertical_eq χ hp hα 0
        (hq t h').1 (hq t h').2.1 (hq t h').2.2 (fun y _ => hc'.differentiable one_ne_zero y)
        (geom t h').2.1.injOn (pos t h') (fun y _ => euler_meridional_volume he hn hf hI y h')
        (fun y hy => ht t h' y ⟨hy.1,hy.2.1⟩) hy)
    exact (integral_congr_ae heq).le.trans (verticalPair_symmetrized_ring χ 0 hp hα hc'.continuous (pos t h') hc
      (fun x _ y _ => hsep t h' x y)).2.2.2.le
  have h₀ : (∫ Y : Plane, Y.2 ∂μ) ≤ 2*μ.real univ := by
    have H := integral_mono_ae (integrable_continuous_ringMeasure χ hp hα 0 continuous_snd)
      (integrable_const (μ:=μ) (2:ℝ)) ((ringMeasure_ae_mem_upperRing α χ 0).mono
        (fun y hy => by simpa using (upperRing_axial_bounds hy).2.le))
    simpa [smul_eq_mul,mul_comm] using H
  refine activeLabels_mass_of_flow_estimates hp hα χ 0 φ s 1 (by norm_num)
    ((ringMeasure_ae_mem_upperRing α χ 0).mono (fun y hy => (show 0<(φ y s).2 from (pos s hs y hy).2).le))
    (integrable_continuous_ringMeasure χ hp hα 0 (hf.2.1 s (hI hs)).continuous.snd) ?_ angle.le ?_
  · change (∫ Y, (φ Y s).2 ∂μ) - (∫ t in (0:ℝ)..s, ∫ Y, w t Y ∂μ) < 1.005*(∫ Y : Plane, Y.2 ∂μ) at axial
    simp only [initialZ_zero,one_pow,mul_one]
    linarith only [axial,hneg,h₀,measureReal_nonneg (μ:=μ) (s:=univ)]
  · exact narrow_cylinder_mass χ hp hα 0 (hf.2.1 s (hI hs)).continuous.measurable (J:=1) (by norm_num)
      (fun y _ => (hf.2.1 s (hI hs)).differentiable one_ne_zero y) (geom s hs).2.1.injOn
      (pos s hs) (fun y _ => euler_meridional_volume he hn hf hI y hs)

end
end EulerBlowup
