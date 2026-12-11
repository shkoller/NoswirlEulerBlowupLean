import EulerBlowup.ActiveRingAngle
import EulerBlowup.ActiveAxialBootstrap

/-! The labels producing axial strain on every positive-index vortex ring. -/
namespace EulerBlowup
open Set MeasureTheory Real
noncomputable section
local notation "Plane" => ℝ × ℝ
local notation "Upper" => SProd.sprod (Ioi (0:ℝ)) (Ioi (0:ℝ))

/-- The signed axial mean, angular bound, and preserved cylindrical
volume give the good-label lower bound on the closed trial interval. -/
theorem euler_active_ring_mass {α b : ℝ} (χ : RingCutoff) (hp : 0<α) (hα : α<1/3)
    (n : ℕ) {I : Set ℝ} {T : WithTop ℝ} {u : Space → ℝ → Space} {p : Space → ℝ → ℝ}
    {φ : Plane → ℝ → Plane} {q : ℝ → ℝ → ℝ → ℝ}
    (he : ClassicalEulerOn α I (initialVelocity α χ) u p) (hn : NoSwirlOn I u) (hf : IsMeridionalFlowOn I u φ)
    (hI : Icc 0 b ⊆ I)
    (hrep : ∀ s∈Icc 0 b, (u · s) = fun x => (4*π)⁻¹ • ∫ y, biotIntegrand (azimuthalVorticity (q s)) x y)
    (hq : ∀ s∈Icc 0 b, Measurable (Function.uncurry (q s)) ∧ Continuous (azimuthalVorticity (q s)) ∧ HasCompactSupport (azimuthalVorticity (q s)) ∧ ∀ r z, q s r (-z) = -q s r z)
    (ht : ∀ s∈Icc 0 b, ∀ Y∈Upper, q s (φ Y s).1 (φ Y s).2=(φ Y s).1/Y.1*initialVorticity α χ Y.1 Y.2)
    (hfine : ∀ s∈Icc 0 b, ∀ k>n+1, ∀ Y∈upperRing α χ k, (φ Y s).1 ≤ 5*supportClockFloor α k*initialZ α k)
    (hsource : ∀ s∈Icc 0 b, let J := ringClock (labelStrain (ringMeasure α χ) φ) (n+1) s
      let ρ := stageInteriorRadius α n J
      let K := 5*(4000*sqrt (lambda α*((2:ℝ)^(n+2)-1)))*(initialR α n^(α-1)*supportClockFloor α n*initialZ α (n+1))
      ∀ y∈reflectedCylindricalRing (coarseInteriorImage α χ (φ · s) n ρ), ‖y‖<ρ ∧ ‖azimuthalVorticity (q s) y‖*ρ ≤ K*cylindricalRadius y)
    (hrad : ∀ s∈Icc 0 b, ∀ Y∈upperRing α χ (n+1), let J := ringClock (labelStrain (ringMeasure α χ) φ) (n+1) s
      meridionalRadius (φ Y s)≤5*max (J^2) (supportClockFloor α (n+1))*initialZ α (n+1) ∧ J^2*(φ Y s).1≤5*initialR α (n+1))
    (hcap : b≤2*((10:ℝ)^22*lambda α)^8) {s : ℝ} (hs : s∈Icc 0 b)
    (hclock : ∀ t∈Icc 0 b, -log (ringClock (labelStrain (ringMeasure α χ) φ) (n+1) t) ≤
        lambda α*((2:ℝ)^(n+1)-1)+1e-40)
    (hbT : (b:WithTop ℝ)<T) (hstop : (s:WithTop ℝ)≤thresholdStop α T (nextLabelClock α χ φ) (n+1)) :
    let μ := ringMeasure α χ (n+1)
    let J := ringClock (labelStrain (ringMeasure α χ) φ) (n+1) s
    let good := activeLabels φ s (initialR α (n+1)) (initialZ α (n+1)) J
    5/16*μ.real univ ≤ μ.real good ∧ initialR α (n+1)^(1+α)*initialZ α (n+1)/64 ≤ μ.real good := by
  let μ := ringMeasure α χ (n+1)
  letI := ringMeasure_isFiniteMeasure α χ (n+1) hp hα
  let W := labelStrain (ringMeasure α χ) φ
  let J := ringClock W (n+1)
  let Z := initialZ α (n+1)
  have hclock' t (ht' : t∈Icc 0 b) : -log (J t) ≤ lambda α*((2:ℝ)^(n+1)-1)+1 :=
    (hclock t ht').trans (add_le_add_right (by norm_num : (1e-40:ℝ)≤1) _)
  have q' t (h : t∈Icc 0 b) := (hq t h).2
  have angle := euler_active_ring_angle χ hp hα n he hn hf hI hrep q' ht hfine hsource hrad hcap hs hclock hbT hstop
  have axial := euler_active_axial_bootstrap χ hp hα n he hn hf hI hrep hq ht hclock' hfine hsource
    (fun t h Y hy => (hrad t h Y hy).1) hcap hs
  have plane t (h : t∈Icc 0 b) r : u (meridionalEmbedding (r,0)) t 2=0 := by
    change (u · t) _ 2=0; rw [hrep t h]
    exact biotSavart_equatorial_zero (q' t h).1 (q' t h).2.1 (q' t h).2.2 r
  have geom t (h : t∈Icc 0 b) := meridionalFlow_image he hn hf h.1 ((Icc_subset_Icc_right h.2).trans hI)
    (fun x hx => plane x (Icc_subset_Icc_right h.2 hx))
  have pos t (h : t∈Icc 0 b) (Y : Plane) (hy : Y∈upperRing α χ (n+1)) :=
    (geom t h).2.2.mapsTo (show Y∈Upper from ⟨hy.1,hy.2.1⟩)
  have hφ := meridionalFlow_joint_continuous he hf hI
  have hw i : ContinuousOn (W i) (Icc 0 b) := (labelStrain_continuousOn_interval χ hp hα i hφ
    (fun y hr hz t h => ((geom t h).2.2.mapsTo ⟨hr,hz⟩).2)).2
  obtain ⟨c,hc,hsep⟩ := meridionalFlow_uniform_separation he hf hI
  have H := (clockCorrectedAxialMean_ge χ hp hα (n+1) hs hφ pos hc
    (fun t h x _ y _ => hsep t h x y) (W:=W) (fun i _ => hw i)).trans axial.le
  have hD : (∫ Y : Plane, Y.2 ∂μ) ≤ 2*Z*μ.real univ := by
    have H' := integral_mono_ae (integrable_continuous_ringMeasure χ hp hα (n+1) continuous_snd)
      (integrable_const (μ:=μ) (2*Z)) ((ringMeasure_ae_mem_upperRing α χ (n+1)).mono
        (fun Y h => (upperRing_axial_bounds h).2.le))
    rw [mul_comm (2*Z)]; simpa only [integral_const,smul_eq_mul] using H'
  have hz : (∫ Y, (φ Y s).2 ∂μ) ≤ 6*Z*(J s)^2*μ.real univ := by
    change (∫ Y, (φ Y s).2 ∂μ)/(J s)^2 ≤ 1.005*(∫ Y : Plane, Y.2 ∂μ) at H
    have hpos := mul_nonneg (initialZ_pos α (n+1)).le (measureReal_nonneg (μ:=μ) (s:=univ))
    apply ((div_le_iff₀ (sq_pos_of_pos (ringClock_pos ..))).mp H).trans
    have he : 1.005*(∫ Y : Plane, Y.2 ∂μ) ≤ 6*Z*μ.real univ := by linarith only [hD,hpos]
    exact (mul_le_mul_of_nonneg_right he (sq_nonneg _)).trans_eq (by ring)
  exact activeLabels_mass_of_flow_estimates hp hα χ (n+1) φ s (J s) (ringClock_pos ..)
    ((ringMeasure_ae_mem_upperRing α χ (n+1)).mono (fun y hy => (pos s hs y hy).2.le))
    (integrable_continuous_ringMeasure χ hp hα (n+1) (hf.2.1 s (hI hs)).continuous.snd)
    hz angle.le (narrow_cylinder_mass χ hp hα (n+1) (hf.2.1 s (hI hs)).continuous.measurable
        (ringClock_pos ..) (fun y _ => (hf.2.1 s (hI hs)).differentiable one_ne_zero y)
        (geom s hs).2.1.injOn (pos s hs) (fun y _ => euler_meridional_volume he hn hf hI y hs))

end
end EulerBlowup
