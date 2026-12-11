import EulerBlowup.EulerCompression
import EulerBlowup.PartialCompression
import EulerBlowup.LabelContinuity
import EulerBlowup.GeometricLifetime
import EulerBlowup.EquatorialVelocity
import EulerBlowup.EulerMeridionalVolume
import EulerBlowup.MeridionalImage

/-! The threshold clock comparison for Euler, obtained by integrating the finite partial strains. -/
namespace EulerBlowup
open MeasureTheory Set
noncomputable section
local notation "Plane" => ℝ × ℝ
local notation "Q" => SProd.sprod (Ioi (0:ℝ)) (Ioi (0:ℝ))

/-- All clock comparison premises for Definition 4.1 follow from the vorticity transport,
the cylindrical Jacobian, and the signed Biot–Savart representation on the classical interval.
There is no assumption on the size of the strain, or on any stopping time. -/
theorem thresholdClocks_of_euler_transport {α : ℝ} (χ : RingCutoff) (hp : 0 < α) (hα : α < 1/3)
    {T : WithTop ℝ} {u : Space → ℝ → Space} {p : Space → ℝ → ℝ}
    {φ : Plane → ℝ → Plane} {q : ℝ → ℝ → ℝ → ℝ}
    (I : Set ℝ) (hI : ∀ b : ℝ, (b : WithTop ℝ) < T → Icc 0 b ⊆ I)
    (h : ClassicalEulerOn α I (initialVelocity α χ) u p) (hn : NoSwirlOn I u)
    (hf : IsMeridionalFlowOn I u φ)
    (hc : ∀ b : ℝ, (b : WithTop ℝ) < T → ContinuousOn (fun x : Plane × ℝ => φ x.1 x.2) (univ ×ˢ Icc 0 b))
    (hd : ∀ b : ℝ, (b : WithTop ℝ) < T → ContinuousOn (fun x : Plane × ℝ => fderiv ℝ (φ · x.2) x.1) (univ ×ˢ Icc 0 b))
    (ho : ∀ s ∈ I, φ (0,0) s = (0,0))
    (hquad : ∀ s ∈ I, BijOn (φ · s) Q Q) (hinj : ∀ s ∈ I, Function.Injective (φ · s))
    (hjac : ∀ s ∈ I, ∀ y ∈ Q, (φ y s).1 * LinearMap.det (fderiv ℝ (φ · s) y).toLinearMap = y.1)
    (htp : ∀ s ∈ I, ∀ y ∈ Q, q s (φ y s).1 (φ y s).2 = (φ y s).1 / y.1 * initialVorticity α χ y.1 y.2)
    (hrep : ∀ s ∈ I, (u · s) = fun x => (4*Real.pi)⁻¹ • ∫ y, biotIntegrand (azimuthalVorticity (q s)) x y)
    (hq : ∀ s ∈ I, Measurable (Function.uncurry (q s)) ∧ Continuous (azimuthalVorticity (q s)) ∧
      HasCompactSupport (azimuthalVorticity (q s)) ∧ (∀ r z, q s r (-z) = -q s r z) ∧
      ∃ H : ℝ, 0 ≤ H ∧ ∀ x y, ‖azimuthalVorticity (q s) x - azimuthalVorticity (q s) y‖ ≤ H * ‖x-y‖^α) :
    ThresholdClocks T (meridionalClock φ) (nextLabelClock α χ φ) := by
  let W := fun s => fderiv ℝ (u · s) 0 axialUnitVector 2
  have hsum (k : ℕ) (s : ℝ) (hs : 0 ≤ s) (hsT : (s : WithTop ℝ) < T) :
      W s ≤ ∑ i ∈ Finset.range k, labelStrain (ringMeasure α χ) φ i s := by
    have hi := hI s hsT (right_mem_Icc.mpr hs)
    obtain ⟨hm,hc',hsp,hod,H,hH,hhold⟩ := hq s hi
    have hsig (x : Plane) (hx : x ∈ Q) : q s x.1 x.2 ≤ 0 := by
      obtain ⟨y,hy,rfl⟩ := (hquad s hi).surjOn hx
      rw [htp s hi y hy,initialVorticity_of_pos _ _ hy.1 hy.2,upperVorticity]
      apply mul_nonpos_of_nonneg_of_nonpos (div_nonneg ((hquad s hi).mapsTo hy).1.le hy.1.le)
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Real.rpow_nonneg hy.1.le _))
        (tsum_nonneg (fun _ => mul_nonneg (χ.nonneg _) (χ.nonneg _)))
    dsimp [W]
    rw [hrep s hi, axial_derivative_eq_quadrant hc' hsp hp hH hhold hod]
    apply axial_strain_le_sum_labelStrain χ hp hα s
      (integrableOn_axial_quadrant hm hc' hsp hp hH hhold) hsig (hf.2.1 s hi).continuous (hinj s hi)
      (hquad s hi).mapsTo
    · exact fun _ y _ => (hf.2.1 s hi).differentiable one_ne_zero y
    · exact fun _ y hy => hjac s hi y ⟨hy.1,hy.2.1⟩
    · exact fun _ y hy => htp s hi y ⟨hy.1,hy.2.1⟩
  apply thresholdClocks_of_axial_partials (W := W) (meridionalClock_initial hf.1)
    (fun b hb => h.continuousOn_axial_strain.mono (hI b hb))
  · intro i b hb
    exact (labelStrain_continuousOn_interval χ hp hα i (hc b hb)
      (fun y hr hz s hs => ((hquad s (hI b hb hs)).mapsTo ⟨hr,hz⟩).2)).2
  · exact fun b hb s hs => eulerClock_hasDerivWithinAt h hn hf (hI b hb) (hc b hb) (hd b hb) hs (ho s (hI b hb hs))
  · exact fun s hs hb => by simpa using hsum 0 s hs hb
  · exact hsum

/-- The threshold clocks for the actual regular meridional flow follow from vorticity transport
and Biot–Savart recovery. Oddness gives invariance of the plane of reflection. Solving
from the terminal point identifies the image of the quadrant, and incompressibility gives
the meridional Jacobian. -/
theorem euler_thresholdClocks {α : ℝ} (χ : RingCutoff) (hp : 0 < α) (hα : α < 1/3)
    {T : WithTop ℝ} {u : Space → ℝ → Space} {p : Space → ℝ → ℝ}
    {φ : Plane → ℝ → Plane} {q : ℝ → ℝ → ℝ → ℝ}
    (I : Set ℝ) (hI : ∀ b : ℝ, (b : WithTop ℝ) < T → Icc 0 b ⊆ I)
    (htime : ∀ s ∈ I, 0 ≤ s ∧ (s : WithTop ℝ) < T)
    (h : ClassicalEulerOn α I (initialVelocity α χ) u p) (hn : NoSwirlOn I u)
    (hf : IsMeridionalFlowOn I u φ)
    (htp : ∀ s ∈ I, ∀ y ∈ Q, q s (φ y s).1 (φ y s).2 = (φ y s).1 / y.1 * initialVorticity α χ y.1 y.2)
    (hrep : ∀ s ∈ I, (u · s) = fun x => (4*Real.pi)⁻¹ • ∫ y, biotIntegrand (azimuthalVorticity (q s)) x y)
    (hq : ∀ s ∈ I, Measurable (Function.uncurry (q s)) ∧ Continuous (azimuthalVorticity (q s)) ∧
      HasCompactSupport (azimuthalVorticity (q s)) ∧ (∀ r z, q s r (-z) = -q s r z) ∧
      ∃ H : ℝ, 0 ≤ H ∧ ∀ x y, ‖azimuthalVorticity (q s) x - azimuthalVorticity (q s) y‖ ≤ H * ‖x-y‖^α) :
    ThresholdClocks T (meridionalClock φ) (nextLabelClock α χ φ) := by
  have geom (s : ℝ) (hs : s ∈ I) :=
    meridionalFlow_image h hn hf (htime s hs).1 (hI s (htime s hs).2) (fun t ht r => by
      have hti := hI s (htime s hs).2 ht
      obtain ⟨_,hc,hsp,hod,_⟩ := hq t hti
      change (u · t) _ 2 = 0
      rw [hrep t hti]
      exact biotSavart_equatorial_zero hc hsp hod r)
  exact thresholdClocks_of_euler_transport χ hp hα I hI h hn hf
    (fun b hb => meridionalFlow_joint_continuous h hf (hI b hb))
    (fun b hb => meridionalFlow_derivative_joint_continuous h hf (hI b hb))
    (fun s hs => (geom s hs).1) (fun s hs => (geom s hs).2.2) (fun s hs => (geom s hs).2.1)
    (fun s hs y _ => euler_meridional_volume h hn hf (hI s (htime s hs).2)
      y (right_mem_Icc.mpr (htime s hs).1)) htp hrep hq

end
end EulerBlowup
