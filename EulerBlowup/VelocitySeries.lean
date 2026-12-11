import EulerBlowup.TerminalRings
import EulerBlowup.MeridionalImage
import EulerBlowup.EulerMeridionalVolume
import EulerBlowup.EquatorialVelocity

/-! The actual Biot–Savart series on transported vortex rings and terminal continuation. -/
namespace EulerBlowup
open Set MeasureTheory Filter
noncomputable section
local notation "Plane" => ℝ × ℝ
local notation "Upper" => SProd.sprod (Ioi (0:ℝ)) (Ioi (0:ℝ))

/-- The velocity induced by the current Cartesian images of both rings of
index n, at any Cartesian observation point. -/
def transportedRingVelocity (α : ℝ) (χ : RingCutoff) (φ : Plane → Plane) (q : ℝ → ℝ → ℝ)
    (n : ℕ) (x : Space) : Space :=
  (4*Real.pi)⁻¹ • ∫ y in reflectedCylindricalRing (φ '' upperRing α χ n), biotIntegrand (azimuthalVorticity q) x y

theorem transportedRingVelocity_hasSum {α : ℝ} (χ : RingCutoff) (hp : 0 < α) (hα : α < 1/3)
    {φ : Plane → Plane} {q : ℝ → ℝ → ℝ} (hφ : Continuous φ) (hinj : Function.Injective φ)
    (hsurj : SurjOn φ Upper Upper) (hc : Continuous (azimuthalVorticity q)) (hs : HasCompactSupport (azimuthalVorticity q))
    (ho : ∀ r z, q r (-z) = -q r z)
    (ht : ∀ Y ∈ Upper, q (φ Y).1 (φ Y).2 = (φ Y).1/Y.1 * initialVorticity α χ Y.1 Y.2) (x : Space) :
    HasSum (fun n => transportedRingVelocity α χ φ q n x)
      ((4*Real.pi)⁻¹ • ∫ y, biotIntegrand (azimuthalVorticity q) x y) := by
  let S := fun n => reflectedCylindricalRing (φ '' upperRing α χ n)
  let f := biotIntegrand (azimuthalVorticity q) x
  have hm (n : ℕ) : MeasurableSet (S n) :=
    (isCompact_reflectedCylindricalRing ((isCompact_upperRing χ n hp hα).image hφ)).measurableSet
  have hd : Pairwise (fun i j => Disjoint (S i) (S j)) := by
    intro m n hmn
    exact (disjoint_image_of_injective hinj (upperRing_pairwiseDisjoint α χ hp hα hmn)).preimage _
  have hvol : (∫ y in ⋃ n, S n, f y) = ∫ y, f y := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro y hy
    have hzero : azimuthalVorticity q y = 0 := Function.notMem_support.mp
      (fun hh => hy (transportedVorticity_support χ ho hsurj ht hh))
    simp [f,biotIntegrand,hzero,cartesianCross]
  have h := (hasSum_integral_iUnion hm hd (biotIntegrand_integrable hc hs x).integrableOn).const_smul ((4*Real.pi)⁻¹)
  rw [hvol] at h
  exact h

theorem transportedRingVelocity_bound {α : ℝ} (χ : RingCutoff) (hp : 0 < α) (hα : α < 1/3)
    {φ : Plane → Plane} {q : ℝ → ℝ → ℝ} (hc : Continuous (azimuthalVorticity q)) (hs : HasCompactSupport (azimuthalVorticity q))
    (ho : ∀ r z, q r (-z) = -q r z) (n : ℕ) (hd : ∀ Y ∈ upperRing α χ n, DifferentiableAt ℝ φ Y)
    (hi : InjOn φ (upperRing α χ n)) (hpos : ∀ Y ∈ upperRing α χ n, 0 < (φ Y).1 ∧ 0 < (φ Y).2)
    (hj : ∀ Y ∈ upperRing α χ n, (φ Y).1 * LinearMap.det (fderiv ℝ φ Y).toLinearMap = Y.1)
    (ht : ∀ Y ∈ upperRing α χ n, q (φ Y).1 (φ Y).2 = (φ Y).1/Y.1 * initialVorticity α χ Y.1 Y.2)
    {ρ : ℝ} (hρ : ∀ Y ∈ upperRing α χ n, (φ Y).1 ≤ ρ) (x : Space) :
    ‖transportedRingVelocity α χ φ q n x‖ ≤ initialR α n^(α-1)*ρ*transportedRingVolumeRadius α χ n := by
  let A := upperRing α χ n
  let S := reflectedCylindricalRing (φ '' A)
  have hS : IsCompact S := isCompact_reflectedCylindricalRing ((isCompact_upperRing χ n hp hα).image_of_continuousOn
    (fun Y hy => (hd Y hy).continuousAt.continuousWithinAt))
  have hvol := volumeReal_transported_reflectedRing χ hp hα n hd hi hpos hj
  have ha := transportedRingVolumeRadius_pos χ hp hα n
  have hSvol : volume.real S ≤ 2*(transportedRingVolumeRadius α χ n)^3 := by
    rw [transportedRingVolumeRadius_cube χ hp hα,hvol]; exact le_of_eq (by ring)
  have hρ₀ : 0 ≤ ρ := by
    by_contra! hρneg
    have hempty : A = ∅ := eq_empty_iff_forall_notMem.mpr fun Y hy => (hρneg.not_ge ((hpos Y hy).1.le.trans (hρ Y hy)))
    have hz : (∫ Y in A, Y.1) = 0 := by simp [hempty]
    have he : (transportedRingVolumeRadius α χ n)^3 = 0 := by
      rw [transportedRingVolumeRadius_cube χ hp hα]; rw [show (∫ Y in upperRing α χ n, Y.1) = 0 from hz,mul_zero]
    exact (pow_ne_zero 3 ha.ne') he
  have hR : 0 ≤ initialR α n^(α-1) := Real.rpow_nonneg (initialR_pos α hp hα n).le _
  apply biotSavart_restrict_volume hc hs hS.measurableSet hS.measure_ne_top (mul_nonneg hR hρ₀) _ ha hSvol
  intro y hy
  obtain ⟨Y,hY,he⟩ := hy
  have heq : (φ Y).1 = cylindricalRadius y := congrArg Prod.fst he
  exact (transportedVorticity_norm_on_ring χ hp hα n ho hpos ht ⟨Y,hY,he⟩).trans
    (mul_le_mul_of_nonneg_left (heq ▸ hρ Y hY) hR)

/-- In the terminal branch the fine radial estimate supplies the entire bound
in the Lagrangian BKM integral. Vorticity transport and the full Biot–Savart
representation give both the series and its uniform tail bound. -/
theorem terminalRingBounds_of_euler_transport {α T ε : ℝ} (χ : RingCutoff) (hp : 0 < α) (hα : α < 1/3)
    (k : ℕ) {u₀ : Space → Space} {u : Space → ℝ → Space} {p : Space → ℝ → ℝ} {φ : Plane → ℝ → Plane}
    {q : ℝ → ℝ → ℝ → ℝ} (he : ClassicalEulerOn α (Ico 0 T) u₀ u p)
    (hn : NoSwirlOn (Ico 0 T) u) (hf : IsMeridionalFlowOn (Ico 0 T) u φ)
    (J : ℝ → ℝ) (Jring : ℕ → ℝ → ℝ) (hε : 0 < ε) (hj : ∀ t ∈ Ico 0 T, ε ≤ J t)
    (hc : ∀ n ≥ k, ∀ t ∈ Ico 0 T, J t ≤ Jring n t)
    (hr : ∀ n ≥ k, ∀ t ∈ Ico 0 T, ∀ Y ∈ upperRing α χ n, (φ Y t).1 ≤ 4*initialR α n/(Jring n t)^2)
    (hq : ∀ s ∈ Ico 0 T, Continuous (azimuthalVorticity (q s)) ∧ HasCompactSupport (azimuthalVorticity (q s)) ∧
      ∀ r z, q s r (-z) = -q s r z)
    (hrep : ∀ s ∈ Ico 0 T, (u · s) = fun x => (4*Real.pi)⁻¹ • ∫ y, biotIntegrand (azimuthalVorticity (q s)) x y)
    (ht : ∀ s ∈ Ico 0 T, ∀ Y ∈ Upper, q s (φ Y s).1 (φ Y s).2 = (φ Y s).1/Y.1 * initialVorticity α χ Y.1 Y.2) :
    TerminalRingBounds α χ T φ J Jring k := by
  have sub (s : ℝ) (hs : s ∈ Ico 0 T) : Icc 0 s ⊆ Ico 0 T := fun _ h => ⟨h.1,h.2.trans_lt hs.2⟩
  have geom (s : ℝ) (hs : s ∈ Ico 0 T) := meridionalFlow_image he hn hf hs.1 (sub s hs)
    (fun t ht' r => by
      have hu := sub s hs ht'
      change (u · t) _ 2 = 0
      rw [hrep t hu]
      exact biotSavart_equatorial_zero (hq t hu).1 (hq t hu).2.1 (hq t hu).2.2 r)
  let w := fun n x s => transportedRingVelocity α χ (φ · s) (q s) n x
  apply terminalRingBounds_of_euler_series χ hp hα k he hf J Jring hε hj hc hr w
  · intro s hs x
    change HasSum _ ((u · s) x)
    rw [hrep s hs]
    exact transportedRingVelocity_hasSum χ hp hα (hf.2.1 s hs).continuous (geom s hs).2.1
      (geom s hs).2.2.surjOn (hq s hs).1 (hq s hs).2.1 (hq s hs).2.2 (ht s hs) x
  · intro n s hs ρ hρ x
    exact transportedRingVelocity_bound χ hp hα (hq s hs).1 (hq s hs).2.1 (hq s hs).2.2 n
      (fun Y _ => (hf.2.1 s hs).differentiable one_ne_zero Y) (geom s hs).2.1.injOn
      (fun _ hY => (geom s hs).2.2.mapsTo ⟨hY.1,hY.2.1⟩)
      (fun Y _ => euler_meridional_volume he hn hf (sub s hs) Y (right_mem_Icc.mpr hs.1))
      (fun Y hY => ht s hs Y ⟨hY.1,hY.2.1⟩) hρ x

end
end EulerBlowup
