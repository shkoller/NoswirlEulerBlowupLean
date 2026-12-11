import EulerBlowup.StrainVolume
import EulerBlowup.PartialCompression
import EulerBlowup.VerticalPair
import EulerBlowup.LabelContinuity
import EulerBlowup.CylindricalVolume
import EulerBlowup.InitialVelocityRegularity
import EulerBlowup.VorticitySize

/-! The volume and Biot–Savart bounds for a transported vortex ring and its reflection. -/
namespace EulerBlowup
open Set MeasureTheory Filter Metric
open scoped ContDiff
noncomputable section
local notation "Plane" => ℝ × ℝ
local notation "Upper" => SProd.sprod (Ioi (0:ℝ)) (Ioi (0:ℝ))

/-- The Cartesian set obtained by rotating an upper meridional set and reflecting it. -/
def reflectedCylindricalRing (B : Set Plane) : Set Space :=
  {x | (cylindricalRadius x, |x 2|) ∈ B}

theorem isCompact_reflectedCylindricalRing {B : Set Plane} (hB : IsCompact B) :
    IsCompact (reflectedCylindricalRing B) := by
  obtain ⟨C, hC⟩ := hB.exists_bound_of_continuousOn (continuous_id (X := Plane)).continuousOn
  have hclosed : IsClosed (reflectedCylindricalRing B) :=
    hB.isClosed.preimage
      (cylindricalRadius_lipschitz.continuous.prodMk (PiLp.continuous_apply 2 _ (2 : Fin 3)).abs)
  refine (isCompact_closedBall (0 : Space) (2*max C 0)).of_isClosed_subset hclosed ?_
  intro x hx
  have hkey : ‖(cylindricalRadius x, |x 2|)‖ ≤ max C 0 := (hC _ hx).trans (le_max_left _ _)
  rw [Prod.norm_def, max_le_iff] at hkey
  rw [mem_closedBall, dist_zero_right]
  have hsq : ‖x‖^2 = cylindricalRadius x^2 + x 2^2 := by
    simp [cylindricalRadius, Real.sq_sqrt (by positivity : 0 ≤ x 0^2 + x 1^2),
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  have a : 0 ≤ cylindricalRadius x := Real.sqrt_nonneg _
  have b : 0 ≤ max C 0 := le_max_right _ _
  have c : 0 ≤ |x 2| := abs_nonneg _
  have hr : cylindricalRadius x ≤ max C 0 := by simpa [Real.norm_eq_abs, abs_of_nonneg a] using hkey.1
  have hz : |x 2| ≤ max C 0 := by simpa [Real.norm_eq_abs] using hkey.2
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  nlinarith only [hsq, sq_abs (x 2), pow_le_pow_left₀ a hr 2, pow_le_pow_left₀ c hz 2, sq_nonneg (max C 0)]

/-- Cylindrical integration computes the volume of the two reflected sets. -/
theorem volumeReal_reflectedCylindricalRing {B : Set Plane} (hB : IsCompact B)
    (hpos : B ⊆ Upper) :
    volume.real (reflectedCylindricalRing B) = 4*Real.pi*(∫ p in B, p.1) := by
  let S := reflectedCylindricalRing B
  let f := fun r z : ℝ => B.indicator (fun _ => (1:ℝ)) (r, |z|)
  have hS : IsCompact S := isCompact_reflectedCylindricalRing hB
  have hi : Integrable (fun x : Space => f (cylindricalRadius x) (x 2)) := by
    change Integrable (S.indicator (fun _ => (1:ℝ)))
    exact (integrableOn_const hS.measure_ne_top).integrable_indicator hS.measurableSet
  have h := integral_cylindricalRadius_height_even hi (fun r z => by simp [f])
  change (∫ x, S.indicator (fun _ : Space => (1:ℝ)) x) =
    4*Real.pi*∫ z in Ioi (0:ℝ), ∫ r in Ioi (0:ℝ), r * f r z at h
  rw [integral_indicator_const _ hS.measurableSet, smul_eq_mul, mul_one] at h
  rw [h]
  congr 1
  let g := B.indicator (Prod.fst : Plane → ℝ)
  have hg : Integrable g := (continuous_fst.continuousOn.integrableOn_compact hB).integrable_indicator
    hB.measurableSet
  have hgQ : IntegrableOn g Upper := hg.integrableOn
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hgQ
  have hint : (∫ p in Upper, g p) = ∫ p in B, p.1 := by
    rw [integral_indicator hB.measurableSet, Measure.restrict_restrict hB.measurableSet, inter_eq_left.mpr hpos]
  rw [← hint, Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod_symm _ hgQ]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro z hz
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r _
  dsimp [f,g]
  rw [abs_of_pos hz]
  by_cases hb : (r,z) ∈ B <;> simp [hb]

theorem integral_transported_ring_radius {α : ℝ} (χ : RingCutoff) (n : ℕ)
    {φ : Plane → Plane}
    (hd : ∀ Y ∈ upperRing α χ n, DifferentiableAt ℝ φ Y)
    (hinj : InjOn φ (upperRing α χ n)) (hr : ∀ Y ∈ upperRing α χ n, 0 < (φ Y).1)
    (hj : ∀ Y ∈ upperRing α χ n, (φ Y).1 * LinearMap.det (fderiv ℝ φ Y).toLinearMap = Y.1) :
    (∫ p in φ '' upperRing α χ n, p.1) = ∫ Y in upperRing α χ n, Y.1 := by
  letI : (volume : Measure Plane).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  rw [integral_image_eq_integral_abs_det_fderiv_smul (volume : Measure Plane) (measurableSet_upperRing ..)
    (fun Y hY => (hd Y hY).hasFDerivAt.hasFDerivWithinAt) hinj Prod.fst]
  apply setIntegral_congr_fun (measurableSet_upperRing ..)
  intro Y hY
  have hdet : 0 < LinearMap.det (fderiv ℝ φ Y).toLinearMap :=
    pos_of_mul_pos_right (show 0 < (φ Y).1 * LinearMap.det (fderiv ℝ φ Y).toLinearMap by rw [hj Y hY]; exact hY.1)
      (hr Y hY).le
  change |LinearMap.det (fderiv ℝ φ Y).toLinearMap| * (φ Y).1 = Y.1
  rw [abs_of_pos hdet, mul_comm, hj Y hY]

/-- The reflected cylindrical hull has conserved volume under the meridional flow. -/
theorem volumeReal_transported_reflectedRing {α : ℝ} (χ : RingCutoff) (hp : 0 < α)
    (hα : α < 1/3) (n : ℕ) {φ : Plane → Plane}
    (hd : ∀ Y ∈ upperRing α χ n, DifferentiableAt ℝ φ Y)
    (hinj : InjOn φ (upperRing α χ n))
    (hpos : ∀ Y ∈ upperRing α χ n, 0 < (φ Y).1 ∧ 0 < (φ Y).2)
    (hj : ∀ Y ∈ upperRing α χ n, (φ Y).1 * LinearMap.det (fderiv ℝ φ Y).toLinearMap = Y.1) :
    volume.real (reflectedCylindricalRing (φ '' upperRing α χ n)) =
      4*Real.pi*(∫ Y in upperRing α χ n, Y.1) := by
  have hb := (isCompact_upperRing χ n hp hα).image_of_continuousOn
    (fun Y hY => (hd Y hY).continuousAt.continuousWithinAt)
  have hsub : φ '' upperRing α χ n ⊆ Upper := by rintro _ ⟨Y,hY,rfl⟩; exact hpos Y hY
  rw [volumeReal_reflectedCylindricalRing hb hsub,
    integral_transported_ring_radius χ n hd hinj (fun Y hY => (hpos Y hY).1) hj]

/-- The cube of this length is the conserved upper cylindrical volume. -/
def transportedRingVolumeRadius (α : ℝ) (χ : RingCutoff) (n : ℕ) : ℝ :=
  (2*Real.pi*(∫ Y in upperRing α χ n, Y.1))^(1/3:ℝ)

private theorem integral_upperRing_radius_pos {α : ℝ} (χ : RingCutoff) (hp : 0 < α)
    (hα : α < 1/3) (n : ℕ) : 0 < ∫ Y in upperRing α χ n, Y.1 := by
  let A := upperRing α χ n
  have hmass := (show 0 < initialR α n ^ (1+α) * initialZ α n / 4 by
    exact div_pos (mul_pos (Real.rpow_pos_of_pos (initialR_pos α hp hα n) _) (initialZ_pos α n)) (by norm_num)).trans_le
    (ringMeasure_mass_lower_quarter α χ n hp hα)
  have hpositive : 0 < (volume : Measure Plane) A := by
    by_contra! h
    have hzero := le_antisymm h (zero_le _)
    have hbad : ringMeasure α χ n univ = 0 := by
      rw [ringMeasure_univ, Measure.restrict_eq_zero.mpr hzero, lintegral_zero_measure]
    simp only [Measure.real, hbad, ENNReal.toReal_zero, lt_self_iff_false] at hmass
  have hmeas : MeasurableSet A := measurableSet_upperRing ..
  apply (integral_pos_iff_support_of_nonneg_ae ?_ (continuous_fst.continuousOn.integrableOn_compact
    (isCompact_upperRing χ n hp hα))).mpr
  · rw [Measure.restrict_apply (measurableSet_support continuous_fst.measurable),
      inter_eq_right.mpr (show A ⊆ Function.support (Prod.fst : Plane → ℝ) from fun _ hY => hY.1.ne')]
    exact hpositive
  · filter_upwards [ae_restrict_mem (μ := (volume : Measure Plane)) hmeas] with Y hY
    exact hY.1.le

theorem transportedRingVolumeRadius_pos {α : ℝ} (χ : RingCutoff) (hp : 0 < α)
    (hα : α < 1/3) (n : ℕ) : 0 < transportedRingVolumeRadius α χ n :=
  Real.rpow_pos_of_pos (by positivity [integral_upperRing_radius_pos χ hp hα n]) _

theorem transportedRingVolumeRadius_cube {α : ℝ} (χ : RingCutoff) (hp : 0 < α)
    (hα : α < 1/3) (n : ℕ) :
    (transportedRingVolumeRadius α χ n)^3 = 2*Real.pi*(∫ Y in upperRing α χ n, Y.1) := by
  have hbase : 0 ≤ 2 * Real.pi * ∫ Y in upperRing α χ n, Y.1 := by
    positivity [integral_upperRing_radius_pos χ hp hα n]
  rw [transportedRingVolumeRadius, ← Real.rpow_natCast, ← Real.rpow_mul hbase]
  norm_num

private def radialProfile (q : ℝ → ℝ → ℝ) (r z : ℝ) : ℝ :=
  if 0 < r then q r z else 0

private theorem azimuthalVorticity_radialProfile (q : ℝ → ℝ → ℝ) :
    azimuthalVorticity (radialProfile q) = azimuthalVorticity q := by
  funext x
  by_cases hr : 0 < cylindricalRadius x
  · simp [azimuthalVorticity, radialProfile, hr]
  · have hz := le_antisymm (le_of_not_gt hr) (Real.sqrt_nonneg _)
    simp [azimuthalVorticity, hz]

private theorem radialProfile_measurable {q : ℝ → ℝ → ℝ}
    (hc : Continuous (azimuthalVorticity q)) : Measurable (Function.uncurry (radialProfile q)) := by
  let g := fun p : Plane => azimuthalVorticity q (meridionalEmbedding p) 1
  have hcal (p : Plane) (hr : 0 < p.1) : g p = q p.1 p.2 := by
    have hx : meridionalEmbedding p = WithLp.toLp 2 ![p.1, 0, p.2] := by
      ext i
      fin_cases i <;> simp [meridionalEmbedding, PiLp.add_apply, PiLp.smul_apply]
    rw [show g p = azimuthalVorticity q (meridionalEmbedding p) 1 from rfl, hx]
    simp [azimuthalVorticity, cylindricalRadius, Real.sqrt_sq hr.le, div_mul_cancel₀ _ hr.ne']
  have hg : Measurable g :=
    (PiLp.continuous_apply 2 _ (1 : Fin 3)).measurable.comp (hc.comp meridionalEmbedding.continuous).measurable
  let P := {p : Plane | 0 < p.1}
  have hm : MeasurableSet P := measurableSet_lt measurable_const measurable_fst
  convert hg.indicator hm using 1
  funext p
  change radialProfile q p.1 p.2 = P.indicator g p
  by_cases hr : 0 < p.1
  · rw [indicator_of_mem (show p ∈ P from hr), hcal p hr, radialProfile, if_pos hr]
  · rw [indicator_of_notMem (show p ∉ P from hr), radialProfile, if_neg hr]

private theorem norm_azimuthalVorticity_eq_abs (q : ℝ → ℝ → ℝ) (x : Space) :
    ‖azimuthalVorticity q x‖ = |radialProfile q (cylindricalRadius x) (x 2)| := by
  let v : Space := WithLp.toLp 2 ![-x 1, x 0, 0]
  have hv : ‖v‖ = cylindricalRadius x := by
    have h := EuclideanSpace.real_norm_sq_eq v
    rw [Fin.sum_univ_three] at h
    change ‖v‖ ^ 2 = (-x 1)^2 + (x 0)^2 + (0:ℝ)^2 at h
    unfold cylindricalRadius
    nlinarith [norm_nonneg v, Real.sqrt_nonneg (x 0^2 + x 1^2),
      Real.sq_sqrt (by positivity : 0 ≤ x 0^2 + x 1^2)]
  change ‖(_ / cylindricalRadius x) • v‖ = _
  have hr : 0 ≤ cylindricalRadius x := Real.sqrt_nonneg _
  rw [norm_smul, hv, Real.norm_eq_abs, abs_div, abs_of_nonneg hr]
  by_cases h : cylindricalRadius x = 0
  · simp [h, radialProfile]
  · rw [div_mul_cancel₀ _ h, radialProfile, if_pos (lt_of_le_of_ne hr (Ne.symm h))]

private theorem radialProfile_fold {q : ℝ → ℝ → ℝ}
    (ho : ∀ r z, q r (-z) = -q r z) (r z : ℝ) :
    |radialProfile q r z| = |radialProfile q r (|z|)| := by
  by_cases hr : 0 < r
  · simp only [radialProfile, if_pos hr]
    rcases le_or_gt 0 z with hz | hz
    · rw [abs_of_nonneg hz]
    · rw [abs_of_neg hz, ho, abs_neg]
  · simp [radialProfile, hr]

theorem azimuthalVorticity_norm_reflected {q : ℝ → ℝ → ℝ} (ho : ∀ r z, q r (-z) = -q r z)
    (x : Space) : ‖azimuthalVorticity q x‖ =
      if 0 < cylindricalRadius x then |q (cylindricalRadius x) (|x 2|)| else 0 := by
  rw [norm_azimuthalVorticity_eq_abs,radialProfile_fold ho]
  by_cases h : 0 < cylindricalRadius x <;> simp [radialProfile,h]

private theorem radialProfile_zero_off {q : ℝ → ℝ → ℝ} {B : Set Plane}
    (ho : ∀ r z, q r (-z) = -q r z)
    (hcut : ∀ p ∈ Upper, p ∉ B → q p.1 p.2 = 0)
    {r z : ℝ} (h : (r, |z|) ∉ B) : radialProfile q r z = 0 := by
  rw [← abs_eq_zero, radialProfile_fold ho]
  by_cases hr : 0 < r
  · simp only [radialProfile, if_pos hr]
    by_cases hz : z = 0
    · have hm := ho r 0
      simp only [neg_zero] at hm
      have hzq : q r 0 = 0 := by linarith
      simp [hz,hzq]
    · rw [hcut (r, |z|) ⟨hr, abs_pos.mpr hz⟩ h, abs_zero]
  · simp [radialProfile, hr]

/-- The support of the transported Cartesian field lies in the reflected cylindrical hull. -/
theorem tsupport_transported_reflectedRing {q : ℝ → ℝ → ℝ} {B : Set Plane}
    (hB : IsCompact B) (ho : ∀ r z, q r (-z) = -q r z)
    (hcut : ∀ p ∈ Upper, p ∉ B → q p.1 p.2 = 0) :
    tsupport (azimuthalVorticity q) ⊆ reflectedCylindricalRing B := by
  apply closure_minimal _ (isCompact_reflectedCylindricalRing hB).isClosed
  intro x hx
  by_contra h
  apply hx
  rw [← azimuthalVorticity_radialProfile q]
  simp [azimuthalVorticity, radialProfile_zero_off ho hcut h]

/-- The full Cartesian support has volume at most twice the conserved upper volume. -/
theorem transportedRing_support_volume {α : ℝ} (χ : RingCutoff) (hp : 0 < α)
    (hα : α < 1/3) (n : ℕ) {φ : Plane → Plane} {q : ℝ → ℝ → ℝ}
    (ho : ∀ r z, q r (-z) = -q r z)
    (hd : ∀ Y ∈ upperRing α χ n, DifferentiableAt ℝ φ Y) (hinj : InjOn φ (upperRing α χ n))
    (hpos : ∀ Y ∈ upperRing α χ n, 0 < (φ Y).1 ∧ 0 < (φ Y).2)
    (hj : ∀ Y ∈ upperRing α χ n, (φ Y).1 * LinearMap.det (fderiv ℝ φ Y).toLinearMap = Y.1)
    (hcut : ∀ p ∈ Upper, p ∉ φ '' upperRing α χ n → q p.1 p.2 = 0) :
    volume.real (tsupport (azimuthalVorticity q)) ≤
      2*(2*Real.pi*(∫ Y in upperRing α χ n, Y.1)) := by
  have hB := (isCompact_upperRing χ n hp hα).image_of_continuousOn
    (fun Y hY => (hd Y hY).continuousAt.continuousWithinAt)
  have hS := (isCompact_reflectedCylindricalRing hB).measure_ne_top (μ := (volume : Measure Space))
  refine (measureReal_mono (tsupport_transported_reflectedRing hB ho hcut) hS).trans_eq ?_
  rw [volumeReal_transported_reflectedRing χ hp hα n hd hinj hpos hj]
  ring

private theorem radialProfile_transport_bound {α Q : ℝ} (χ : RingCutoff) (n : ℕ)
    {φ : Plane → Plane} {q : ℝ → ℝ → ℝ}
    (hpos : ∀ Y ∈ upperRing α χ n, 0 < (φ Y).1 ∧ 0 < (φ Y).2)
    (ht : ∀ Y ∈ upperRing α χ n, q (φ Y).1 (φ Y).2 = (φ Y).1/Y.1 * initialVorticity α χ Y.1 Y.2)
    (hQ : ∀ Y ∈ upperRing α χ n, |initialVorticity α χ Y.1 Y.2| / Y.1 ≤ Q)
    (ho : ∀ r z, q r (-z) = -q r z) {r z : ℝ} (hB : (r, |z|) ∈ φ '' upperRing α χ n) : |radialProfile q r z| ≤ Q*r := by
  obtain ⟨Y, hY, he⟩ := hB
  have hr := (hpos Y hY).1
  have hYpos : 0 < Y.1 := hY.1
  rw [radialProfile_fold ho]
  have hfirst : (φ Y).1 = r := congrArg Prod.fst he
  have hsecond : (φ Y).2 = |z| := congrArg Prod.snd he
  rw [← hfirst, ← hsecond, radialProfile, if_pos hr, ht Y hY, abs_mul, abs_div,
    abs_of_pos hr, abs_of_pos hYpos]
  calc
    (φ Y).1 / Y.1 * |initialVorticity α χ Y.1 Y.2| =
        (|initialVorticity α χ Y.1 Y.2| / Y.1) * (φ Y).1 := by ring
    _ ≤ Q * (φ Y).1 := mul_le_mul_of_nonneg_right (hQ Y hY) hr.le

/-- The full vorticity on a current ring satisfies the initial specific-vorticity bound. -/
theorem transportedVorticity_norm_on_ring {α : ℝ} (χ : RingCutoff) (hp : 0 < α) (hα : α < 1/3) (n : ℕ)
    {φ : Plane → Plane} {q : ℝ → ℝ → ℝ} (ho : ∀ r z, q r (-z) = -q r z)
    (hpos : ∀ Y ∈ upperRing α χ n, 0 < (φ Y).1 ∧ 0 < (φ Y).2)
    (ht : ∀ Y ∈ upperRing α χ n, q (φ Y).1 (φ Y).2 = (φ Y).1/Y.1 * initialVorticity α χ Y.1 Y.2)
    {x : Space} (hx : x ∈ reflectedCylindricalRing (φ '' upperRing α χ n)) :
    ‖azimuthalVorticity q x‖ ≤ initialR α n ^ (α-1)*cylindricalRadius x := by
  rw [norm_azimuthalVorticity_eq_abs]
  apply radialProfile_transport_bound χ n hpos ht _ ho hx
  intro Y hY
  calc
    _ ≤ Y.1^α / Y.1 := div_le_div_of_nonneg_right (abs_initialVorticity_le χ hp hα hY.1.le _) hY.1.le
    _ = Y.1^(α-1) := (Real.rpow_sub_one hY.1.ne' α).symm
    _ ≤ _ := Real.rpow_le_rpow_of_nonpos (initialR_pos α hp hα n) (upperRing_radial_bounds hp hα hY).1.le (by linarith)

/-- Every nonzero value of the transported Cartesian vorticity belongs to one
of the reflected current rings. This includes the axis and the reflection plane. -/
theorem transportedVorticity_support {α : ℝ} (χ : RingCutoff) {φ : Plane → Plane} {q : ℝ → ℝ → ℝ}
    (ho : ∀ r z, q r (-z) = -q r z) (hsurj : SurjOn φ Upper Upper)
    (ht : ∀ Y ∈ Upper, q (φ Y).1 (φ Y).2 = (φ Y).1/Y.1 * initialVorticity α χ Y.1 Y.2) :
    Function.support (azimuthalVorticity q) ⊆ ⋃ n, reflectedCylindricalRing (φ '' upperRing α χ n) := by
  intro x hx
  by_contra h
  have hn : (cylindricalRadius x,|x 2|) ∉ ⋃ n, φ '' upperRing α χ n :=
    fun hh => h (mem_iUnion.mpr (by simpa only [mem_iUnion] using hh))
  have hcut (p : Plane) (hp : p ∈ Upper) (hv : p ∉ ⋃ n, φ '' upperRing α χ n) : q p.1 p.2 = 0 := by
    obtain ⟨Y,hY,rfl⟩ := hsurj hp
    have hnone (n : ℕ) (hYn : Y ∈ upperRing α χ n) := hv (mem_iUnion.mpr ⟨n,mem_image_of_mem φ hYn⟩)
    rw [ht Y hY,initialVorticity_of_pos α χ hY.1 hY.2,upperVorticity,
      (ringTerms_hasSum_off_upperRings hY.1 hY.2 hnone).tsum_eq,mul_zero,mul_zero]
  have hzero : ‖azimuthalVorticity q x‖ = 0 := by
    rw [norm_azimuthalVorticity_eq_abs,radialProfile_zero_off ho hcut hn,abs_zero]
  exact hx (norm_eq_zero.mp hzero)

private theorem integrable_axial_quadrant_of_cartesian {q : ℝ → ℝ → ℝ} {α H : ℝ}
    (hc : Continuous (azimuthalVorticity q)) (hsp : HasCompactSupport (azimuthalVorticity q))
    (hp : 0 < α) (hH : 0 ≤ H) (hh : ∀ x y, ‖azimuthalVorticity q x - azimuthalVorticity q y‖ ≤ H*‖x-y‖^α) :
    IntegrableOn (fun p : Plane => axialKernel p.1 p.2 * q p.1 p.2) Upper := by
  have he := azimuthalVorticity_radialProfile q
  have h := integrableOn_axial_quadrant (radialProfile_measurable hc)
    (he.symm ▸ hc) (he.symm ▸ hsp) hp hH (by simpa only [he] using hh)
  apply h.congr
  filter_upwards [ae_restrict_mem (μ := (volume : Measure Plane))
    (measurableSet_Ioi.prod measurableSet_Ioi : MeasurableSet Upper)] with p hp
  exact congrArg (axialKernel p.1 p.2 * ·) (if_pos hp.1)

/-- The axial kernel is absolutely integrable on the transported ring in label coordinates. -/
theorem transportedRing_label_kernel_integrable {α : ℝ} (χ : RingCutoff) (hp : 0 < α)
    (hα : α < 1/3) (n : ℕ) {φ : Plane → Plane}
    (hc : ContinuousOn φ (upperRing α χ n))
    (hz : ∀ Y ∈ upperRing α χ n, 0 < (φ Y).2) :
    Integrable (fun Y => axialKernel (φ Y).1 (φ Y).2) (ringMeasure α χ n) := by
  let A := upperRing α χ n
  let f := fun Y : Plane => axialKernel (φ Y).1 (φ Y).2
  have hf : ContinuousOn f A := by
    dsimp [f, axialKernel]
    apply ((continuousOn_const.mul (hc.fst.pow 2)).mul hc.snd).div
      (((hc.fst.pow 2).add (hc.snd.pow 2)).rpow_const (fun _ _ => Or.inr (by norm_num)))
    intro Y hY
    exact (Real.rpow_pos_of_pos (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (hz Y hY))) _).ne'
  obtain ⟨C,hC⟩ := (isCompact_upperRing χ n hp hα).exists_bound_of_continuousOn hf
  have hA := ringMeasure_ae_mem_upperRing α χ n
  letI := ringMeasure_isFiniteMeasure α χ n hp hα
  refine (integrable_const C).mono' ?_ (hA.mono fun Y hY => hC Y hY)
  rw [← Measure.restrict_eq_self_of_ae_mem hA]
  exact hf.aestronglyMeasurable (measurableSet_upperRing ..)

/-- The physical strain equals the label integral on the isolated transported ring. -/
theorem transportedRing_axial_eq_labelStrain {α H : ℝ} (χ : RingCutoff) (hp : 0 < α)
    (hα : α < 1/3) (n : ℕ) {φ : Plane → ℝ → Plane} (s : ℝ) {q : ℝ → ℝ → ℝ}
    (hc : Continuous (azimuthalVorticity q)) (hH : 0 ≤ H)
    (hh : ∀ x y, ‖azimuthalVorticity q x - azimuthalVorticity q y‖ ≤ H*‖x-y‖^α)
    (ho : ∀ r z, q r (-z) = -q r z)
    (hd : ∀ Y ∈ upperRing α χ n, DifferentiableAt ℝ (φ · s) Y) (hinj : InjOn (φ · s) (upperRing α χ n))
    (hpos : ∀ Y ∈ upperRing α χ n, 0 < (φ Y s).1 ∧ 0 < (φ Y s).2)
    (hj : ∀ Y ∈ upperRing α χ n, (φ Y s).1 * LinearMap.det (fderiv ℝ (φ · s) Y).toLinearMap = Y.1)
    (ht : ∀ Y ∈ upperRing α χ n, q (φ Y s).1 (φ Y s).2 = (φ Y s).1/Y.1 * initialVorticity α χ Y.1 Y.2)
    (hcut : ∀ p ∈ Upper, p ∉ (φ · s) '' upperRing α χ n → q p.1 p.2 = 0) :
    fderiv ℝ (fun x : Space => (4*Real.pi)⁻¹ • ∫ y, biotIntegrand (azimuthalVorticity q) x y)
      0 axialUnitVector 2 = labelStrain (ringMeasure α χ) φ n s := by
  let B := (φ · s) '' upperRing α χ n
  let f := fun p : Plane => axialKernel p.1 p.2 * q p.1 p.2
  have hB : IsCompact B := (isCompact_upperRing χ n hp hα).image_of_continuousOn
    (fun Y hY => (hd Y hY).continuousAt.continuousWithinAt)
  have hsp : HasCompactSupport (azimuthalVorticity q) :=
    (isCompact_reflectedCylindricalRing hB).of_isClosed_subset (isClosed_tsupport _)
      (tsupport_transported_reflectedRing hB ho hcut)
  have hi : IntegrableOn f Upper := integrable_axial_quadrant_of_cartesian hc hsp hp hH hh
  have hprod := hi
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hprod
  have hi_eq : (∫ z in Ioi (0:ℝ), ∫ r in Ioi (0:ℝ), f (r,z)) = ∫ p in Upper, f p := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod_symm _ hprod]
  have hsub : B ⊆ Upper := by rintro _ ⟨Y,hY,rfl⟩; exact hpos Y hY
  have hint : (∫ p in Upper, f p) = ∫ p in B, f p := by
    have hrestrict : (∫ p in Upper, B.indicator f p) = ∫ p in B, f p := by
      rw [integral_indicator hB.measurableSet, Measure.restrict_restrict hB.measurableSet, inter_eq_left.mpr hsub]
    rw [← hrestrict]
    apply setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioi)
    intro p hp
    by_cases hb : p ∈ B
    · simp [hb]
    · simp [hb, f, hcut p hp hb]
  rw [axial_derivative_eq_quadrant hc hsp hp hH hh ho]
  change (∫ z in Ioi (0:ℝ), ∫ r in Ioi (0:ℝ), f (r,z)) = _
  rw [hi_eq, hint]
  exact (labelStrain_eq_current_integral χ hp hα n φ s hd hinj (fun Y hY => (hpos Y hY).1) hj ht).symm

/-- Both Biot–Savart bounds for the transported reflected ring, with coefficient one.
The velocity uses the current radial supremum, or any upper bound for it. -/
theorem transportedRing_biotSavart_volume_bounds {α H Q : ℝ} (χ : RingCutoff) (hp : 0 < α)
    (hα : α < 1/3) (n : ℕ) {φ : Plane → ℝ → Plane} (s : ℝ) {q : ℝ → ℝ → ℝ}
    (hc : Continuous (azimuthalVorticity q)) (hH : 0 ≤ H)
    (hh : ∀ x y, ‖azimuthalVorticity q x - azimuthalVorticity q y‖ ≤ H*‖x-y‖^α)
    (ho : ∀ r z, q r (-z) = -q r z)
    (hd : ∀ Y ∈ upperRing α χ n, DifferentiableAt ℝ (φ · s) Y) (hinj : InjOn (φ · s) (upperRing α χ n))
    (hpos : ∀ Y ∈ upperRing α χ n, 0 < (φ Y s).1 ∧ 0 < (φ Y s).2)
    (hj : ∀ Y ∈ upperRing α χ n, (φ Y s).1 * LinearMap.det (fderiv ℝ (φ · s) Y).toLinearMap = Y.1)
    (ht : ∀ Y ∈ upperRing α χ n, q (φ Y s).1 (φ Y s).2 = (φ Y s).1/Y.1 * initialVorticity α χ Y.1 Y.2)
    (hcut : ∀ p ∈ Upper, p ∉ (φ · s) '' upperRing α χ n → q p.1 p.2 = 0)
    (hQ₀ : 0 ≤ Q) (hQ : ∀ Y ∈ upperRing α χ n, |initialVorticity α χ Y.1 Y.2| / Y.1 ≤ Q) :
    let u : Space → Space := fun x => (4*Real.pi)⁻¹ • ∫ y, biotIntegrand (azimuthalVorticity q) x y
    let a := transportedRingVolumeRadius α χ n
    (∀ ρ : ℝ, (∀ Y ∈ upperRing α χ n, (φ Y s).1 ≤ ρ) → ∀ x : Space, ‖u x‖ ≤ Q*ρ*a) ∧
      (∀ x : Space, ‖u x‖ ≤ Q*sSup ((fun Y => (φ Y s).1) '' upperRing α χ n)*a) ∧
      (0 ≤ -(fderiv ℝ u 0 axialUnitVector 2) ∧
        fderiv ℝ u 0 axialUnitVector 2 = labelStrain (ringMeasure α χ) φ n s ∧
        -(fderiv ℝ u 0 axialUnitVector 2) ≤ Q*a) := by
  let B := (φ · s) '' upperRing α χ n
  let S := reflectedCylindricalRing B
  let a := transportedRingVolumeRadius α χ n
  let u : Space → Space := fun x => (4*Real.pi)⁻¹ • ∫ y, biotIntegrand (azimuthalVorticity q) x y
  have hB : IsCompact B := (isCompact_upperRing χ n hp hα).image_of_continuousOn
    (fun Y hY => (hd Y hY).continuousAt.continuousWithinAt)
  have hS : IsCompact S := isCompact_reflectedCylindricalRing hB
  have hsup := tsupport_transported_reflectedRing hB ho hcut
  have hs : HasCompactSupport (azimuthalVorticity q) :=
    hS.of_isClosed_subset (isClosed_tsupport _) hsup
  have ha := transportedRingVolumeRadius_pos χ hp hα n
  have hvol : volume.real S ≤ 2*a^3 := by
    rw [volumeReal_transported_reflectedRing χ hp hα n hd hinj hpos hj,
      transportedRingVolumeRadius_cube χ hp hα n]
    ring_nf
    rfl
  have hspec (x : Space) : |radialProfile q (cylindricalRadius x) (x 2)| ≤ Q*cylindricalRadius x := by
    by_cases hx : x ∈ S
    · exact radialProfile_transport_bound χ n hpos ht hQ ho hx
    · rw [radialProfile_zero_off ho hcut hx, abs_zero]
      exact mul_nonneg hQ₀ (Real.sqrt_nonneg _)
  have hu (ρ : ℝ) (hρ : ∀ Y ∈ upperRing α χ n, (φ Y s).1 ≤ ρ) (x : Space) :
      ‖u x‖ ≤ Q*ρ*a := by
    have hM (y : Space) : ‖azimuthalVorticity q y‖ ≤ Q*ρ := by
      by_cases hy : y ∈ S
      · obtain ⟨Y, hY, he⟩ := hy
        have hr : (φ Y s).1 = cylindricalRadius y := congrArg Prod.fst he
        rw [norm_azimuthalVorticity_eq_abs]
        exact (hspec y).trans (mul_le_mul_of_nonneg_left (hr ▸ hρ Y hY) hQ₀)
      · have hzero : azimuthalVorticity q y = 0 := by
          by_contra h
          exact hy (hsup (subset_tsupport _ h))
        have hρ₀ : 0 ≤ ρ := by
          obtain ⟨Y, hY⟩ : (upperRing α χ n).Nonempty := by
            by_contra! h
            have hmoment := integral_upperRing_radius_pos χ hp hα n
            simp [h] at hmoment
          exact (hpos Y hY).1.le.trans (hρ Y hY)
        rw [hzero, norm_zero]
        exact mul_nonneg hQ₀ hρ₀
    exact biotSavart_support_volume hc hs hS.measurableSet hS.measure_ne_top
      ((subset_tsupport _).trans hsup) hM ha hvol x
  have hmax (Y : Plane) (hY : Y ∈ upperRing α χ n) :
      (φ Y s).1 ≤ sSup ((fun Y => (φ Y s).1) '' upperRing α χ n) := by
    apply le_csSup _ (mem_image_of_mem _ hY)
    exact (isCompact_upperRing χ n hp hα).bddAbove_image
      (fun X hX => ((hd X hX).continuousAt.continuousWithinAt).fst)
  have hstrainEq : fderiv ℝ u 0 axialUnitVector 2 = labelStrain (ringMeasure α χ) φ n s :=
    transportedRing_axial_eq_labelStrain χ hp hα n s hc hH hh ho hd hinj hpos hj ht hcut
  have hnonneg : 0 ≤ -(fderiv ℝ u 0 axialUnitVector 2) := by
    rw [hstrainEq]
    have hi := transportedRing_label_kernel_integrable χ hp hα n
      (fun Y hY => (hd Y hY).continuousAt.continuousWithinAt) (fun Y hY => (hpos Y hY).2)
    exact neg_nonneg.mpr (labelStrain_strictly_negative χ hp hα n s hi hpos).le
  have hstrain : |fderiv ℝ u 0 axialUnitVector 2| ≤ Q*a := by
    have he := azimuthalVorticity_radialProfile q
    have hb := biotSavart_axial_support_volume (q := radialProfile q) (S := S)
      (he.symm ▸ hc) (he.symm ▸ hs) hp hH (by simpa only [he] using hh) hS.measurableSet hS.measure_ne_top
      (fun _ hx => radialProfile_zero_off ho hcut hx) hQ₀ hspec ha hvol
    simpa only [he] using hb
  exact ⟨hu, hu _ hmax, hnonneg, hstrainEq, (neg_le_abs _).trans hstrain⟩

theorem velocityCurl_biotSavart_azimuthal {q : ℝ → ℝ → ℝ}
    (hc : Continuous (azimuthalVorticity q)) (hs : HasCompactSupport (azimuthalVorticity q))
    (hu : ContDiff ℝ 1 (fun x : Space =>
      (4 * Real.pi)⁻¹ • ∫ y, biotIntegrand (azimuthalVorticity q) x y)) :
    velocityCurl (fun x : Space => (4 * Real.pi)⁻¹ •
      ∫ y, biotIntegrand (azimuthalVorticity q) x y) = azimuthalVorticity q := by
  let w := azimuthalVorticity q
  let u := velocityCurl (newtonPotential w)
  have heq : u = fun x : Space => (4 * Real.pi)⁻¹ • ∫ y, biotIntegrand w x y :=
    funext (velocityCurl_newtonPotential hc hs)
  rw [← heq] at hu ⊢
  have hsol (ψ : Space → ℝ) (hψ : ContDiff ℝ 1 ψ) : (∫ y, fderiv ℝ ψ y (w y)) = 0 :=
    (azimuthalVorticity_gradient_pairing hc.measurable hs (hs.exists_bound_of_continuous hc)
      (q := q) (fun _ _ => rfl) hψ).2
  have component (i : Fin 3) : ContDiff ℝ 1 (fun x => u x i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hu
  have hderiv (i j : Fin 3) (x : Space) :
      coordinateDerivative j (fun y => u y i) x = fderiv ℝ u x (EuclideanSpace.single j 1) i :=
    congrArg (fun d : Space →L[ℝ] ℝ => d (EuclideanSpace.single j 1))
      (((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x
        (hu.differentiable one_ne_zero x).hasFDerivAt).fderiv)
  have hcurl (i : Fin 3) (x : Space) : velocityCurl u x i =
      coordinateDerivative (i + 1) (fun y => u y (i + 2)) x -
        coordinateDerivative (i + 2) (fun y => u y (i + 1)) x := by
    simp only [hderiv]
    rfl
  have hcont (i j : Fin 3) : Continuous (coordinateDerivative j (fun y => u y i)) :=
    ((component i).continuous_fderiv one_ne_zero).clm_apply continuous_const
  ext x i
  have hl : Continuous (fun y => velocityCurl u y i) :=
    ((hcont _ _).sub (hcont _ _)).congr (fun y => (hcurl i y).symm)
  have hr : Continuous (fun y => w y i) := (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hc
  apply congrFun (f := fun y => velocityCurl u y i) (g := fun y => w y i) _ x
  apply Measure.eq_of_ae_eq (μ := volume) _ hl hr
  apply ae_eq_of_integral_contDiff_smul_eq hl.locallyIntegrable hr.locallyIntegrable
  intro ψ hψ ht
  have hψ₁ : ContDiff ℝ 1 ψ := hψ.of_le (by simp)
  have hi (l j : Fin 3) : Integrable (fun y => coordinateDerivative j (fun z => u z l) y * ψ y) :=
    ((hcont l j).mul hψ₁.continuous).integrable_of_hasCompactSupport ht.mul_left
  have hp (l j : Fin 3) := integral_mul_coord (component l) hψ₁ ht j
  simp only [smul_eq_mul, mul_comm (ψ _), hcurl, sub_mul]
  rw [integral_sub (hi _ _) (hi _ _), ← neg_eq_iff_eq_neg.mpr (hp _ _),
    ← neg_eq_iff_eq_neg.mpr (hp _ _), neg_sub_neg]
  exact newtonPotential_weak_curl_curl hc hs hsol i hψ ht

private theorem transportedRing_essSup_specific {α : ℝ} (χ : RingCutoff) (hp : 0 < α)
    (hα : α < 1/3) (n : ℕ) {φ : Plane → Plane} {q : ℝ → ℝ → ℝ}
    (hc : Continuous (azimuthalVorticity q)) (ho : ∀ r z, q r (-z) = -q r z)
    (hpos : ∀ Y ∈ upperRing α χ n, 0 < (φ Y).1 ∧ 0 < (φ Y).2)
    (ht : ∀ Y ∈ upperRing α χ n, q (φ Y).1 (φ Y).2 =
      (φ Y).1 / Y.1 * initialVorticity α χ Y.1 Y.2)
    (hcut : ∀ p ∈ Upper, p ∉ φ '' upperRing α χ n → q p.1 p.2 = 0) :
    let Q := essSup (fun x : Space => ‖azimuthalVorticity q x‖ / cylindricalRadius x) volume
    0 ≤ Q ∧ Q = sSup ((fun Y : Plane => |initialVorticity α χ Y.1 Y.2| / Y.1) '' upperRing α χ n) ∧
      ∀ Y ∈ upperRing α χ n, |initialVorticity α χ Y.1 Y.2| / Y.1 ≤ Q := by
  let g := fun x : Space => ‖azimuthalVorticity q x‖ / cylindricalRadius x
  let f := fun Y : Plane => |initialVorticity α χ Y.1 Y.2| / Y.1
  let Q := essSup g volume
  have hbound (Y : Plane) (hY : Y ∈ upperRing α χ n) : f Y ≤ initialR α n ^ (α - 1) := by
    calc
      f Y ≤ Y.1 ^ α / Y.1 := div_le_div_of_nonneg_right (abs_initialVorticity_le χ hp hα hY.1.le _) hY.1.le
      _ = Y.1 ^ (α - 1) := (Real.rpow_sub_one hY.1.ne' α).symm
      _ ≤ initialR α n ^ (α - 1) := Real.rpow_le_rpow_of_nonpos
        (initialR_pos α hp hα n) (upperRing_radial_bounds hp hα hY).1.le (by linarith)
  have hglobal {C : ℝ} (hC : 0 ≤ C) (hlabel : ∀ Y ∈ upperRing α χ n, f Y ≤ C)
      (x : Space) : g x ≤ C := by
    have hr : 0 ≤ cylindricalRadius x := Real.sqrt_nonneg _
    by_cases hx : cylindricalRadius x = 0
    · simpa [g, hx] using hC
    rw [show g x = _ from rfl, div_le_iff₀ (lt_of_le_of_ne hr (Ne.symm hx)), norm_azimuthalVorticity_eq_abs]
    by_cases h : (cylindricalRadius x, |x 2|) ∈ φ '' upperRing α χ n
    · exact radialProfile_transport_bound χ n hpos ht hlabel ho h
    · rw [radialProfile_zero_off ho hcut h, abs_zero]
      exact mul_nonneg hC hr
  have hbounded : IsBoundedUnder (· ≤ ·) (ae (volume : Measure Space)) g :=
    ⟨initialR α n ^ (α - 1),
      ae_of_all _ (hglobal (Real.rpow_nonneg (initialR_pos α hp hα n).le _) hbound)⟩
  have hae : ∀ᵐ x : Space ∂volume, g x ≤ Q := ae_le_essSup hbounded
  have hQ : 0 ≤ Q := by
    obtain ⟨x, hx⟩ := hae.exists
    exact (div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)).trans hx
  -- The inequality after multiplication by the radius defines a closed set.
  have hclosed : IsClosed {x : Space | ‖azimuthalVorticity q x‖ ≤ Q * cylindricalRadius x} :=
    isClosed_le hc.norm (cylindricalRadius_lipschitz.continuous.const_mul Q)
  have hcross : ∀ᵐ x : Space ∂volume, ‖azimuthalVorticity q x‖ ≤ Q * cylindricalRadius x := by
    filter_upwards [hae] with x hx
    rcases (Real.sqrt_nonneg (x 0 ^ 2 + x 1 ^ 2)).eq_or_lt with hr | hr
    · have hz : cylindricalRadius x = 0 := hr.symm
      simp [hz, azimuthalVorticity]
    · exact (div_le_iff₀ hr).mp hx
  have hall (x : Space) : ‖azimuthalVorticity q x‖ ≤ Q * cylindricalRadius x := by
    have he := hclosed.closure_subset
    rw [((volume : Measure Space).dense_of_ae hcross).closure_eq] at he
    exact he (mem_univ x)
  have hlabel (Y : Plane) (hY : Y ∈ upperRing α χ n) : f Y ≤ Q := by
    let x : Space := WithLp.toLp 2 ![(φ Y).1, 0, (φ Y).2]
    have hr := (hpos Y hY).1
    have hrad : cylindricalRadius x = (φ Y).1 := by
      simp [x, cylindricalRadius, Real.sqrt_sq hr.le]
    have hb := hall x
    rw [norm_azimuthalVorticity_eq_abs, hrad, show x 2 = (φ Y).2 from rfl,
      radialProfile, if_pos hr, ht Y hY, abs_mul, abs_div, abs_of_pos hr, abs_of_pos hY.1,
      show (φ Y).1 / Y.1 * |initialVorticity α χ Y.1 Y.2| = f Y * (φ Y).1 by dsimp [f]; ring] at hb
    exact le_of_mul_le_mul_right hb hr
  have hne : (upperRing α χ n).Nonempty := by
    by_contra! h
    have hmoment := integral_upperRing_radius_pos χ hp hα n
    simp [h] at hmoment
  have hbdd : BddAbove (f '' upperRing α χ n) :=
    ⟨_, forall_mem_image.mpr hbound⟩
  have hsup (Y : Plane) (hY : Y ∈ upperRing α χ n) : f Y ≤ sSup (f '' upperRing α χ n) :=
    le_csSup hbdd (mem_image_of_mem f hY)
  obtain ⟨Y, hY⟩ := hne
  have hsup₀ : 0 ≤ sSup (f '' upperRing α χ n) :=
    (div_nonneg (abs_nonneg _) hY.1.le).trans (hsup Y hY)
  refine ⟨hQ, le_antisymm ?_ (csSup_le ⟨f Y, mem_image_of_mem f hY⟩ (forall_mem_image.mpr hlabel)), hlabel⟩
  exact limsup_le_of_le (IsCoboundedUnder.of_frequently_ge (a := 0)
    ((ae_of_all _ fun x : Space => div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)).frequently))
    (ae_of_all _ (hglobal hsup₀ hsup))

/-- Static Biot–Savart bounds with the physical essential supremum over three-dimensional volume.
The quotient is zero at zero cylindrical radius. -/
theorem transportedRing_biotSavart_volume_bounds_essSup {α H : ℝ} (χ : RingCutoff) (hp : 0 < α)
    (hα : α < 1/3) (n : ℕ) {φ : Plane → ℝ → Plane} (s : ℝ) {q : ℝ → ℝ → ℝ}
    (hc : Continuous (azimuthalVorticity q)) (hH : 0 ≤ H)
    (hh : ∀ x y, ‖azimuthalVorticity q x - azimuthalVorticity q y‖ ≤ H * ‖x - y‖ ^ α)
    (ho : ∀ r z, q r (-z) = -q r z)
    (hd : ∀ Y ∈ upperRing α χ n, DifferentiableAt ℝ (φ · s) Y)
    (hinj : InjOn (φ · s) (upperRing α χ n))
    (hpos : ∀ Y ∈ upperRing α χ n, 0 < (φ Y s).1 ∧ 0 < (φ Y s).2)
    (hj : ∀ Y ∈ upperRing α χ n,
      (φ Y s).1 * LinearMap.det (fderiv ℝ (φ · s) Y).toLinearMap = Y.1)
    (ht : ∀ Y ∈ upperRing α χ n, q (φ Y s).1 (φ Y s).2 =
      (φ Y s).1 / Y.1 * initialVorticity α χ Y.1 Y.2)
    (hcut : ∀ p ∈ Upper, p ∉ (φ · s) '' upperRing α χ n → q p.1 p.2 = 0) :
    let u : Space → Space := fun x => (4 * Real.pi)⁻¹ • ∫ y, biotIntegrand (azimuthalVorticity q) x y
    let Q := essSup (fun x : Space => ‖velocityCurl u x‖ / cylindricalRadius x) volume
    let a := transportedRingVolumeRadius α χ n
    Q = sSup ((fun Y : Plane => |initialVorticity α χ Y.1 Y.2| / Y.1) '' upperRing α χ n) ∧
      (∀ ρ : ℝ, (∀ Y ∈ upperRing α χ n, (φ Y s).1 ≤ ρ) → ∀ x : Space, ‖u x‖ ≤ Q * ρ * a) ∧
      (∀ x : Space, ‖u x‖ ≤ Q * sSup ((fun Y => (φ Y s).1) '' upperRing α χ n) * a) ∧
      (0 ≤ -(fderiv ℝ u 0 axialUnitVector 2) ∧
        fderiv ℝ u 0 axialUnitVector 2 = labelStrain (ringMeasure α χ) φ n s ∧
        -(fderiv ℝ u 0 axialUnitVector 2) ≤ Q * a) := by
  have hB := (isCompact_upperRing χ n hp hα).image_of_continuousOn
    (fun Y hY => (hd Y hY).continuousAt.continuousWithinAt)
  have hs : HasCompactSupport (azimuthalVorticity q) :=
    (isCompact_reflectedCylindricalRing hB).of_isClosed_subset (isClosed_tsupport _)
      (tsupport_transported_reflectedRing hB ho hcut)
  have hcurl := velocityCurl_biotSavart_azimuthal hc hs
    (biotSavart_holderVelocity hp (by linarith) hc hs hH hh).1
  obtain ⟨hQ₀, hQeq, hQ⟩ := transportedRing_essSup_specific χ hp hα n hc ho hpos ht hcut
  dsimp only
  rw [hcurl]
  exact ⟨hQeq, transportedRing_biotSavart_volume_bounds χ hp hα n s hc hH hh ho hd hinj hpos hj ht hcut hQ₀ hQ⟩

end
end EulerBlowup
