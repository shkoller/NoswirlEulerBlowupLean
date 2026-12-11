import EulerBlowup.ExteriorProfile
import EulerBlowup.GreenSpatialDerivatives

/-! Identification of the exterior profile with the meridional Biot–Savart velocity. -/
namespace EulerBlowup
open Set Filter MeasureTheory MeasureTheory.Measure ContinuousLinearMap
open scoped Topology RealInnerProductSpace
noncomputable section
local notation "Plane" => ℝ × ℝ
local notation "Upper" => SProd.sprod (Ioi (0:ℝ)) (Ioi (0:ℝ))
private abbrev e (i : Fin 3) : Space := EuclideanSpace.single i 1

private theorem exterior_cylindrical_coords (y : Plane) (θ : ℝ) :
    cylindricalPoint y θ = WithLp.toLp 2 ![y.1*Real.cos θ,y.1*Real.sin θ,y.2] := by
  ext i
  fin_cases i <;> simp [cylindricalPoint,PiLp.smul_apply,PiLp.add_apply]

private theorem exterior_cylindrical_radius (y : Plane) (hy : 0 < y.1) (θ : ℝ) :
    cylindricalRadius (cylindricalPoint y θ) = y.1 := by
  simp [cylindricalRadius,exterior_cylindrical_coords]
  rw [show (y.1*Real.cos θ)^2+(y.1*Real.sin θ)^2 = y.1^2 by
    linear_combination y.1^2 * Real.sin_sq_add_cos_sq θ,Real.sqrt_sq hy.le]

private theorem exterior_radial_biot_in_angle (q : ℝ → ℝ → ℝ) (x y : Plane) (hy : 0 < y.1) (θ : ℝ) :
    y.1*biotIntegrand (azimuthalVorticity q) (meridionalEmbedding x) (cylindricalPoint y θ) 0 =
      -q y.1 y.2*radialPairKernel false x y θ := by
  let X := meridionalEmbedding x
  let Y := cylindricalPoint y θ
  have hrad : cylindricalRadius Y = y.1 := exterior_cylindrical_radius y hy θ
  have hden : verticalPairDenominator false x y θ = ‖X-Y‖^2 := by
    simp [X,Y,meridionalEmbedding_coords,exterior_cylindrical_coords,verticalPairDenominator,
      verticalPairHorizontal,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three,PiLp.sub_apply]
    linear_combination -y.1^2 * Real.sin_sq_add_cos_sq θ
  have hcross : cartesianCross (azimuthalVorticity q Y) (X-Y) 0 =
      q y.1 y.2 * Real.cos θ * (x.2-y.2) := by
    change (azimuthalVorticity q Y) 1 * (X-Y) 2 - (azimuthalVorticity q Y) 2 * (X-Y) 1 = _
    simp only [azimuthalVorticity,hrad,PiLp.smul_apply,smul_eq_mul]
    simp [X,Y,meridionalEmbedding_coords,exterior_cylindrical_coords,PiLp.sub_apply]
    field_simp [hy.ne']; simp
  change y.1*((‖X-Y‖^3)⁻¹*cartesianCross (azimuthalVorticity q Y) (X-Y) 0) = _
  rw [hcross,radialPairKernel,hden,Real.sqrt_sq (norm_nonneg _),← pow_succ]
  simp only [Bool.false_eq_true,if_false]
  ring

private theorem exterior_radialPairKernel_continuous (b : Bool) {x y : Plane}
    (hx : x ∈ Upper) (hy : y ∈ Upper) (hne : x ≠ y) : Continuous (radialPairKernel b x y) := by
  have hx' : 0 < x.1 ∧ 0 < x.2 := hx
  have hy' : 0 < y.1 ∧ 0 < y.2 := hy
  have h := sq_pos_of_pos (meridionalRadius_pos (sub_ne_zero.mpr hne))
  have hpos (θ : ℝ) : 0 < verticalPairDenominator b x y θ := by
    have hh := h.trans_le (greenDenominator_ge_distance_sq hx'.1.le hx'.2.le hy'.1.le hy'.2.le θ
      (τ := 0) le_rfl)
    simp only [greenDenominator,mul_zero,zero_mul,add_zero] at hh
    cases b
    · exact hh
    · rw [verticalPairDenominator_reflected]
      exact hh.trans_le (le_add_of_nonneg_right (by positivity [hx'.2,hy'.2]))
  have hd : Continuous (verticalPairDenominator b x y) := by
    unfold verticalPairDenominator verticalPairHorizontal
    fun_prop
  unfold radialPairKernel
  exact ((continuous_const.mul Real.continuous_cos).mul continuous_const).mul
    ((hd.mul hd.sqrt).inv₀ (fun θ => (mul_pos (hpos θ) (Real.sqrt_pos.mpr (hpos θ))).ne'))

private theorem exterior_biotSavart_radial_of_integrable {q : ℝ → ℝ → ℝ} (x : Plane) (hx : x ∈ Upper)
    (hmv : Measurable (biotIntegrand (azimuthalVorticity q) (meridionalEmbedding x)))
    (hi : Integrable (biotIntegrand (azimuthalVorticity q) (meridionalEmbedding x)))
    (ho : ∀ r z, q r (-z) = -q r z) :
    ((4*Real.pi)⁻¹ • ∫ y, biotIntegrand (azimuthalVorticity q) (meridionalEmbedding x) y : Space) 0 =
    (4*Real.pi)⁻¹ * ∫ y in Upper, -q y.1 y.2 *
      ∫ θ, (radialPairKernel false x y θ-radialPairKernel true x y θ) ∂verticalPairAngleMeasure := by
  let f := fun y => biotIntegrand (azimuthalVorticity q) (meridionalEmbedding x) y 0
  let g := fun p : Plane => ∫ θ in (0:ℝ)..(2*Real.pi), p.1 * f (cylindricalPoint p θ)
  have hf : Integrable f := (EuclideanSpace.proj (𝕜 := ℝ) (0:Fin 3)).integrable_comp hi
  have hm : Measurable f := (EuclideanSpace.proj (𝕜 := ℝ) (0:Fin 3)).continuous.measurable.comp hmv
  have hg := integrable_cylindrical_angular_mean hm hf
  change Integrable g _ at hg
  have ha := (EuclideanSpace.proj (𝕜 := ℝ) (0:Fin 3)).integral_comp_comm hi
  change (∫ y, f y) = (∫ y, biotIntegrand (azimuthalVorticity q) (meridionalEmbedding x) y) 0 at ha
  change (4*Real.pi)⁻¹ * _ = _
  apply congrArg ((4*Real.pi)⁻¹ * ·)
  refine ha.symm.trans ((integral_cylindrical_coordinates hf).trans ((integral_fold_meridional_height hg).trans ?_))
  have hne : ∀ᵐ y ∂(volume : Measure Plane).restrict Upper, y ≠ x :=
    (volume.ae_ne x).filter_mono (ae_mono Measure.restrict_le_self)
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi),hne] with y hy hxy
  have hval (p : Plane) (hr : 0 < p.1) : g p =
      -q p.1 p.2 * ∫ θ, radialPairKernel false x p θ ∂verticalPairAngleMeasure := by
    change (∫ θ in (0:ℝ)..(2*Real.pi), p.1*f (cylindricalPoint p θ)) = _
    rw [intervalIntegral.integral_of_le (by positivity)]
    simp_rw [show ∀ θ, p.1*f (cylindricalPoint p θ) = -q p.1 p.2 * radialPairKernel false x p θ from
      exterior_radial_biot_in_angle q x p hr]
    rw [integral_const_mul]
    rfl
  have hiK (b : Bool) : Integrable (radialPairKernel b x y) verticalPairAngleMeasure :=
    (exterior_radialPairKernel_continuous b hx hy hxy.symm).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  rw [hval y hy.1,hval (y.1,-y.2) hy.1]
  change _ + -q y.1 (-y.2) * (∫ θ, radialPairKernel true x y θ ∂verticalPairAngleMeasure) = _
  rw [ho,integral_sub (hiK false) (hiK true)]
  ring

theorem exterior_reflectedCut_measurable {B : Set Plane} (hB : MeasurableSet B) :
    MeasurableSet (reflectedCylindricalRing B) :=
  hB.preimage (cylindricalRadius_lipschitz.continuous.measurable.prodMk
    ((PiLp.continuous_apply 2 _ (2:Fin 3)).abs.measurable))

/-- Both meridional components of the reflected cut are the corresponding
integrals of the Green velocity kernel. -/
theorem exterior_reflectedCut_greenVelocityPair {q : ℝ → ℝ → ℝ} {B : Set Plane}
    (hB : MeasurableSet B) (hU : B ⊆ Upper) (hq : Continuous (azimuthalVorticity q))
    (hsp : HasCompactSupport (azimuthalVorticity q)) (ho : ∀ r z, q r (-z) = -q r z)
    {x : Plane} (hx : x ∈ Upper) :
    reflectedCutVelocity q B (meridionalEmbedding x) 0 =
      (∫ y in B, exteriorProfileAmplitude q y*(greenVelocityPair x y).1) ∧
    reflectedCutVelocity q B (meridionalEmbedding x) 2 =
      (∫ y in B, exteriorProfileAmplitude q y*(greenVelocityPair x y).2) := by
  classical
  let Q := fun r z => if (r,|z|) ∈ B then q r z else 0
  let X := meridionalEmbedding x
  let S := reflectedCylindricalRing B
  have hmS := exterior_reflectedCut_measurable hB
  have hcut : biotIntegrand (azimuthalVorticity Q) X = S.indicator (biotIntegrand (azimuthalVorticity q) X) := by
    funext a
    by_cases hh : (cylindricalRadius a,|a 2|) ∈ B
    · rw [indicator_of_mem (show a ∈ S from hh)]
      simp [Q,biotIntegrand,azimuthalVorticity,hh]
    · rw [indicator_of_notMem (show a ∉ S from hh)]
      simp [Q,biotIntegrand,azimuthalVorticity,hh,cartesianCross]
  have hi := hcut ▸ (biotIntegrand_integrable hq hsp X).indicator hmS
  have hmeas := hcut ▸ (((biotIntegrand_measurable hq).comp
    (measurable_const.prodMk measurable_id)).indicator hmS)
  have hodd (r z : ℝ) : Q r (-z) = -Q r z := by
    by_cases hh : (r,|z|) ∈ B <;> simp [Q,abs_neg,hh,ho]
  have h0 := exterior_biotSavart_radial_of_integrable (q := Q) x hx hmeas hi hodd
  have h2 := biotSavart_vertical_of_integrable (q := Q) x hx hmeas hi hodd
  change _ ∧ _
  unfold reflectedCutVelocity
  rw [← integral_indicator hmS,← hcut,h0,h2]
  simp only [greenVelocityPair]
  constructor
  · let K := fun y => ∫ θ, radialPairKernel false x y θ-radialPairKernel true x y θ ∂verticalPairAngleMeasure
    change (4*Real.pi)⁻¹*(∫ y in Upper,-Q y.1 y.2*K y) =
      ∫ y in B, exteriorProfileAmplitude q y*((4*Real.pi)⁻¹*K y)
    rw [setIntegral_eq_of_subset_of_forall_diff_eq_zero (measurableSet_Ioi.prod measurableSet_Ioi)
      hU (f := fun y => -Q y.1 y.2*K y) (fun y hy => by
        change -Q y.1 y.2*K y = 0
        have hh : (y.1,|y.2|) ∉ B := by
          rw [abs_of_pos (show 0 < y.2 from hy.1.2)]
          exact hy.2
        simp [Q,hh]),← integral_const_mul]
    apply setIntegral_congr_fun hB
    intro y hy
    have hY := hU hy
    change (4*Real.pi)⁻¹*(-Q y.1 y.2*K y) = exteriorProfileAmplitude q y*((4*Real.pi)⁻¹*K y)
    rw [exteriorProfileAmplitude_eq hY.1]
    simp [Q,abs_of_pos (show 0 < y.2 from hY.2),hy]
    ring
  · let K := fun y => ∫ θ, verticalPairKernel false x y θ-verticalPairKernel true x y θ ∂verticalPairAngleMeasure
    change (4*Real.pi)⁻¹*(∫ y in Upper,-Q y.1 y.2*K y) =
      ∫ y in B, exteriorProfileAmplitude q y*((4*Real.pi)⁻¹*K y)
    rw [setIntegral_eq_of_subset_of_forall_diff_eq_zero (measurableSet_Ioi.prod measurableSet_Ioi)
      hU (f := fun y => -Q y.1 y.2*K y) (fun y hy => by
        change -Q y.1 y.2*K y = 0
        have hh : (y.1,|y.2|) ∉ B := by
          rw [abs_of_pos (show 0 < y.2 from hy.1.2)]
          exact hy.2
        simp [Q,hh]),← integral_const_mul]
    apply setIntegral_congr_fun hB
    intro y hy
    have hY := hU hy
    change (4*Real.pi)⁻¹*(-Q y.1 y.2*K y) = exteriorProfileAmplitude q y*((4*Real.pi)⁻¹*K y)
    rw [exteriorProfileAmplitude_eq hY.1]
    simp [Q,abs_of_pos (show 0 < y.2 from hY.2),hy]
    ring

private theorem exterior_green_potential_derivative {q : ℝ → ℝ → ℝ} {B : Set Plane}
    (hB : IsCompact B) (hU : B ⊆ Upper) (hq : Continuous (azimuthalVorticity q))
    {ρ : ℝ} (hρ : 0<ρ) (hrad : ∀ y ∈ B, ρ ≤ meridionalRadius y) {x : Plane}
    (hx : x ∈ Upper) (hxr : meridionalRadius x < ρ) :
    let L := fun y => exteriorProfileAmplitude q y • greenSpatialD x y
    IntegrableOn L B ∧ HasFDerivAt (fun z => ∫ y in B, exteriorProfileAmplitude q y*meridionalGreen z y)
      (∫ y in B, L y) x := by
  let R := (ρ+meridionalRadius x)/2
  let O := {z : Plane | x.1/2 < z.1 ∧ 0 < z.2 ∧ meridionalRadius z < R}
  have hho : IsOpen O := (isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt continuous_const continuous_snd).inter (isOpen_lt continuous_meridionalRadius continuous_const))
  have hxc : 0 < x.1 ∧ 0 < x.2 := hx
  have hxO : x ∈ O := ⟨half_lt_self hxc.1,hxc.2,by dsimp [R]; linarith⟩
  obtain ⟨B₀,hB₀⟩ := hB.exists_bound_of_continuousOn continuous_fst.continuousOn
  let M := max 0 B₀
  have hM : 0 ≤ M := le_max_left _ _
  have hbound (y : Plane) (hy : y ∈ B) : y.1 ≤ M :=
    ((le_abs_self _).trans (hB₀ y hy)).trans (le_max_right _ _)
  have hmin : ∃ b : ℝ, 0 < b ∧ ∀ y ∈ B, b ≤ y.1 := by
    by_cases hnon : B.Nonempty
    · obtain ⟨y,hy,hm⟩ := hB.exists_isMinOn hnon continuous_fst.continuousOn
      exact ⟨y.1,(hU hy).1,fun _ h => hm h⟩
    · exact ⟨1,one_pos,fun y hy => (hnon ⟨y,hy⟩).elim⟩
  obtain ⟨b,hb,hbmin⟩ := hmin
  let e₀ := min (x.1/2) b
  let d := ρ-R
  have he : 0 < e₀ := lt_min (half_pos hxc.1) hb
  have hd : 0 < d := by dsimp [d,R]; linarith
  have hR : 0 < R := by dsimp [R]; positivity [show 0 ≤ meridionalRadius x from norm_nonneg _]
  let A := exteriorProfileAmplitude q
  let μ := (volume : Measure Plane).restrict B
  have hAc : Continuous A :=
    ((PiLp.continuous_apply 2 _ (1:Fin 3)).comp (hq.comp meridionalEmbedding.continuous)).neg
  have hAi : Integrable A μ := hAc.continuousOn.integrableOn_compact hB
  have hFmeas (z : Plane) : Measurable (fun y => A y*meridionalGreen z y) :=
    hAc.measurable.mul (measurable_meridionalGreen.comp (measurable_const.prodMk measurable_id))
  have hDmeas (z : Plane) : Measurable (fun y => A y • greenSpatialD z y) :=
    hAc.measurable.smul (measurable_greenSpatialD.comp (measurable_const.prodMk measurable_id))
  have hgeom (z y : Plane) (hz : z ∈ O) (hy : y ∈ B) :
      d ≤ meridionalRadius (z-y) ∧ z ≠ y ∧ z.1 ≤ R ∧ z ∈ Upper := by
    have hh := norm_sub_norm_le (meridionalEmbedding y) (meridionalEmbedding z)
    rw [exterior_embedding_norm,exterior_embedding_norm,norm_sub_rev (meridionalEmbedding y) (meridionalEmbedding z),← map_sub,exterior_embedding_norm] at hh
    have hh' : d ≤ meridionalRadius (z-y) := (sub_le_sub (hrad y hy) hz.2.2.le).trans hh
    have hrz : z.1 ≤ R := by
      have hc := (PiLp.norm_apply_le (meridionalEmbedding z) (0:Fin 3))
      rw [exterior_embedding_norm] at hc
      rw [meridionalEmbedding_coords] at hc
      exact ((le_abs_self _).trans hc).trans hz.2.2.le
    have hne : z ≠ y := by
      intro he
      have ht : meridionalRadius z < ρ :=
        hz.2.2.trans_le (by dsimp [R]; linarith : R ≤ ρ)
      rw [he] at ht
      exact ht.not_ge (hrad y hy)
    exact ⟨hh',hne,hrz,(half_pos hxc.1).trans hz.1,hz.2.1⟩
  have hD_bound (z y : Plane) (hz : z ∈ O) (hy : y ∈ B) :
      ‖A y • greenSpatialD z y‖ ≤ ‖A y‖*(Real.pi*R*M/(e₀*d)) := by
    obtain ⟨hdd,hne,hrz,hz'⟩ := hgeom z y hz hy
    have hsq : d^2 ≤ (z.1-y.1)^2+(z.2-y.2)^2 := by
      have h := pow_le_pow_left₀ hd.le hdd 2
      rwa [meridionalRadius_sq] at h
    have hprod : z.1*y.1 ≤ R*M := mul_le_mul hrz (hbound y hy) (hU hy).1.le hR.le
    have hn := norm_greenSpatialD_le he hd ((min_le_left ..).trans hz.1.le)
      ((min_le_right ..).trans (hbmin y hy)) hz'.2 (hU hy).2 hne hsq
    rw [norm_smul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    exact hn.trans (div_le_div_of_nonneg_right
      (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hprod Real.pi_pos.le) (mul_nonneg he.le hd.le))
  have hFc : Integrable (fun y => A y*meridionalGreen x y) μ := by
    apply (hAi.norm.mul_const (R*M*d⁻¹)).mono' (hFmeas x).aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ := volume) hB.measurableSet] with y hy
    obtain ⟨hdd,hne,hrz,hz'⟩ := hgeom x y hxO hy
    have hy' := hU hy
    rw [norm_mul,Real.norm_eq_abs (meridionalGreen ..)]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    exact (abs_green_le_inverse_dist hz'.1 hz'.2 hy'.1 hy'.2 hne).trans
      (mul_le_mul (mul_le_mul hrz (hbound y hy) hy'.1.le hR.le)
        ((inv_le_inv₀ (hd.trans_le hdd) hd).mpr hdd) (inv_nonneg.mpr (norm_nonneg _)) (mul_nonneg hR.le hM))
  have hDi : Integrable (fun y => A y • greenSpatialD x y) μ :=
    (hAi.norm.mul_const (Real.pi*R*M/(e₀*d))).mono' (hDmeas x).aestronglyMeasurable
      ((ae_restrict_mem (μ := volume) hB.measurableSet).mono (fun y hy => hD_bound x y hxO hy))
  refine ⟨hDi,?_⟩
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := μ) (s := O)
    (F := fun z y => A y*meridionalGreen z y) (F' := fun z y => A y • greenSpatialD z y)
    (bound := fun y => ‖A y‖*(Real.pi*R*M/(e₀*d))) (hho.mem_nhds hxO)
    (Eventually.of_forall (fun z => (hFmeas z).aestronglyMeasurable)) hFc
    (hDmeas x).aestronglyMeasurable ?_ (hAi.norm.mul_const _) ?_
  · exact (ae_restrict_mem (μ := volume) hB.measurableSet).mono fun y hy z hz => hD_bound z y hz hy
  · refine (ae_restrict_mem (μ := volume) hB.measurableSet).mono fun y hy z hz => ?_
    obtain ⟨_,hne,_,hz'⟩ := hgeom z y hz hy
    exact (meridionalGreen_hasFDerivAt_spatial hz' (hU hy) hne).const_mul (A y)

/-- The positive meridional components are obtained by differentiating
the exterior profile with the cylindrical factors left explicit. -/
theorem exterior_reflectedCut_profile_components {q : ℝ → ℝ → ℝ} {B : Set Plane}
    (hB : IsCompact B) (hU : B ⊆ Upper) (hq : Continuous (azimuthalVorticity q))
    (hsp : HasCompactSupport (azimuthalVorticity q)) (ho : ∀ r z, q r (-z) = -q r z)
    {ρ : ℝ} (hρ : 0<ρ) (hrad : ∀ y ∈ B, ρ ≤ meridionalRadius y) {x : Plane}
    (hx : x ∈ Upper) (hxr : meridionalRadius x < ρ) :
    let X := meridionalEmbedding x
    let P := exteriorProfile q B X
    let D := exteriorProfileD q B X
    reflectedCutVelocity q B X 0 = (x.1/2)*(P+x.2*D (e 2)) ∧
    reflectedCutVelocity q B X 2 = -(x.2/2)*(2*P+x.1*D (e 0)) := by
  let X := meridionalEmbedding x
  let W := reflectedCutVelocity q B X
  let P := exteriorProfile q B X
  let D := exteriorProfileD q B X
  let L := ∫ y in B, exteriorProfileAmplitude q y • greenSpatialD x y
  obtain ⟨hi,hL⟩ := exterior_green_potential_derivative hB hU hq hρ hrad hx hxr
  have hai := exteriorProfile_ae_parameters hB.measurableSet hρ hrad
  have hPd : HasFDerivAt (exteriorProfile q B) D X :=
    exteriorAverage_hasFDerivAt measurable_exteriorProfileRadius measurable_exteriorProfileVector
      (measurable_exteriorProfileWeight hq) (integrable_exteriorProfileWeight hB hq hρ hrad)
      hρ hai (by simpa only [X,exterior_embedding_norm] using hxr)
  have heq : (fun z => ∫ y in B, exteriorProfileAmplitude q y*meridionalGreen z y) =ᶠ[𝓝 x]
      (fun z : Plane => (z.1^2*z.2/2)*exteriorProfile q B (meridionalEmbedding z)) := by
    have hGood : IsOpen {z : Plane | z ∈ Upper ∧ meridionalRadius z < ρ} :=
      (isOpen_Ioi.prod isOpen_Ioi).inter (isOpen_lt continuous_meridionalRadius continuous_const)
    filter_upwards [hGood.mem_nhds ⟨hx,hxr⟩] with z hz
    exact exteriorProfile_eq_green_potential hB hU hq hρ hrad hz.1 hz.2
  have hG := hL.congr_of_eventuallyEq heq.symm
  have hr := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := x)
  have hz := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := x)
  have hprod₀ := (((hr.pow 2).mul hz).const_mul (1/2:ℝ)).mul (hPd.comp x meridionalEmbedding.hasFDerivAt)
  have hh : (fun z : Plane => (z.1^2*z.2/2)*exteriorProfile q B (meridionalEmbedding z)) =ᶠ[𝓝 x]
      ((fun z : Plane => (1/2:ℝ)*(z.1^2*z.2))*(exteriorProfile q B ∘ meridionalEmbedding)) :=
    Eventually.of_forall fun z => by simp [div_eq_mul_inv, mul_comm]
  have hprod := hprod₀.congr_of_eventuallyEq hh
  have hd := hG.unique hprod
  have hW := exterior_reflectedCut_greenVelocityPair hB.measurableSet hU hq hsp ho hx
  have hLapp (v : Plane) :
      L v = -(x.1*W 2)*v.1+(x.1*W 0)*v.2 := by
    have h := (ContinuousLinearMap.apply ℝ ℝ v).integral_comp_comm hi
    change (∫ y in B, exteriorProfileAmplitude q y*greenSpatialD x y v) = L v at h
    rw [← h]
    have ha : IntegrableOn (fun y => exteriorProfileAmplitude q y*greenSpatialD x y (1,0)) B :=
      (ContinuousLinearMap.apply ℝ ℝ ((1,0):Plane)).integrable_comp hi
    have hb : IntegrableOn (fun y => exteriorProfileAmplitude q y*greenSpatialD x y (0,1)) B :=
      (ContinuousLinearMap.apply ℝ ℝ ((0,1):Plane)).integrable_comp hi
    simp only [greenSpatialD_apply,mul_one,mul_zero,add_zero,zero_add] at ha hb
    have he (y : Plane) : exteriorProfileAmplitude q y*greenSpatialD x y v =
      v.1*(exteriorProfileAmplitude q y*(-(x.1*(greenVelocityPair x y).2)))+
      v.2*(exteriorProfileAmplitude q y*(x.1*(greenVelocityPair x y).1)) := by
      rw [greenSpatialD_apply]
      ring
    simp_rw [he]
    rw [integral_add (ha.const_mul _) (hb.const_mul _),integral_const_mul,integral_const_mul]
    simp_rw [show ∀ y : Plane, exteriorProfileAmplitude q y*(-(x.1*(greenVelocityPair x y).2)) =
        -x.1*(exteriorProfileAmplitude q y*(greenVelocityPair x y).2) by intro; ring,
      show ∀ y : Plane, exteriorProfileAmplitude q y*(x.1*(greenVelocityPair x y).1) =
        x.1*(exteriorProfileAmplitude q y*(greenVelocityPair x y).1) by intro; ring]
    rw [integral_const_mul,integral_const_mul,← hW.1,← hW.2]
    change v.1*(-x.1*W 2)+v.2*(x.1*W 0) = _
    ring
  have hrE : meridionalEmbedding (1,0) = e 0 := by simp [meridionalEmbedding]
  have hzE : meridionalEmbedding (0,1) = e 2 := by simp [meridionalEmbedding]
  have h0 := congrArg (fun M : Plane →L[ℝ] ℝ => M (1,0)) hd
  have h2 := congrArg (fun M : Plane →L[ℝ] ℝ => M (0,1)) hd
  change L (1,0) = _ at h0
  change L (0,1) = _ at h2
  rw [hLapp] at h0 h2
  simp [hrE,hzE,smul_eq_mul] at h0 h2
  change W 0 = x.1/2*(P+x.2*D (e 2)) ∧ W 2 = -(x.2/2)*(2*P+x.1*D (e 0))
  exact ⟨(mul_left_cancel₀ hx.1.ne' (by dsimp [P,D]; linear_combination h2)),
    (mul_left_cancel₀ hx.1.ne' (by dsimp [P,D]; linear_combination -h0))⟩

end
end EulerBlowup
