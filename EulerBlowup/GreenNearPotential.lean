import EulerBlowup.GreenTailStrain
import EulerBlowup.GreenLog
import EulerBlowup.EulerMeridionalVolume
import EulerBlowup.NarrowCylinder
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! The near part of the Green potential of an isolated transported vortex ring. -/
namespace EulerBlowup
open Set Filter MeasureTheory MeasureTheory.Measure
open scoped NNReal ENNReal
noncomputable section
local notation "Plane" => ℝ × ℝ
private abbrev EuclideanPlane := EuclideanSpace ℝ (Fin 2)

def toEuclideanPlane : Plane ≃ᵐ EuclideanPlane :=
  (MeasurableEquiv.finTwoArrow (α := ℝ)).symm.trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))

theorem measurePreserving_toEuclideanPlane : MeasurePreserving toEuclideanPlane :=
  (PiLp.volume_preserving_toLp (Fin 2)).comp (volume_preserving_finTwoArrow ℝ).symm

theorem norm_toEuclideanPlane (x : Plane) : ‖toEuclideanPlane x‖ = meridionalRadius x := rfl

private theorem toEuclideanPlane_sub (x y : Plane) :
    toEuclideanPlane (x-y) = toEuclideanPlane x - toEuclideanPlane y := by
  change WithLp.toLp 2 ![(x-y).1,(x-y).2] = WithLp.toLp 2 ![x.1,x.2] - WithLp.toLp 2 ![y.1,y.2]
  rw [← WithLp.toLp_sub]
  congr 1
  ext i
  fin_cases i <;> rfl

private theorem norm_sub_radius_le (x y : Plane) :
    |meridionalRadius x - meridionalRadius y| ≤ meridionalRadius (x-y) := by
  simp only [← norm_toEuclideanPlane, toEuclideanPlane_sub]
  exact abs_norm_sub_norm_le _ _

private theorem abs_fst_le_meridionalRadius (x : Plane) : |x.1| ≤ meridionalRadius x := by
  apply (sq_le_sq₀ (abs_nonneg _) (show 0 ≤ meridionalRadius x from norm_nonneg _)).mp
  rw [sq_abs, meridionalRadius_sq]
  exact le_add_of_nonneg_right (sq_nonneg _)

private theorem abs_snd_le_meridionalRadius (x : Plane) : |x.2| ≤ meridionalRadius x := by
  apply (sq_le_sq₀ (abs_nonneg _) (show 0 ≤ meridionalRadius x from norm_nonneg _)).mp
  rw [sq_abs, meridionalRadius_sq]
  exact le_add_of_nonneg_left (sq_nonneg _)

private def logDiskProfile (δ t : ℝ) : ℝ := max 0 (Real.log (δ/t))

private theorem logDiskProfile_nonneg (δ t : ℝ) : 0 ≤ logDiskProfile δ t := le_max_left _ _

private theorem radial_logDisk_integral {δ : ℝ} (hδ : 0 < δ) :
    IntegrableOn (fun t : ℝ => t * logDiskProfile δ t) (Ioi (0:ℝ)) ∧
      (∫ t in Ioi (0:ℝ), t * logDiskProfile δ t) = δ^2/4 := by
  let g := fun t : ℝ => t*Real.log δ - t*Real.log t
  let F := fun t : ℝ => (t/2)*g t + t^2/4
  have hgc : Continuous g := (continuous_id.mul continuous_const).sub Real.continuous_mul_log
  have hFc : Continuous F := by
    unfold F
    exact ((continuous_id.div_const 2).mul hgc).add ((continuous_id.pow 2).div_const 4)
  have hgI := hgc.intervalIntegrable 0 δ (μ := volume)
  have hder (t : ℝ) (ht : t ∈ Ioo (0:ℝ) δ) : HasDerivAt F (g t) t := by
    have ht₀ : 0 < t := ht.1
    have hg := ((hasDerivAt_id t).mul_const (Real.log δ)).sub
      ((hasDerivAt_id t).mul (Real.hasDerivAt_log ht₀.ne'))
    have hF := (((hasDerivAt_id t).div_const (2:ℝ)).mul hg).add
      (((hasDerivAt_id t).pow 2).div_const (4:ℝ))
    convert hF using 1
    dsimp [g]
    field_simp [ht₀.ne']
    ring
  have hI : (∫ t in (0:ℝ)..δ, g t) = δ^2/4 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hδ.le hFc.continuousOn hder hgI]
    simp [F,g]
  have heq (t : ℝ) (ht : t ∈ Ioi (0:ℝ)) :
      t*logDiskProfile δ t = (Ioc (0:ℝ) δ).indicator g t := by
    have ht₀ : 0 < t := ht
    by_cases hle : t ≤ δ
    · rw [indicator_of_mem (show t ∈ Ioc (0:ℝ) δ from ⟨ht₀,hle⟩), logDiskProfile,
        max_eq_right (Real.log_nonneg ((one_le_div ht₀).mpr hle)), Real.log_div hδ.ne' ht₀.ne']
      simp [g,mul_sub]
    · rw [indicator_of_notMem (show t ∉ Ioc (0:ℝ) δ from fun hm => hle hm.2), logDiskProfile,
        max_eq_left (Real.log_nonpos (div_nonneg hδ.le ht₀.le) ((div_le_one ht₀).mpr (le_of_not_ge hle))), mul_zero]
  have hgInt : IntegrableOn g (Ioc (0:ℝ) δ) := hgI.1
  constructor
  · exact ((hgInt.integrable_indicator measurableSet_Ioc).integrableOn).congr_fun
      (fun t ht => (heq t ht).symm) measurableSet_Ioi
  · rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_indicator measurableSet_Ioc,
      Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_left.mpr (Ioc_subset_Ioi_self : Ioc (0:ℝ) δ ⊆ Ioi 0),
      ← intervalIntegral.integral_of_le hδ.le, hI]

private theorem logDisk_on_plane {δ : ℝ} (hδ : 0 < δ) (x : Plane) :
    Integrable (fun y : Plane => logDiskProfile δ (meridionalRadius (x-y))) ∧
      (∫ y : Plane, logDiskProfile δ (meridionalRadius (x-y))) = Real.pi*δ^2/2 := by
  have hrad := radial_logDisk_integral hδ
  have hI : Integrable (fun u : EuclideanPlane => logDiskProfile δ ‖u‖) := by
    apply (integrable_fun_norm_addHaar (volume : Measure EuclideanPlane)).mpr
    simpa only [finrank_euclideanSpace_fin, Nat.reduceSub, pow_one, smul_eq_mul] using hrad.1
  have hi : Integrable (fun y : Plane => logDiskProfile δ (meridionalRadius y)) := by
    simpa only [Function.comp_apply, norm_toEuclideanPlane] using
      (measurePreserving_toEuclideanPlane.integrable_comp_emb toEuclideanPlane.measurableEmbedding).mpr hI
  letI : (volume : Measure Plane).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  refine ⟨(integrable_comp_sub_left _ x).mpr hi,?_⟩
  rw [integral_sub_left_eq_self (fun y : Plane => logDiskProfile δ (meridionalRadius y)) volume x]
  calc
    _ = ∫ u : EuclideanPlane, logDiskProfile δ ‖u‖ := by
      simpa only [norm_toEuclideanPlane] using
        measurePreserving_toEuclideanPlane.integral_comp toEuclideanPlane.measurableEmbedding
          (fun u => logDiskProfile δ ‖u‖)
    _ = _ := by
      rw [integral_fun_norm_addHaar, finrank_euclideanSpace_fin]
      simp only [Nat.reduceSub, pow_one, smul_eq_mul, nsmul_eq_mul, Measure.real, EuclideanSpace.volume_ball_fin_two,
        ENNReal.ofReal_one, one_pow, one_mul, ENNReal.toReal_ofReal Real.pi_pos.le]
      rw [hrad.2]
      ring

/-- Close to a point of the cone, both transported coordinates stay positive and
the axial kernel bounds the local mass at the squared length scale. -/
private theorem near_potential_geometry {x y : Plane} (hz : 0 < x.2)
    (hl : 2*x.2 ≤ x.1) (hu : x.1 ≤ 4*x.2)
    (hn : meridionalRadius (x-y) < meridionalRadius x/5) :
    (4/5:ℝ)*meridionalRadius x ≤ meridionalRadius y ∧
      meridionalRadius y ≤ (6/5:ℝ)*meridionalRadius x ∧
      y.1 ≤ (6/5:ℝ)*meridionalRadius x ∧
      1 ≤ 57*((6/5:ℝ)*meridionalRadius x)^2*halfAxialKernel y := by
  let b := meridionalRadius x
  let b' := meridionalRadius y
  have hr : 0 < x.1 := by linarith
  have hb : 0 < b := meridionalRadius_pos (fun h => hr.ne' (by simp [h]))
  have hdist := abs_le.mp (norm_sub_radius_le x y)
  have hbLo : (4/5:ℝ)*b ≤ b' := by linarith only [hdist.2, hn]
  have hbHi : b' ≤ (6/5:ℝ)*b := by linarith only [hdist.1, hn]
  have hb' : 0 < b' := (by positivity : 0 < (4/5:ℝ)*b).trans_le hbLo
  have hxR : (447/500:ℝ)*b ≤ x.1 := by
    apply (sq_le_sq₀ (by positivity) hr.le).mp
    rw [mul_pow, show b^2 = x.1^2+x.2^2 by exact meridionalRadius_sq x]
    have h := pow_le_pow_left₀ (by positivity : 0 ≤ 2*x.2) hl 2
    nlinarith only [h,sq_nonneg x.1]
  have hxZ : (121/500:ℝ)*b ≤ x.2 := by
    apply (sq_le_sq₀ (by positivity) hz.le).mp
    rw [mul_pow, show b^2 = x.1^2+x.2^2 by exact meridionalRadius_sq x]
    have h := pow_le_pow_left₀ hr.le hu 2
    nlinarith only [h,sq_nonneg x.2]
  have hr' : (347/500:ℝ)*b ≤ y.1 := by
    have h := (le_abs_self ((x-y).1)).trans (abs_fst_le_meridionalRadius (x-y))
    change x.1-y.1 ≤ _ at h
    linarith only [h,hxR,hn]
  have hz' : (21/500:ℝ)*b ≤ y.2 := by
    have h := (le_abs_self ((x-y).2)).trans (abs_snd_le_meridionalRadius (x-y))
    change x.2-y.2 ≤ _ at h
    linarith only [h,hxZ,hn]
  refine ⟨hbLo,hbHi,(le_abs_self _).trans ((abs_fst_le_meridionalRadius y).trans hbHi),?_⟩
  change 1 ≤ 57*((6/5:ℝ)*b)^2*((3/2:ℝ)*y.1^2*y.2/b'^5)
  rw [← mul_div_assoc]
  apply (le_div_iff₀ (pow_pos hb' 5)).mpr
  simp only [one_mul]
  have h := pow_le_pow_left₀ hb'.le hbHi 5
  calc
    _ ≤ ((6/5:ℝ)*b)^5 := h
    _ ≤ 57*((6/5:ℝ)*b)^2*((3/2:ℝ)*(((347/500:ℝ)*b)^2)*((21/500:ℝ)*b)) := by
      nlinarith only [pow_nonneg hb.le 5]
    _ ≤ _ := by gcongr

private theorem log_near_uniform {η : ℝ} (hη : 0 < η) :
    1+Real.log 3+(3/2:ℝ)*Real.log η ≤ (9/4:ℝ)*Real.sqrt η := by
  let t := Real.sqrt η
  have ht : 0 < t := Real.sqrt_pos.mpr hη
  have hlogη : Real.log η = 2*Real.log t := by
    have h := Real.log_pow t 2
    rw [show t^2 = η from Real.sq_sqrt hη.le] at h
    simpa using h
  have hexp : (64/9:ℝ) ≤ Real.exp 2 := by
    apply le_trans _ (Real.sum_le_exp_of_nonneg (show 0 ≤ (2:ℝ) by norm_num) 6)
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have hconstant : Real.log 3 + 3*Real.log (4/3) ≤ 2 := by
    have h : Real.log ((4/3:ℝ)^3) = 3*Real.log (4/3) := by simp [Real.log_pow]
    rw [← h, ← Real.log_mul (by norm_num : (3:ℝ) ≠ 0) (by positivity : ((4/3:ℝ)^3) ≠ 0)]
    rw [show (3:ℝ)*(4/3)^3 = 64/9 by norm_num]
    exact (Real.log_le_iff_le_exp (by positivity)).mpr hexp
  have h := Real.log_le_sub_one_of_pos (show 0 < t/(4/3) by positivity)
  rw [Real.log_div ht.ne' (by norm_num)] at h
  rw [hlogη]
  linarith only [h,hconstant]

private theorem near_δ_parameters {ζ b : ℝ} (hζ : 0 < ζ) (hb : 0 < b)
    (η : ℝ) (hη : η = 2*b/ζ) :
    let δ := b*η^(-(3/2:ℝ))
    0 < δ ∧ b*δ^2 = ζ^3/8 ∧
      (∀ d : ℝ, 0 < d →
        1+Real.log (3*b/d) ≤ 1+Real.log 3+(3/2:ℝ)*Real.log η+logDiskProfile δ d) ∧
      b^(-(1/2:ℝ))*(1+Real.log 3+(3/2:ℝ)*Real.log η) ≤
        (9/4:ℝ)*Real.sqrt 2*ζ^(-(1/2:ℝ)) := by
  let δ := b*η^(-(3/2:ℝ))
  have he : 0 < η := by rw [hη]; positivity
  have hδ : 0 < δ := by dsimp [δ]; positivity
  refine ⟨hδ, ?_, ?_, ?_⟩
  · have hp : (η^(-(3/2:ℝ)))^2 = (η^3)⁻¹ := by
      rw [← Real.rpow_mul_natCast he.le]
      norm_num
      rfl
    change b*(b*η^(-(3/2:ℝ)))^2 = _
    rw [mul_pow,hp,hη]
    field_simp
    ring
  · intro d hd
    have heq : Real.log (3*b/d) = Real.log 3+(3/2:ℝ)*Real.log η+Real.log (δ/d) := by
      rw [Real.log_div (by positivity) hd.ne', Real.log_mul (by norm_num) hb.ne',
        Real.log_div hδ.ne' hd.ne']
      dsimp [δ]
      rw [Real.log_mul hb.ne' (Real.rpow_pos_of_pos he _).ne', Real.log_rpow he]
      ring
    change 1+Real.log (3*b/d) ≤ 1+Real.log 3+(3/2:ℝ)*Real.log η+logDiskProfile δ d
    rw [heq]
    have hn : Real.log (δ/d) ≤ logDiskProfile δ d := le_max_right _ _
    linarith only [hn]
  · apply (mul_le_mul_of_nonneg_left (log_near_uniform he) (Real.rpow_nonneg hb.le _)).trans_eq
    have heq : b^(-(1/2:ℝ))*Real.sqrt η = Real.sqrt 2*ζ^(-(1/2:ℝ)) := by
      rw [Real.rpow_neg hb.le, Real.rpow_neg hζ.le, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, hη,
        Real.sqrt_div (by positivity : 0 ≤ 2*b), Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
      field_simp [(Real.sqrt_pos.mpr hb).ne', (Real.sqrt_pos.mpr hζ).ne']
    rw [← mul_assoc, mul_comm (b^(-(1/2:ℝ))) (9/4:ℝ), mul_assoc, heq, mul_assoc]

private theorem near_tail_coefficient :
    (57/3:ℝ)*(6/5)^2*7*(5/4)^(5/2:ℝ)*(9/4)*Real.sqrt 2 ≤ 1100 := by
  have h2 : Real.sqrt 2 ≤ (99/70:ℝ) := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
  have h5 : (5/4:ℝ)^(5/2:ℝ) ≤ 7/4 := by
    rw [show (5/2:ℝ) = (2:ℝ)+1/2 by norm_num,
      Real.rpow_add (by norm_num : (0:ℝ)<5/4), ← Real.sqrt_eq_rpow]
    have h := (Real.sqrt_le_left (show 0 ≤ (28/25:ℝ) by norm_num)).mpr
      (show (5/4:ℝ) ≤ (28/25:ℝ)^2 by norm_num)
    calc
      _ ≤ (5/4:ℝ)^(2:ℝ)*(28/25) := mul_le_mul_of_nonneg_left h (by positivity)
      _ = _ := by norm_num
  have h := mul_le_mul h5 h2 (Real.sqrt_nonneg _) (show 0 ≤ (7/4:ℝ) by norm_num)
  nlinarith only [h]

private theorem nearLog_transport_bound {α : ℝ} (χ : RingCutoff) (hp : 0 < α) (hα : α < 1/3)
    (n : ℕ) {φ : Plane → Plane} (hc : Continuous φ)
    (hd : ∀ Y ∈ upperRing α χ n, DifferentiableAt ℝ φ Y) (hinj : InjOn φ (upperRing α χ n))
    (hpos : ∀ Y ∈ upperRing α χ n, 0 < (φ Y).1)
    (hj : ∀ Y ∈ upperRing α χ n, (φ Y).1*LinearMap.det (fderiv ℝ φ Y).toLinearMap = Y.1)
    {Q δ : ℝ} (hQ : 0 ≤ Q) (hδ : 0 < δ)
    (hbound : ∀ Y ∈ upperRing α χ n, -initialVorticity α χ Y.1 Y.2/Y.1 ≤ Q)
    {x : Plane} (hz : 0 < x.2) (hl : 2*x.2 ≤ x.1) (hu : x.1 ≤ 4*x.2) :
    let S := {Y | meridionalRadius (x-φ Y) < meridionalRadius x/5}
    let f := fun Y => logDiskProfile δ (meridionalRadius (x-φ Y))
    IntegrableOn f S (ringMeasure α χ n) ∧
      (∫ Y in S, f Y ∂ringMeasure α χ n) ≤ (6/5:ℝ)*Q*meridionalRadius x*(Real.pi*δ^2/2) := by
  let A := upperRing α χ n
  let w := ringSourceDensity α χ n
  let D := {y : Plane | meridionalRadius (x-y) < meridionalRadius x/5}
  let k := fun y : Plane => logDiskProfile δ (meridionalRadius (x-y))
  let f := D.indicator k
  let M := (6/5:ℝ)*Q*meridionalRadius x
  let S := φ ⁻¹' D
  let μ := ringMeasure α χ n
  let d := fun Y => |LinearMap.det (fderiv ℝ φ Y).toLinearMap|
  have hA : MeasurableSet A := measurableSet_upperRing ..
  have hD : MeasurableSet D :=
    measurableSet_lt (continuous_meridionalRadius.comp (continuous_const.sub continuous_id)).measurable measurable_const
  have hS : MeasurableSet S := hc.measurable hD
  have hk : Measurable k :=
    measurable_const.max (measurable_const.div
      (continuous_meridionalRadius.comp (continuous_const.sub continuous_id)).measurable).log
  have hk₀ : ∀ y, 0 ≤ k y := fun _ => logDiskProfile_nonneg _ _
  have hf₀ : ∀ y, 0 ≤ f y := fun y => indicator_nonneg (fun _ _ => hk₀ _) _
  have hM : 0 ≤ M := by dsimp [M]; positivity [show 0 ≤ meridionalRadius x from norm_nonneg _]
  obtain ⟨hi,hformula⟩ := logDisk_on_plane hδ x
  have hfi : Integrable f := hi.indicator hD
  letI : (volume : Measure Plane).IsAddHaarMeasure := by rw [Measure.volume_eq_prod]; infer_instance
  have hfd (Y : Plane) (hY : Y ∈ A) : HasFDerivWithinAt φ (fderiv ℝ φ Y) A Y :=
    (hd Y hY).hasFDerivAt.hasFDerivWithinAt
  have hdi : IntegrableOn (fun Y => d Y*f (φ Y)) A volume := by
    simpa only [d,smul_eq_mul] using
      (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hA hfd hinj f).mp hfi.integrableOn
  have hdc : (∫ Y in A, d Y*f (φ Y)) ≤ Real.pi*δ^2/2 := by
    calc
      _ = ∫ y in φ '' A, f y := by
        simpa only [d,smul_eq_mul] using (integral_image_eq_integral_abs_det_fderiv_smul volume hA hfd hinj f).symm
      _ ≤ ∫ y, f y := setIntegral_le_integral hfi (.of_forall hf₀)
      _ ≤ ∫ y, k y := integral_mono hfi hi (fun y => indicator_le_self' (fun _ _ => hk₀ _) y)
      _ = _ := hformula
  have hmaj (Y : Plane) (hY : Y ∈ A) : w Y * f (φ Y) ≤ M*(d Y*f (φ Y)) := by
    by_cases hnear : φ Y ∈ D
    · have hphys := (near_potential_geometry hz hl hu hnear).2.2.1
      have hwQ : w Y ≤ Q*Y.1 := by
        change ringSourceDensity α χ n Y ≤ _
        rw [ringSourceDensity_eq_neg_initialVorticity hp hα hY]
        exact (div_le_iff₀ (show 0 < Y.1 from hY.1)).mp (hbound Y hY)
      have hdet : 0 < LinearMap.det (fderiv ℝ φ Y).toLinearMap := pos_of_mul_pos_right
        (show 0 < (φ Y).1*LinearMap.det (fderiv ℝ φ Y).toLinearMap by rw [hj Y hY]; exact hY.1) (hpos Y hY).le
      have hvol : (φ Y).1*d Y = Y.1 := by rw [show d Y = _ from abs_of_pos hdet,hj Y hY]
      calc
        _ ≤ (Q*((φ Y).1*d Y))*f (φ Y) := by rw [hvol]; exact mul_le_mul_of_nonneg_right hwQ (hf₀ _)
        _ ≤ _ := by
          have hP := mul_le_mul_of_nonneg_left hphys hQ
          have hK := mul_nonneg (abs_nonneg (LinearMap.det (fderiv ℝ φ Y).toLinearMap)) (hf₀ (φ Y))
          dsimp [M]
          nlinarith only [mul_le_mul_of_nonneg_right hP (show 0 ≤ d Y*f (φ Y) from hK)]
    · simp [f,hnear]
  have hwm := ringSourceDensity_measurable α hp.le χ n
  have hmatched : IntegrableOn (fun Y => w Y*f (φ Y)) A volume := by
    apply (hdi.const_mul M).mono' (hwm.mul (((hk.indicator hD).comp hc.measurable))).aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ := (volume : Measure Plane)) hA] with Y hY
    change ‖w Y*f (φ Y)‖ ≤ _
    rw [Real.norm_of_nonneg (mul_nonneg (ringSourceDensity_nonneg hY) (hf₀ _))]
    exact hmaj Y hY
  have hfiμ : Integrable (fun Y => f (φ Y)) μ := by
    unfold μ ringMeasure
    apply (integrable_withDensity_iff_integrable_smul' hwm.ennreal_ofReal
      (.of_forall (fun _ => ENNReal.ofReal_lt_top))).mpr
    apply hmatched.congr
    filter_upwards [ae_restrict_mem (μ := (volume : Measure Plane)) hA] with Y hY
    rw [ENNReal.toReal_ofReal (ringSourceDensity_nonneg hY),smul_eq_mul]
  have hcomp : S.indicator (fun Y => k (φ Y)) = (fun Y => f (φ Y)) := by
    funext Y
    by_cases hh : φ Y ∈ D
    · rw [indicator_of_mem (show Y ∈ S from hh), show f (φ Y) = _ from indicator_of_mem hh _]
    · rw [indicator_of_notMem (show Y ∉ S from hh), show f (φ Y) = _ from indicator_of_notMem hh _]
  change IntegrableOn (fun Y => k (φ Y)) S μ ∧ _ ≤ _
  refine ⟨(integrable_indicator_iff hS).mp (hcomp.symm ▸ hfiμ),?_⟩
  change (∫ Y in S, k (φ Y) ∂μ) ≤ _
  rw [← integral_indicator hS,hcomp,integral_ringMeasure χ hp hα n]
  have hform : (∫ Y in A, -initialVorticity α χ Y.1 Y.2 * f (φ Y)) =
      ∫ Y in A, w Y*f (φ Y) := by
    apply setIntegral_congr_fun hA
    intro Y hY
    change -initialVorticity α χ Y.1 Y.2 * f (φ Y) = ringSourceDensity α χ n Y * f (φ Y)
    rw [ringSourceDensity_eq_neg_initialVorticity hp hα hY]
  rw [hform]
  calc
    _ ≤ ∫ Y in A, M*(d Y*f (φ Y)) := setIntegral_mono_on hmatched (hdi.const_mul M) hA hmaj
    _ ≤ _ := by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hdc hM

private theorem measurable_nearGreen_at (x : Plane) : Measurable (meridionalGreen x) := by
  have hf (b : Bool) : Measurable (fun p : Plane × ℝ =>
      Real.cos p.2 * verticalPairDenominator b x p.1 p.2 ^ (-(1/2:ℝ))) := by
    cases b <;> simp [verticalPairDenominator, verticalPairHorizontal] <;> fun_prop
  have hi (b : Bool) : Measurable (fun y : Plane =>
      ∫ θ in (0:ℝ)..Real.pi, Real.cos θ * verticalPairDenominator b x y θ ^ (-(1/2:ℝ))) := by
    simp_rw [intervalIntegral.integral_of_le Real.pi_pos.le]
    exact ((hf b).stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (Ioc (0:ℝ) Real.pi))).measurable
  exact ((measurable_const.mul measurable_fst).div_const _).mul ((hi false).sub (hi true))

private theorem scaled_tail_factor {b : ℝ} (hb : 0 < b) :
    b^2 * ((4/5:ℝ)*b)^(-(5/2:ℝ)) = (5/4:ℝ)^(5/2:ℝ)*b^(-(1/2:ℝ)) := by
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4/5) hb.le,
    Real.rpow_neg (by norm_num : (0:ℝ) ≤ 4/5), ← Real.inv_rpow (by norm_num : (0:ℝ) ≤ 4/5)]
  norm_num
  rw [mul_left_comm]
  have h : b^2*b^(-(5/2:ℝ)) = b^(-(1/2:ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hb]
    norm_num
  rw [h]

/-- The Green integral over the near labels, with the exact local logarithmic coefficient. -/
theorem ring_near_potential_le {α : ℝ} (χ : RingCutoff) (hp : 0 < α) (hα : α < 1/3) (n : ℕ)
    {φ : Plane → Plane} (hc : Continuous φ)
    (hd : ∀ Y ∈ upperRing α χ n, DifferentiableAt ℝ φ Y)
    (hpos : ∀ Y ∈ upperRing α χ n, 0 < (φ Y).1 ∧ 0 < (φ Y).2)
    (hj : ∀ Y ∈ upperRing α χ n, (φ Y).1*LinearMap.det (fderiv ℝ φ Y).toLinearMap = Y.1)
    {c Q ζ : ℝ} (hc₀ : 0 < c) (hQ : 0 ≤ Q) (hζ : 0 < ζ)
    (hsep : ∀ Y ∈ upperRing α χ n, ∀ Y' ∈ upperRing α χ n, c*‖Y-Y'‖ ≤ ‖φ Y-φ Y'‖)
    (hbound : ∀ Y ∈ upperRing α χ n, -initialVorticity α χ Y.1 Y.2/Y.1 ≤ Q)
    {x : Plane} (hz : 0 < x.2) (hl : 2*x.2 ≤ x.1) (hu : x.1 ≤ 4*x.2)
    (hcut : ζ/2 ≤ meridionalRadius x) :
    let μ := ringMeasure α χ n
    let b := meridionalRadius x
    let S := {Y | meridionalRadius (x-φ Y) < b/5}
    IntegrableOn (fun Y => meridionalGreen x (φ Y)) S μ ∧
      b⁻¹ * (∫ Y in S, meridionalGreen x (φ Y) ∂μ) ≤
        Real.pi/40*Q*ζ^3 + 1100*ζ^(-(1/2:ℝ)) *
          Real.sqrt (2*Real.pi*(∫ Y, ∫ Y', meridionalGreen (φ Y) (φ Y') ∂μ ∂μ)) := by
  let μ := ringMeasure α χ n
  letI := ringMeasure_isFiniteMeasure α χ n hp hα
  let A := upperRing α χ n
  let b := meridionalRadius x
  let S := {Y | meridionalRadius (x-φ Y) < b/5}
  let η := 2*b/ζ
  let δ := b*η^(-(3/2:ℝ))
  let L := 1+Real.log 3+(3/2:ℝ)*Real.log η
  let ρ := (4/5:ℝ)*b
  let T := {Y | ρ ≤ meridionalRadius (φ Y)}
  let C := Real.sqrt (2*Real.pi*(∫ Y, ∫ Y', meridionalGreen (φ Y) (φ Y') ∂μ ∂μ))
  let k := fun Y => logDiskProfile δ (meridionalRadius (x-φ Y))
  let g := fun Y => meridionalGreen x (φ Y)/b
  let w := fun Y => halfAxialKernel (φ Y)
  have hb : 0 < b := (by positivity : 0 < ζ/2).trans_le hcut
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hη : 1 ≤ η := (le_div_iff₀ hζ).mpr (by linarith only [hcut])
  have hL : 0 ≤ L := by
    have h1 := Real.log_nonneg hη
    have h3 := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 3)
    dsimp [L]
    positivity
  have hr : 0 < x.1 := by linarith
  have hS : MeasurableSet S := measurableSet_lt
    (continuous_meridionalRadius.comp (continuous_const.sub hc)).measurable measurable_const
  have hT : MeasurableSet T := measurableSet_le measurable_const (continuous_meridionalRadius.comp hc).measurable
  have hμ := ringMeasure_ae_mem_upperRing α χ n
  have hinj : InjOn φ A := by
    intro Y hY Z hZ he
    have hs := hsep Y hY Z hZ
    rw [he,sub_self,norm_zero] at hs
    exact sub_eq_zero.mp (norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right hs hc₀))
  have hne : ∀ᵐ Y ∂μ, φ Y ≠ x := by
    by_cases he : ∃ Z ∈ A, φ Z = x
    · obtain ⟨Z,hZ,hx⟩ := he
      obtain ⟨D,hD⟩ := ringMeasure_le_smul_volume χ n hp hα
      have hs : (volume : Measure Plane) {Z} = 0 := by
        rw [show ({Z} : Set Plane) = {Z.1} ×ˢ {Z.2} by ext y; simp [Prod.ext_iff],
          Measure.volume_eq_prod, Measure.prod_prod]
        simp
      have hzero : μ {Z} = 0 := le_antisymm ((hD {Z}).trans_eq (by rw [Measure.smul_apply,hs,smul_zero])) bot_le
      have ha : ∀ᵐ Y ∂μ, Y ≠ Z := ae_iff.mpr (by simpa using hzero)
      filter_upwards [hμ,ha] with Y hY hYZ
      exact fun he => hYZ (hinj hY hZ (he.trans hx.symm))
    · exact hμ.mono fun Y hY hEq => he ⟨Y,hY,hEq⟩
  have hwi : Integrable w μ := by
    simpa only [w, halfAxialKernel_eq_axialKernel,div_eq_mul_inv] using
      (transportedRing_label_kernel_integrable χ hp hα n hc.continuousOn
        (fun Y hY => (hpos Y hY).2)).mul_const ((2:ℝ)⁻¹)
  obtain ⟨hδ,hδeq,hSplit,hLscale⟩ := near_δ_parameters hζ hb η rfl
  have hk : IntegrableOn k S μ ∧ (∫ Y in S, k Y ∂μ) ≤ (6/5:ℝ)*Q*b*(Real.pi*δ^2/2) :=
    nearLog_transport_bound χ hp hα n hc hd hinj (fun Y hY => (hpos Y hY).1) hj hQ hδ hbound hz hl hu
  have hPoint : ∀ᵐ Y ∂μ.restrict S, 0 ≤ g Y ∧ g Y ≤ (1/3:ℝ)*(L + k Y) := by
    filter_upwards [hμ.filter_mono (ae_mono Measure.restrict_le_self), hne.filter_mono (ae_mono Measure.restrict_le_self),
      ae_restrict_mem hS] with Y hY hyx hnear
    have h := hpos Y hY
    have hyne : x ≠ φ Y := hyx.symm
    have hdist : 0 < meridionalRadius (x-φ Y) := meridionalRadius_pos (sub_ne_zero.mpr hyne)
    exact ⟨div_nonneg (meridionalGreen_pos hr hz h.1 h.2 hyne).le hb.le,
      (green_near_log_bound hr hz h.1 h.2 hl hyne hnear).trans
        (mul_le_mul_of_nonneg_left (hSplit _ hdist) (by norm_num))⟩
  have hgI : IntegrableOn g S μ := by
    apply ((integrable_const L).add hk.1 |>.const_mul (1/3:ℝ)).mono'
      (((measurable_nearGreen_at x).comp hc.measurable).div_const b).aestronglyMeasurable
    filter_upwards [hPoint] with Y hY
    change ‖g Y‖ ≤ (1/3:ℝ)*(L+k Y)
    simpa only [Real.norm_eq_abs,abs_of_nonneg hY.1] using hY.2
  have hInt := integral_mono_ae hgI ((integrable_const L).add hk.1 |>.const_mul (1/3:ℝ))
    (hPoint.mono fun _ h => h.2)
  rw [integral_const_mul] at hInt
  change (∫ Y in S, g Y ∂μ) ≤ (1/3:ℝ)*(∫ Y in S, L+k Y ∂μ) at hInt
  rw [integral_add (integrable_const L) hk.1] at hInt
  have hmass : (∫ Y in S, (1:ℝ) ∂μ) ≤ 57*((6/5:ℝ)*b)^2*(∫ Y in T, w Y ∂μ) := by
    rw [← integral_indicator hS, ← integral_indicator hT, ← integral_const_mul]
    refine integral_mono_ae ((integrable_const (1:ℝ)).indicator hS)
      ((hwi.indicator hT).const_mul _) ?_
    filter_upwards [hμ] with Y hY
    have hw : 0 ≤ w Y := by
      change 0 ≤ (3/2:ℝ)*(φ Y).1^2*(φ Y).2/(meridionalRadius (φ Y))^5
      exact div_nonneg (mul_nonneg (by positivity) (hpos Y hY).2.le)
        (pow_nonneg (norm_nonneg _) _)
    by_cases hnear : Y ∈ S
    · have hn := near_potential_geometry hz hl hu hnear
      rw [indicator_of_mem hnear, indicator_of_mem (show Y ∈ T from hn.1)]
      exact hn.2.2.2
    · rw [indicator_of_notMem hnear]
      exact mul_nonneg (by positivity) (indicator_nonneg (fun _ _ => hw) Y)
  have htail := ring_tail_strain_le χ hp hα n hc hc₀ hpos hsep hρ
  have hJ : (1/3:ℝ)*(∫ Y in S, k Y ∂μ) ≤ Real.pi/40*Q*ζ^3 := by
    refine (mul_le_mul_of_nonneg_left hk.2 (by norm_num)).trans_eq ?_
    calc
      _ = Real.pi/5*Q*(b*δ^2) := by ring
      _ = _ := by rw [hδeq]; ring
  have hML : (1/3:ℝ)*(∫ Y in S, L ∂μ) ≤ 1100*ζ^(-(1/2:ℝ))*C := by
    rw [show (∫ Y in S, L ∂μ) = L*(∫ Y in S, (1:ℝ) ∂μ) by rw [← integral_const_mul]; simp]
    have h1 := mul_le_mul_of_nonneg_left hmass hL
    have h2 := mul_le_mul_of_nonneg_left htail (show 0 ≤ 57*((6/5:ℝ)*b)^2 by positivity)
    have h3 := mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 hL))
      (show 0 ≤ (1/3:ℝ) by norm_num)
    calc
      _ ≤ (1/3:ℝ)*(L*(57*((6/5:ℝ)*b)^2*(7*ρ^(-(5/2:ℝ))*C))) := h3
      _ = ((57/3:ℝ)*(6/5)^2*7*(5/4)^(5/2:ℝ))*(b^(-(1/2:ℝ))*L)*C := by
        have h := scaled_tail_factor hb
        change b^2*ρ^(-(5/2:ℝ)) = _ at h
        linear_combination ((57/3:ℝ)*(6/5)^2*7*L*C)*h
      _ ≤ ((57/3:ℝ)*(6/5)^2*7*(5/4)^(5/2:ℝ))*((9/4:ℝ)*Real.sqrt 2*ζ^(-(1/2:ℝ)))*C :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLscale (by positivity)) (Real.sqrt_nonneg _)
      _ = ((57/3:ℝ)*(6/5)^2*7*(5/4)^(5/2:ℝ)*(9/4)*Real.sqrt 2)*ζ^(-(1/2:ℝ))*C := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right near_tail_coefficient
        (by positivity)) (Real.sqrt_nonneg _)
  have hg' : IntegrableOn (fun Y => meridionalGreen x (φ Y)) S μ := by
    have he (Y : Plane) : meridionalGreen x (φ Y) = b*g Y := by
      dsimp [g]; field_simp [hb.ne']
    simpa only [← he] using hgI.const_mul b
  refine ⟨hg',?_⟩
  change b⁻¹*(∫ Y in S, meridionalGreen x (φ Y) ∂μ) ≤ _ + _ * C
  rw [show b⁻¹*(∫ Y in S, meridionalGreen x (φ Y) ∂μ) = ∫ Y in S, g Y ∂μ by
    rw [show (∫ Y in S, g Y ∂μ) = _ from integral_div _ _]; ring]
  calc
    _ ≤ (1/3:ℝ)*((∫ Y in S, L ∂μ)+(∫ Y in S, k Y ∂μ)) := hInt
    _ ≤ _ := by rw [mul_add, add_comm]; exact add_le_add hJ hML

/-- The near potential of the actual no-swirl Euler trajectories. -/
theorem euler_ring_near_potential_le {α B s ζ Q : ℝ} (χ : RingCutoff) (hp : 0 < α)
    (hα : α < 1/3) (n : ℕ) {I : Set ℝ} {u₀ : Space → Space} {u : Space → ℝ → Space}
    {p : Space → ℝ → ℝ} {φ : Plane → ℝ → Plane} (he : ClassicalEulerOn α I u₀ u p)
    (hn : NoSwirlOn I u) (hf : IsMeridionalFlowOn I u φ) (hI : Icc 0 B ⊆ I) (hs : s ∈ Icc 0 B)
    (hplane : ∀ t ∈ Icc 0 B, ∀ r : ℝ, u (meridionalEmbedding (r,0)) t 2 = 0)
    (hQ : 0 ≤ Q) (hbound : ∀ Y ∈ upperRing α χ n, -initialVorticity α χ Y.1 Y.2/Y.1 ≤ Q)
    {x : Plane} (hz : 0 < x.2) (hl : 2*x.2 ≤ x.1) (hu : x.1 ≤ 4*x.2)
    (hζ : 0 < ζ) (hcut : ζ/2 ≤ meridionalRadius x) :
    let μ := ringMeasure α χ n
    let b := meridionalRadius x
    let S := {Y | meridionalRadius (x-φ Y s) < b/5}
    IntegrableOn (fun Y => meridionalGreen x (φ Y s)) S μ ∧
      b⁻¹ * (∫ Y in S, meridionalGreen x (φ Y s) ∂μ) ≤
        Real.pi/40*Q*ζ^3 + 1100*ζ^(-(1/2:ℝ)) *
          Real.sqrt (2*Real.pi*(∫ Y, ∫ Y', meridionalGreen (φ Y s) (φ Y' s) ∂μ ∂μ)) := by
  obtain ⟨c,hc,hsep⟩ := meridionalFlow_uniform_separation he hf hI
  have hd := hf.2.1 s (hI hs)
  exact ring_near_potential_le χ hp hα n hd.continuous (fun y _ => hd.differentiable one_ne_zero y)
    (fun _ hY => meridionalFlow_positive_quadrant he hn hf hI hplane hs hY.1 hY.2.1)
    (fun y _ => euler_meridional_volume he hn hf hI y hs) hc hQ hζ
    (fun Y _ Y' _ => hsep s hs Y Y') hbound hz hl hu hcut

/-- The near estimate with the supremum of the initial specific vorticity of the ring. -/
theorem euler_ring_near_potential_specific_sup_le {α B s ζ : ℝ} (χ : RingCutoff) (hp : 0 < α)
    (hα : α < 1/3) (n : ℕ) {I : Set ℝ} {u₀ : Space → Space} {u : Space → ℝ → Space}
    {p : Space → ℝ → ℝ} {φ : Plane → ℝ → Plane} (he : ClassicalEulerOn α I u₀ u p)
    (hn : NoSwirlOn I u) (hf : IsMeridionalFlowOn I u φ) (hI : Icc 0 B ⊆ I) (hs : s ∈ Icc 0 B)
    (hplane : ∀ t ∈ Icc 0 B, ∀ r : ℝ, u (meridionalEmbedding (r,0)) t 2 = 0)
    {x : Plane} (hz : 0 < x.2) (hl : 2*x.2 ≤ x.1) (hu : x.1 ≤ 4*x.2)
    (hζ : 0 < ζ) (hcut : ζ/2 ≤ meridionalRadius x) :
    let μ := ringMeasure α χ n
    let Q := sSup ((fun Y : Plane => -initialVorticity α χ Y.1 Y.2/Y.1) '' upperRing α χ n)
    let b := meridionalRadius x
    let S := {Y | meridionalRadius (x-φ Y s) < b/5}
    IntegrableOn (fun Y => meridionalGreen x (φ Y s)) S μ ∧
      b⁻¹ * (∫ Y in S, meridionalGreen x (φ Y s) ∂μ) ≤
        Real.pi/40*Q*ζ^3 + 1100*ζ^(-(1/2:ℝ)) *
          Real.sqrt (2*Real.pi*(∫ Y, ∫ Y', meridionalGreen (φ Y s) (φ Y' s) ∂μ ∂μ)) := by
  let v := fun Y : Plane => -initialVorticity α χ Y.1 Y.2/Y.1
  let A := upperRing α χ n
  let Q := sSup (v '' A)
  have hb : BddAbove (v '' A) := by
    refine ⟨initialR α n^(α-1), forall_mem_image.mpr fun Y hY => ?_⟩
    have h : 0 < Y.1 := hY.1
    exact (div_le_iff₀ h).mpr ((ringSourceDensity_eq_neg_initialVorticity hp hα hY) ▸
      ringSourceDensity_le_specific χ hp hα hY)
  have hbound (Y : Plane) (hY : Y ∈ A) : v Y ≤ Q := le_csSup hb (mem_image_of_mem v hY)
  have hQ : 0 ≤ Q := by
    by_cases hA : A.Nonempty
    · obtain ⟨Y,hY⟩ := hA
      have hr : 0 < Y.1 := hY.1
      have hn : 0 ≤ v Y := by
        dsimp only [v]
        rw [← ringSourceDensity_eq_neg_initialVorticity hp hα hY]
        exact div_nonneg (ringSourceDensity_nonneg hY) hr.le
      exact hn.trans (hbound Y hY)
    · simp [Q, not_nonempty_iff_eq_empty.mp hA, Real.sSup_empty]
  exact euler_ring_near_potential_le χ hp hα n he hn hf hI hs hplane hQ hbound hz hl hu hζ hcut

end
end EulerBlowup
