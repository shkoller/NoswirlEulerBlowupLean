import EulerBlowup.AngularInverseSquare
import EulerBlowup.GreenNearPotential
import EulerBlowup.VerticalBiotSavart
import EulerBlowup.InteriorComponents
import EulerBlowup.VelocitySeries

/-! The velocity induced by one pair of reflected vortex rings, in terms of its
specific vorticity, its meridional vorticity integral, and the observation radius. -/
namespace EulerBlowup
open Set Filter Real MeasureTheory
noncomputable section
local notation "Plane" => ℝ × ℝ
local notation "Upper" => SProd.sprod (Ioi (0:ℝ)) (Ioi (0:ℝ))

def diskKernel (ρ : ℝ) (r : ℝ) := if r<ρ then r⁻¹ else 0

theorem diskKernel_plane {ρ : ℝ} (hρ : 0<ρ) (x : Plane) :
    Integrable (fun y : Plane => diskKernel ρ (meridionalRadius (x-y))) ∧
    (∫ y : Plane, diskKernel ρ (meridionalRadius (x-y))) = 2*π*ρ := by
  let E := EuclideanSpace ℝ (Fin 2)
  have hp (r : ℝ) (hr : r∈Ioi (0:ℝ)) :
      r*diskKernel ρ r = (Ioo 0 ρ).indicator (fun _ => (1:ℝ)) r := by
    by_cases h : r<ρ
    · simp [diskKernel,h,indicator_of_mem (show r∈Ioo 0 ρ from ⟨hr,h⟩),(show 0<r from hr).ne']
    · simp [diskKernel,h,Set.indicator]
  have hi : IntegrableOn (fun r : ℝ => r*diskKernel ρ r) (Ioi (0:ℝ)) := by
    apply ((integrableOn_const (C := (1:ℝ)) (measure_Ioo_lt_top (μ:=volume) (a:=(0:ℝ)) (b:=ρ)).ne).integrable_indicator measurableSet_Ioo).integrableOn.congr_fun _ measurableSet_Ioi
    exact fun r hr => (hp r hr).symm
  have hrad : (∫ r in Ioi (0:ℝ), r*diskKernel ρ r) = ρ := by
    rw [setIntegral_congr_fun measurableSet_Ioi hp,integral_indicator measurableSet_Ioo,Measure.restrict_restrict measurableSet_Ioo,
      inter_eq_left.mpr (show Ioo 0 ρ ⊆ Ioi 0 from fun _ h => h.1),setIntegral_const]
    simp [Measure.real,ENNReal.toReal_ofReal hρ.le]
  have hE : Integrable (fun y : E => diskKernel ρ ‖y‖) := by
    apply (integrable_fun_norm_addHaar (volume : Measure E)).mpr
    simpa only [E,finrank_euclideanSpace_fin,Nat.reduceSub,pow_one,smul_eq_mul] using hi
  have hP : Integrable (fun y : Plane => diskKernel ρ (meridionalRadius y)) :=
    (measurePreserving_toEuclideanPlane.integrable_comp_emb toEuclideanPlane.measurableEmbedding).mpr hE
  letI : (volume : Measure Plane).IsAddHaarMeasure := by rw [Measure.volume_eq_prod];infer_instance
  refine ⟨(integrable_comp_sub_left _ x).mpr hP,?_⟩
  rw [integral_sub_left_eq_self (fun y : Plane => diskKernel ρ (meridionalRadius y)) volume x]
  calc _ = ∫ y : E, diskKernel ρ ‖y‖ :=
         measurePreserving_toEuclideanPlane.integral_comp toEuclideanPlane.measurableEmbedding (fun y => diskKernel ρ ‖y‖)
       _ = _ := by
         dsimp only [E]
         rw [integral_fun_norm_addHaar,finrank_euclideanSpace_fin]
         simp only [Nat.reduceSub,pow_one,smul_eq_mul,nsmul_eq_mul,Measure.real,EuclideanSpace.volume_ball_fin_two,
           ENNReal.ofReal_one,one_pow,one_mul,ENNReal.toReal_ofReal Real.pi_pos.le,hrad]
         ring

private theorem cylindrical_source_coordinates (y : Plane) (hr : 0<y.1) (θ : ℝ) :
    cylindricalRadius (cylindricalPoint y θ) = y.1 ∧ cylindricalPoint y θ 2 = y.2 := by
  constructor
  · simp [cylindricalRadius,cylindricalPoint]
    rw [show (y.1*cos θ)^2+(y.1*sin θ)^2=y.1^2 by linear_combination y.1^2*sin_sq_add_cos_sq θ, sqrt_sq hr.le]
  · simp [cylindricalPoint,PiLp.add_apply,PiLp.smul_apply]

private theorem distance_squared_angle (x y : Plane) (θ : ℝ) :
    ‖meridionalEmbedding x - cylindricalPoint y θ‖^2 =
      meridionalRadius (x-y)^2 + 2*(x.1*y.1)*(1-cos θ) := by
  simp [meridionalEmbedding_coords,cylindricalPoint,meridionalRadius_sq,EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_three,PiLp.sub_apply]
  linear_combination y.1^2 * sin_sq_add_cos_sq θ

/-- Absolute Biot–Savart contribution integrated in the source angle. The
diagonal is excluded before integrating in the meridional variables. -/
theorem biot_norm_angular_bound {q : ℝ → ℝ → ℝ} (ho : ∀ r z, q r (-z) = -q r z)
    (x y : Plane) (hx : 0≤x.1) (hy : 0<y.1) (hne : x ≠ y) :
    (∫ θ in (0:ℝ)..2*π, y.1*‖biotIntegrand (azimuthalVorticity q) (meridionalEmbedding x) (cylindricalPoint y θ)‖) ≤
      2*π*|q y.1 (|y.2|)| / meridionalRadius (x-y) := by
  let d := meridionalRadius (x-y)
  have hd : 0<d := meridionalRadius_pos (sub_ne_zero.mpr hne)
  let A := fun θ => y.1*‖biotIntegrand (azimuthalVorticity q) (meridionalEmbedding x) (cylindricalPoint y θ)‖
  let K := fun θ => (d^2+2*(x.1*y.1)*(1-cos θ))⁻¹
  have hK (θ : ℝ) : 0<d^2+2*(x.1*y.1)*(1-cos θ) := add_pos_of_pos_of_nonneg (sq_pos_of_pos hd)
    (mul_nonneg (by positivity) (sub_nonneg.mpr (cos_le_one _)))
  have hKc : Continuous K := ((continuous_const.add (continuous_const.mul (continuous_const.sub continuous_cos))).inv₀ (fun θ => (hK θ).ne'))
  have h (θ : ℝ) : A θ ≤ (y.1*|q y.1 (|y.2|)|)*K θ := by
    have H := biotIntegrand_norm_le (azimuthalVorticity q) (meridionalEmbedding x) (cylindricalPoint y θ)
    rw [azimuthalVorticity_norm_reflected ho,(cylindrical_source_coordinates y hy θ).1,if_pos hy,
      (cylindrical_source_coordinates y hy θ).2,distance_squared_angle] at H
    exact (mul_le_mul_of_nonneg_left H hy.le).trans_eq (by dsimp [K,d];ring)
  by_cases hi : IntervalIntegrable A volume 0 (2*π)
  · have H := intervalIntegral.integral_mono_on (by positivity : 0≤2*π) hi
      ((continuous_const.mul hKc).intervalIntegrable ..) (fun θ _ => h θ)
    change (∫ θ in (0:ℝ)..2*π, A θ) ≤ ∫ θ in (0:ℝ)..2*π, (y.1*|q y.1 (|y.2|)|)*K θ at H
    rw [intervalIntegral.integral_const_mul (y.1*|q y.1 (|y.2|)|)] at H
    change _ ≤ _*(∫ θ in (0:ℝ)..2*π, (d^2+2*(x.1*y.1)*(1-cos θ))⁻¹) at H
    rw [integral_inverse_square_angle hd (mul_nonneg hx hy.le)] at H
    apply H.trans
    have hsq : y.1 ≤ sqrt (d^2+4*(x.1*y.1)) := by
      apply le_sqrt_of_sq_le
      dsimp [d];rw [meridionalRadius_sq];dsimp
      nlinarith [sq_nonneg x.1,sq_nonneg (x.2-y.2),mul_nonneg hx hy.le]
    have hs := hy.trans_le hsq
    apply (le_div_iff₀ hd).mpr
    rw [div_eq_mul_inv, mul_inv_rev]
    have heq : y.1 * |q y.1 (|y.2|)| * (2*π*((sqrt (d^2+4*(x.1*y.1)))⁻¹*d⁻¹))*d =
        (2*π*|q y.1 (|y.2|)|)*(y.1/sqrt (d^2+4*(x.1*y.1))) := by field_simp
    rw [heq]
    exact mul_le_of_le_one_right (by positivity) ((div_le_one hs).mpr hsq)
  · change (∫ θ in (0:ℝ)..2*π, A θ) ≤ _
    rw [intervalIntegral.integral_undef hi]
    positivity
/-- Splitting at planar distance ρ gives a local term proportional to ρ(r+ρ)
and a far term controlled by the vorticity integral on the upper meridional image. -/
theorem reflectedCutVelocity_mass_estimate {q : ℝ → ℝ → ℝ}
    (hc : Continuous (azimuthalVorticity q)) (hs : HasCompactSupport (azimuthalVorticity q))
    (ho : ∀ r z, q r (-z) = -q r z) {B : Set Plane} (hB : IsCompact B) (hBU : B ⊆ Upper)
    {Q ρ : ℝ} (hQ : 0≤Q) (hρ : 0<ρ) (hamp : ∀ y∈B, |q y.1 y.2| ≤ Q*y.1)
    (x : Plane) (hx : 0≤x.1) (hz : 0≤x.2) :
    ‖reflectedCutVelocity q B (meridionalEmbedding x)‖ ≤
      2*π*Q*(x.1+ρ)*ρ + (∫ y in B, |q y.1 y.2|)/ρ := by
  classical
  let S := reflectedCylindricalRing B
  let X := meridionalEmbedding x
  let F := S.indicator (fun y => ‖biotIntegrand (azimuthalVorticity q) X y‖)
  let g := fun y : Plane => ∫ θ in (0:ℝ)..2*π, y.1*F (cylindricalPoint y θ)
  let mass := B.indicator (fun y : Plane => ‖azimuthalVorticity q (meridionalEmbedding y)‖)
  let K := fun y : Plane => diskKernel ρ (meridionalRadius (x-y))
  have hS : MeasurableSet S := (isCompact_reflectedCylindricalRing hB).measurableSet
  have hFi : Integrable F := (integrable_indicator_iff hS).mpr (biotIntegrand_integrable hc hs X).norm.integrableOn
  have hFm : Measurable F := (((biotIntegrand_measurable hc).comp (measurable_const.prodMk measurable_id)).norm).indicator hS
  have hg := integrable_cylindrical_angular_mean hFm hFi
  have hfold := (integral_cylindrical_coordinates hFi).trans (integral_fold_meridional_height hg)
  have hK := diskKernel_plane hρ x
  have hK₀ (y : Plane) : 0 ≤ K y := by dsimp [K,diskKernel];split <;> positivity [show 0≤meridionalRadius (x-y) from norm_nonneg _]
  have hmass : Integrable mass := ((hc.comp meridionalEmbedding.continuous).norm.continuousOn.integrableOn_compact hB).integrable_indicator hB.measurableSet
  have mass_eq (y : Plane) (hy : y∈Upper) : mass y = B.indicator (fun z : Plane => |q z.1 z.2|) y := by
    by_cases h : y∈B
    · simp only [mass,indicator_of_mem h,azimuthalVorticity_norm_reflected ho]
      have H := cylindrical_source_coordinates y hy.1 0
      rw [cylindricalPoint_zero] at H
      rw [H.1,H.2,if_pos (show 0<y.1 from hy.1),abs_of_pos (show 0<y.2 from hy.2)]
    · simp [mass,h]
  have hmass₀ (y : Plane) : 0 ≤ mass y := indicator_nonneg (fun _ _ => norm_nonneg _) _
  have hU : MeasurableSet Upper := measurableSet_Ioi.prod measurableSet_Ioi
  have M := hK.1.const_mul (Q*(x.1+ρ)) |>.add (hmass.div_const ρ)
  let T := fun y : Plane => 4*π*(Q*(x.1+ρ)*K y + mass y/ρ)
  have hiT : Integrable T := M.const_mul _
  have hT₀ (y : Plane) : 0≤T y := by dsimp only [T];positivity [hK₀ y,hmass₀ y]
  have hangle (y : Plane) (hy : 0<y.1) (hn : x≠y) (hB' : (y.1,|y.2|)∈B) :
      g y ≤ 2*π*|q y.1 (|y.2|)| / meridionalRadius (x-y) := by
    have hg' : g y = ∫ θ in (0:ℝ)..2*π, y.1*‖biotIntegrand (azimuthalVorticity q) X (cylindricalPoint y θ)‖ := by
      apply intervalIntegral.integral_congr
      intro θ _
      dsimp only [F]
      have H := cylindrical_source_coordinates y hy θ
      rw [indicator_of_mem (show cylindricalPoint y θ ∈ S from by
        change (cylindricalRadius _,|cylindricalPoint y θ 2|)∈B; rwa [H.1,H.2])]
    rw [hg'];exact biot_norm_angular_bound ho x y hx hy hn
  have hzero (y : Plane) (hy : 0<y.1) (hn : (y.1,|y.2|)∉B) : g y = 0 := by
    rw [←intervalIntegral.integral_zero (a:=(0:ℝ)) (b:=2*π) (μ:=volume) (E:=ℝ)]
    apply intervalIntegral.integral_congr
    intro θ _
    have H := cylindrical_source_coordinates y hy θ
    have h : cylindricalPoint y θ ∉ S := by change (cylindricalRadius _,|cylindricalPoint y θ 2|)∉B; rwa [H.1,H.2]
    simp [F,h]
  have hmaj (y : Plane) (hy : y∈Upper) (hne : x≠y) : g y + g (y.1,-y.2) ≤ T y := by
    have hry : 0<y.1 := hy.1
    have hzy : 0<y.2 := hy.2
    let d := meridionalRadius (x-y)
    let y' : Plane := (y.1,-y.2)
    have hd : 0<d := meridionalRadius_pos (sub_ne_zero.mpr hne)
    have hdz : d ≤ meridionalRadius (x-y') := by
      apply (sq_le_sq₀ hd.le (norm_nonneg _)).mp
      change meridionalRadius (x-y)^2 ≤ meridionalRadius (x-y')^2
      simp only [meridionalRadius_sq,Prod.fst_sub,Prod.snd_sub,y']
      nlinarith [mul_nonneg hz hzy.le]
    have hn' : x≠y' := fun h => by have e := congrArg Prod.snd h;change x.2 = -y.2 at e;linarith [hzy]
    by_cases hyB : y∈B
    · have hb' : (y.1,|y.2|)∈B := by simpa [abs_of_pos hzy] using hyB
      have hb'' : (y'.1,|y'.2|)∈B := by simpa [y',abs_of_pos hzy] using hyB
      have h₁ := hangle y hry hne hb'
      have h₂ := hangle y' hry hn' hb''
      simp only [y',abs_neg,abs_of_pos hzy] at h₁ h₂
      have h₂' := h₂.trans (div_le_div_of_nonneg_left (by positivity) hd hdz)
      have pair : g y+g y' ≤ 4*π*(|q y.1 y.2|/d) := (add_le_add h₁ h₂').trans_eq (by ring)
      apply pair.trans (mul_le_mul_of_nonneg_left _ (by positivity))
      rw [mass_eq y hy,indicator_of_mem hyB]
      by_cases h : d<ρ
      · have hdr : |x.1-y.1| ≤ d := by
          apply (sq_le_sq₀ (abs_nonneg _) hd.le).mp
          rw [sq_abs,meridionalRadius_sq]; dsimp;linarith [sq_nonneg (x.2-y.2)]
        have hrad : y.1 ≤ x.1+ρ := by linarith [(abs_le.mp hdr).1]
        have hm := (hamp y hyB).trans (mul_le_mul_of_nonneg_left hrad hQ)
        change _ ≤ Q*(x.1+ρ)*(if d<ρ then d⁻¹ else 0)+_
        rw [if_pos h,div_eq_mul_inv]
        exact (mul_le_mul_of_nonneg_right hm (inv_nonneg.mpr hd.le)).trans (le_add_of_nonneg_right (by positivity))
      · change _ ≤ Q*(x.1+ρ)*(if d<ρ then d⁻¹ else 0)+_
        simpa only [if_neg h,mul_zero,zero_add] using div_le_div_of_nonneg_left (abs_nonneg _) hρ (le_of_not_gt h)
    · have h₁ := hzero y hry (by simpa [abs_of_pos hzy] using hyB)
      have h₂ := hzero (y.1,-y.2) hry (by simpa [abs_of_pos hzy] using hyB)
      simpa only [h₁,h₂,zero_add] using hT₀ y
  have hfold_le : (∫ y in Upper, g y + g (y.1,-y.2)) ≤ ∫ y : Plane, T y := by
    by_cases hi : IntegrableOn (fun y : Plane => g y+g (y.1,-y.2)) Upper
    · have ae := (volume.ae_ne x).filter_mono (ae_mono (Measure.restrict_le_self (s:=Upper)))
      apply (integral_mono_ae hi hiT.integrableOn _).trans (setIntegral_le_integral hiT (ae_of_all _ hT₀))
      filter_upwards [ae_restrict_mem hU,ae] with y hy hne
      exact hmaj y hy hne.symm
    · rw [integral_undef hi];exact integral_nonneg hT₀
  have hmEq : (∫ y : Plane, mass y) = ∫ y in B, |q y.1 y.2| := by
    change (∫ y : Plane, B.indicator _ y) = _
    rw [integral_indicator hB.measurableSet]
    apply setIntegral_congr_fun hB.measurableSet
    intro y hy
    have h := mass_eq y (hBU hy)
    simpa [mass,hy] using h
  have hnorm := norm_integral_le_integral_norm (μ := volume.restrict S) (biotIntegrand (azimuthalVorticity q) X)
  rw [←integral_indicator hS (f := fun y => ‖biotIntegrand (azimuthalVorticity q) X y‖)] at hnorm
  change ‖∫ y in S, biotIntegrand (azimuthalVorticity q) X y‖ ≤ ∫ y, F y at hnorm
  change ‖(4*π)⁻¹ • ∫ y in S, biotIntegrand (azimuthalVorticity q) X y‖ ≤ _
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),←div_eq_inv_mul]
  apply (div_le_iff₀ (by positivity : 0<4*π)).mpr
  apply (hnorm.trans (hfold.le.trans hfold_le)).trans_eq
  dsimp only [T]
  rw [integral_const_mul,integral_add (hK.1.const_mul _) (hmass.div_const _),integral_const_mul,integral_div,hmEq]
  change 4*π*(Q*(x.1+ρ)*(∫ y, diskKernel ρ (meridionalRadius (x-y)))+_) = _
  rw [hK.2];ring

/-- Reflecting the observation point preserves the velocity norm for a pair of
reflected source sets. The field is odd in the axial component. -/
theorem reflectedCutVelocity_axial_reflection {q : ℝ → ℝ → ℝ}
    (hc : Continuous (azimuthalVorticity q)) (hs : HasCompactSupport (azimuthalVorticity q))
    (ho : ∀ r z, q r (-z) = -q r z) {B : Set Plane} (hB : IsCompact B) (x : Space) :
    reflectedCutVelocity q B (reflectAxial x) = axialReflectionEquiv (reflectedCutVelocity q B x) := by
  classical
  let S := reflectedCylindricalRing B
  let F := fun x : Space => S.indicator (biotIntegrand (azimuthalVorticity q) x)
  have hS := (isCompact_reflectedCylindricalRing hB).measurableSet
  have hi : Integrable (F x) := ((biotIntegrand_integrable hc hs x).integrableOn).integrable_indicator hS
  have he (y : Space) : F (reflectAxial x) (axialReflectionEquiv y) = axialReflectionEquiv (F x y) := by
    have hm : axialReflectionEquiv y ∈ S ↔ y∈S := by
      change (cylindricalRadius (reflectAxial y),|reflectAxial y 2|)∈B ↔ _
      simp [S,reflectedCylindricalRing]
    by_cases hy : y∈S
    · simp only [F,indicator_of_mem hy,indicator_of_mem (hm.mpr hy)]
      simp only [biotIntegrand,map_smul]
      change _ • cartesianCross (azimuthalVorticity q (reflectAxial y)) (reflectAxial x-reflectAxial y) =
        _ • reflectAxial (cartesianCross (azimuthalVorticity q y) (x-y))
      have hn : ‖reflectAxial x - axialReflectionEquiv y‖ = ‖x-y‖ := norm_reflectAxial_sub x y
      rw [hn,azimuthalVorticity_axial_reflection (fun r _ z => ho r z)]
      congr 1
      have hz : azimuthalVorticity q y 2=0 := by simp [azimuthalVorticity,PiLp.smul_apply]
      ext i
      fin_cases i <;> simp [cartesianCross,crossProduct,reflectAxial,hz] <;> ring
    · have hn : axialReflectionEquiv y ∉ S := fun h => hy (hm.mp h)
      simp only [F,indicator_of_notMem hy,indicator_of_notMem hn,map_zero]
  have h := axialReflectionEquiv.measurePreserving.integral_comp axialReflectionEquiv.toMeasurableEquiv.measurableEmbedding (F (reflectAxial x))
  change (∫ y, F (reflectAxial x) (axialReflectionEquiv y)) = ∫ y, F (reflectAxial x) y at h
  simp_rw [he] at h
  have hlin := axialReflectionEquiv.toContinuousLinearEquiv.toContinuousLinearMap.integral_comp_comm hi
  change (∫ y, axialReflectionEquiv (F x y)) = axialReflectionEquiv (∫ y, F x y) at hlin
  simp only [reflectedCutVelocity,map_smul,←integral_indicator hS]
  exact congrArg (_ • ·) (h.symm.trans hlin)

/-- Reflection permits observation at either sign of the height. -/
theorem reflectedCutVelocity_mass_all_heights {q : ℝ → ℝ → ℝ}
    (hc : Continuous (azimuthalVorticity q)) (hs : HasCompactSupport (azimuthalVorticity q))
    (ho : ∀ r z, q r (-z) = -q r z) {B : Set Plane} (hB : IsCompact B) (hBU : B ⊆ Upper)
    {Q ρ : ℝ} (hQ : 0≤Q) (hρ : 0<ρ) (hamp : ∀ y∈B, |q y.1 y.2| ≤ Q*y.1)
    (x : Plane) (hx : 0≤x.1) :
    ‖reflectedCutVelocity q B (meridionalEmbedding x)‖ ≤
      2*π*Q*(x.1+ρ)*ρ + (∫ y in B, |q y.1 y.2|)/ρ := by
  rcases le_or_gt 0 x.2 with h | h
  · exact reflectedCutVelocity_mass_estimate hc hs ho hB hBU hQ hρ hamp x hx h
  · let x' : Plane := (x.1,-x.2)
    have e : meridionalEmbedding x = reflectAxial (meridionalEmbedding x') := by
      ext i;fin_cases i <;> simp [x',meridionalEmbedding_coords,reflectAxial]
    rw [e,reflectedCutVelocity_axial_reflection hc hs ho hB,axialReflectionEquiv.norm_map]
    exact reflectedCutVelocity_mass_estimate hc hs ho hB hBU hQ hρ hamp x' hx (neg_nonneg.mpr h.le)

/-- The conserved meridional integral removes the unknown deformed height from
the pointwise bound for a vortex ring and its reflection. -/
theorem transportedRingVelocity_mass_bound {α : ℝ} (χ : RingCutoff) (hp : 0<α) (hα : α<1/3)
    (n : ℕ) {φ : Plane → Plane} {q : ℝ → ℝ → ℝ}
    (hc : Continuous (azimuthalVorticity q)) (hs : HasCompactSupport (azimuthalVorticity q))
    (ho : ∀ r z, q r (-z) = -q r z)
    (hd : ∀ Y∈upperRing α χ n, DifferentiableAt ℝ φ Y) (hi : InjOn φ (upperRing α χ n))
    (hpos : ∀ Y∈upperRing α χ n, 0<(φ Y).1 ∧ 0<(φ Y).2)
    (hj : ∀ Y∈upperRing α χ n, (φ Y).1*LinearMap.det (fderiv ℝ φ Y).toLinearMap = Y.1)
    (ht : ∀ Y∈upperRing α χ n, q (φ Y).1 (φ Y).2 = (φ Y).1/Y.1*initialVorticity α χ Y.1 Y.2)
    (x : Plane) (hx : 0≤x.1) {ρ Q : ℝ} (hρ : 0<ρ) (hQ : 0≤Q)
    (hbound : ∀ Y∈upperRing α χ n, -initialVorticity α χ Y.1 Y.2 ≤ Q*Y.1) :
    ‖transportedRingVelocity α χ φ q n (meridionalEmbedding x)‖ ≤
      2*π*Q*(x.1+ρ)*ρ+(ringMeasure α χ n).real univ/ρ := by
  let A := upperRing α χ n
  let B := φ '' A
  have hB := (isCompact_upperRing χ n hp hα).image_of_continuousOn (fun y hy => (hd y hy).continuousAt.continuousWithinAt)
  have hBU : B⊆Upper := by rintro _ ⟨y,hy,rfl⟩; exact hpos y hy
  have hnon (y : Plane) (hy : y∈A) : initialVorticity α χ y.1 y.2 ≤ 0 :=
    neg_nonneg.mp (by rw [←ringSourceDensity_eq_neg_initialVorticity hp hα hy];exact ringSourceDensity_nonneg hy)
  have hnon' (x : Plane) (hx : x∈B) : q x.1 x.2 ≤ 0 := by
    obtain ⟨y,hy,rfl⟩ := hx
    rw [ht y hy];exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg (hpos y hy).1.le hy.1.le) (hnon y hy)
  have hcur (z : Plane) (hz : z∈B) : |q z.1 z.2| ≤ Q*z.1 := by
    rw [abs_of_nonpos (hnon' z hz)]
    obtain ⟨y,hy,rfl⟩ := hz
    rw [ht y hy,←mul_neg]
    exact (mul_le_mul_of_nonneg_left (hbound y hy) (div_nonneg (hpos y hy).1.le hy.1.le)).trans_eq (by field_simp [hy.1.ne'])
  have hmass := integral_transported_ring (ω := fun y => q y.1 y.2) χ hp hα n hd hi
    (fun y hy => (hpos y hy).1) hj ht (fun _ => (1:ℝ))
  have hm : (∫ z in B, |q z.1 z.2|) = (ringMeasure α χ n).real univ := by
    rw [setIntegral_congr_fun hB.measurableSet (fun z hz => abs_of_nonpos (hnon' z hz))]
    simpa only [mul_one,integral_const,smul_eq_mul,mul_one] using hmass
  have H := reflectedCutVelocity_mass_all_heights hc hs ho hB hBU hQ hρ hcur x hx
  rwa [hm] at H

/-- Section 6's pointwise bound for the entire vortex ring velocity.
The choice of ρ below also applies to observation points on the axis. -/
theorem transportedRingVelocity_radial_scale {α : ℝ} (χ : RingCutoff) (hp : 0<α) (hα : α<1/3)
    (n : ℕ) {φ : Plane → Plane} {q : ℝ → ℝ → ℝ}
    (hc : Continuous (azimuthalVorticity q)) (hs : HasCompactSupport (azimuthalVorticity q))
    (ho : ∀ r z, q r (-z) = -q r z)
    (hd : ∀ Y∈upperRing α χ n, DifferentiableAt ℝ φ Y) (hi : InjOn φ (upperRing α χ n))
    (hpos : ∀ Y∈upperRing α χ n, 0<(φ Y).1 ∧ 0<(φ Y).2)
    (hj : ∀ Y∈upperRing α χ n, (φ Y).1*LinearMap.det (fderiv ℝ φ Y).toLinearMap = Y.1)
    (ht : ∀ Y∈upperRing α χ n, q (φ Y).1 (φ Y).2 = (φ Y).1/Y.1*initialVorticity α χ Y.1 Y.2)
    (x : Plane) (hx : 0≤x.1) :
    ‖transportedRingVelocity α χ φ q n (meridionalEmbedding x)‖ ≤
      11*initialR α n^α*sqrt (initialZ α n*x.1)+11*initialR α n^(α+1/3)*initialZ α n^(2/3:ℝ) := by
  let R := initialR α n
  let Z := initialZ α n
  let S := sqrt (Z*x.1)
  let D := R^(1/3:ℝ)*Z^(2/3:ℝ)
  let ρ := R*Z/(S+D)
  have hR : 0<R := initialR_pos α hp hα n
  have hZ : 0<Z := initialZ_pos α n
  have hS : 0≤S := sqrt_nonneg _
  have hD : 0<D := mul_pos (rpow_pos_of_pos hR _) (rpow_pos_of_pos hZ _)
  have hSD : 0<S+D := add_pos_of_nonneg_of_pos hS hD
  have hρ : 0<ρ := div_pos (mul_pos hR hZ) hSD
  have hs2 : S^2=Z*x.1 := sq_sqrt (mul_nonneg hZ.le hx)
  have hd3 : D^3=R*Z^2 := by
    change (R^(1/3:ℝ)*Z^(2/3:ℝ))^3 = _
    rw [mul_pow,←rpow_mul_natCast hR.le,←rpow_mul_natCast hZ.le]
    norm_num [rpow_two]
  have hrc : x.1*ρ ≤ R*S := by
    change x.1*(R*Z/(S+D)) ≤ R*S
    rw [←mul_div_assoc,div_le_iff₀ hSD]
    nlinarith only [congrArg (R*·) hs2,mul_nonneg (mul_nonneg hR.le hS) hD.le]
  have hdc : ρ ≤ R*Z/D := div_le_div_of_nonneg_left (mul_nonneg hR.le hZ.le) hD (le_add_of_nonneg_left hS)
  have hρ2 : ρ^2 ≤ R*D := by
    apply (pow_le_pow_left₀ hρ.le hdc 2).trans_eq
    field_simp
    nlinarith only [hd3]
  have hmass := ringMeasure_mass_upper α χ n hp hα
  have htail : (ringMeasure α χ n).real univ /ρ ≤ 2*R^α*(S+D) := by
    apply (div_le_div_of_nonneg_right hmass hρ.le).trans_eq
    change 2*R^(1+α)*Z/(R*Z/(S+D))=_
    rw [rpow_add hR,rpow_one];field_simp
  have hq (Y : Plane) (hy : Y∈upperRing α χ n) : -initialVorticity α χ Y.1 Y.2 ≤ R^(α-1)*Y.1 := by
    have h := (neg_le_abs _).trans (abs_initialVorticity_le χ hp hα (show 0<Y.1 from hy.1).le Y.2)
    have e : Y.1^α = Y.1^(α-1)*Y.1 := by rw [rpow_sub_one (show 0<Y.1 from hy.1).ne'];field_simp [(show 0<Y.1 from hy.1).ne']
    apply (h.trans_eq e).trans
    exact mul_le_mul_of_nonneg_right (rpow_le_rpow_of_nonpos hR (upperRing_radial_bounds hp hα hy).1.le (by linarith)) hy.1.le
  have H := transportedRingVelocity_mass_bound χ hp hα n hc hs ho hd hi hpos hj ht x hx hρ (rpow_nonneg hR.le _) hq
  have hpre : (x.1+ρ)*ρ ≤ R*(S+D) := by nlinarith only [hrc,hρ2]
  have hnear : 2*π*R^(α-1)*(x.1+ρ)*ρ ≤ 2*π*R^α*(S+D) := by
    calc _ = 2*π*R^(α-1)*((x.1+ρ)*ρ) := by ring
         _ ≤ 2*π*R^(α-1)*(R*(S+D)) := mul_le_mul_of_nonneg_left hpre (by positivity [rpow_nonneg hR.le (α-1)])
         _ = _ := by rw [rpow_sub_one hR.ne'];field_simp
  apply (H.trans (add_le_add hnear htail)).trans
  change _ ≤ 11*R^α*S+11*R^(α+1/3)*Z^(2/3:ℝ)
  rw [rpow_add hR]
  dsimp only [D] at *
  nlinarith only [mul_nonneg (show 0 ≤ 11-(2*π+2) by linarith [pi_lt_four]) (mul_nonneg (rpow_nonneg hR.le α) (add_nonneg hS hD.le))]

end
end EulerBlowup
