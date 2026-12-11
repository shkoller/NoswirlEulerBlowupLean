import EulerBlowup.InteriorVelocity
import EulerBlowup.EquatorialVelocity
import EulerBlowup.TransportedVolume

/-! Componentwise interior velocity bounds after a reflected meridional cut. -/
namespace EulerBlowup
open Set MeasureTheory Real
open scoped Classical
noncomputable section
local notation "Plane" => ℝ × ℝ

/-- The Biot–Savart velocity at x of the vorticity whose positive meridional image belongs to B. -/
def reflectedCutVelocity (q : ℝ → ℝ → ℝ) (B : Set Plane) (x : Space) : Space :=
  (4*π)⁻¹ • ∫ y in reflectedCylindricalRing B, biotIntegrand (azimuthalVorticity q) x y

private theorem reflectedCut_measurable {B : Set Plane} (h : MeasurableSet B) : MeasurableSet (reflectedCylindricalRing B) :=
  h.preimage (cylindricalRadius_lipschitz.continuous.measurable.prodMk ((PiLp.continuous_apply 2 _ (2 : Fin 3)).abs.measurable))

private theorem reflectedCut_neg (B : Set Plane) (y : Space) :
    -y ∈ reflectedCylindricalRing B ↔ y ∈ reflectedCylindricalRing B := by
  simp [reflectedCylindricalRing,cylindricalRadius,PiLp.neg_apply]

private theorem cut_integrand_eq {B : Set Plane} {q : ℝ → ℝ → ℝ} (x : Space) :
    biotIntegrand (azimuthalVorticity (fun r z => if (r,|z|)∈B then q r z else 0)) x =
      (reflectedCylindricalRing B).indicator (biotIntegrand (azimuthalVorticity q) x) := by
  classical
  funext y
  by_cases h : (cylindricalRadius y,|y 2|) ∈ B
  · rw [indicator_of_mem (show y∈reflectedCylindricalRing B from h)]
    simp [biotIntegrand,azimuthalVorticity,h]
  · rw [indicator_of_notMem (show y∉reflectedCylindricalRing B from h)]
    simp [biotIntegrand,azimuthalVorticity,h,cartesianCross]

theorem reflectedCutVelocity_origin (q : ℝ → ℝ → ℝ) {B : Set Plane} (hB : MeasurableSet B)
    (ho : ∀ r z, q r (-z) = -q r z) : reflectedCutVelocity q B 0=0 := by
  let D := reflectedCylindricalRing B
  let F := fun y => D.indicator (biotIntegrand (azimuthalVorticity q) 0) y
  have H (y : Space) : F (-y) = -F y := by
    have he := azimuthalVorticity_central_reflection (fun r _ z => ho r z) y
    by_cases h : y∈D
    · have h' : -y∈D := (reflectedCut_neg B y).mpr h
      simp only [F,indicator_of_mem h, indicator_of_mem h',biotIntegrand,he,zero_sub,neg_neg,norm_neg]
      rw [←cartesianCrossCLM_apply _ (-y),map_neg,smul_neg,neg_neg]
      rfl
    · have h' : -y∉D := fun hh => h ((reflectedCut_neg B y).mp hh)
      simp [F,h',h]
  have hi := integral_zero_of_central_reflection F H
  rw [reflectedCutVelocity,← integral_indicator (reflectedCut_measurable hB),show (∫ y, D.indicator (biotIntegrand (azimuthalVorticity q) 0) y) = 0 from hi,smul_zero]

private theorem reflectedCut_equator {q : ℝ → ℝ → ℝ} (hc : Continuous (azimuthalVorticity q))
    (hs : HasCompactSupport (azimuthalVorticity q)) (ho : ∀ r z, q r (-z) = -q r z) {B : Set Plane}
    (hm : MeasurableSet B) (r : ℝ) : reflectedCutVelocity q B (meridionalEmbedding (r,0)) 2=0 := by
  classical
  let cut := fun r z : ℝ => if (r,|z|)∈B then q r z else 0
  let x := meridionalEmbedding (r,0)
  let F := biotIntegrand (azimuthalVorticity cut) x
  let f := fun y => F y 2
  have hcut (r z : ℝ) : cut r (-z) = -cut r z := by
    by_cases h : (r,|z|)∈B <;> simp [cut,abs_neg,h,ho]
  have hx : reflectAxial x = x := by ext i; fin_cases i <;> simp [x,meridionalEmbedding_coords,reflectAxial]
  have hodd (y : Space) : f (reflectAxial y) = -f y := by
    have hnorm : ‖x-reflectAxial y‖ = ‖x-y‖ := by simpa only [hx] using norm_reflectAxial_sub x y
    have hw := azimuthalVorticity_axial_reflection (fun a _ b => hcut a b) y
    have hz (a b : Space) : cartesianCross a b 2 = a 0 * b 1 - a 1 * b 0 := rfl
    simp [f,F,biotIntegrand,hnorm,hw,hz,PiLp.smul_apply,PiLp.neg_apply,PiLp.sub_apply]
    ring
  have hr := axialReflectionEquiv.measurePreserving.integral_comp axialReflectionEquiv.toMeasurableEquiv.measurableEmbedding f
  change (∫ y, f (reflectAxial y)) = ∫ y, f y at hr
  simp only [hodd,integral_neg] at hr
  have eq : F = (reflectedCylindricalRing B).indicator (biotIntegrand (azimuthalVorticity q) x) := cut_integrand_eq _
  have hi : Integrable F := eq ▸ (biotIntegrand_integrable hc hs x).indicator (reflectedCut_measurable hm)
  have hproj := (EuclideanSpace.proj (𝕜 := ℝ) (2:Fin 3)).integral_comp_comm hi
  change (∫ y, f y) = (∫ y, F y) 2 at hproj
  have hz : (∫ y, F y) 2=0 := by linarith
  rw [eq,integral_indicator (reflectedCut_measurable hm)] at hz
  change (4*π)⁻¹*(∫ y in reflectedCylindricalRing B, biotIntegrand (azimuthalVorticity q) x y) 2 = 0
  rw [hz,mul_zero]

private theorem reflectedCut_axis {q : ℝ → ℝ → ℝ} (hc : Continuous (azimuthalVorticity q))
    (hs : HasCompactSupport (azimuthalVorticity q)) {B : Set Plane} (hm : MeasurableSet B)
    (z : ℝ) : reflectedCutVelocity q B (meridionalEmbedding (0,z)) 0=0 := by
  let D := reflectedCylindricalRing B
  let x := meridionalEmbedding (0,z)
  let F := fun y => D.indicator (biotIntegrand (azimuthalVorticity q) x) y
  let f := fun y => F y 0
  have hR (y : Space) : cylindricalRadius (-reflectAxial y)=cylindricalRadius y := by simp [cylindricalRadius,PiLp.neg_apply]
  have hodd (y : Space) : f (-reflectAxial y) = -f y := by
    have hd : -reflectAxial y ∈ D ↔ y∈D := by simp [D,reflectedCylindricalRing,hR,PiLp.neg_apply]
    by_cases hy : y∈D
    · have hx : reflectAxial x = -x := by ext i; fin_cases i <;> simp [x,meridionalEmbedding_coords,reflectAxial,PiLp.neg_apply]
      have hnorm : ‖x+reflectAxial y‖=‖x-y‖ := by
        have H := norm_reflectAxial_sub x y
        rw [hx,show -x - reflectAxial y = -(x+reflectAxial y) by abel,norm_neg] at H
        exact H
      have h₀ (a b : Space) : cartesianCross a b 0 = a 1*b 2-a 2*b 1 := rfl
      simp [f,F,hy,hd.mpr hy,biotIntegrand,hnorm,azimuthalVorticity,hR,PiLp.neg_apply,
        PiLp.smul_apply,h₀,sub_eq_add_neg]
    · simp [f,F,hy,hd.not.mpr hy]
  have ha := axialReflectionEquiv.measurePreserving.integral_comp axialReflectionEquiv.toMeasurableEquiv.measurableEmbedding (fun y => f (-y))
  change (∫ y, f (-reflectAxial y)) = ∫ y, f (-y) at ha
  simp only [hodd,integral_neg,integral_neg_eq_self] at ha
  have hi : Integrable F := (biotIntegrand_integrable hc hs x).indicator (reflectedCut_measurable hm)
  have hproj := (EuclideanSpace.proj (𝕜 := ℝ) (0:Fin 3)).integral_comp_comm hi
  change (∫ y, f y)=(∫ y,F y) 0 at hproj
  have hz : (∫ y,F y) 0=0 := by linarith
  simp only [F] at hz
  rw [integral_indicator (show MeasurableSet D from reflectedCut_measurable hm)] at hz
  change (4*π)⁻¹*(∫ y in D, biotIntegrand (azimuthalVorticity q) x y) 0=0
  rw [hz,mul_zero]

private theorem meridionalEmbedding_norm_sq (x : Plane) :
    ‖meridionalEmbedding x‖^2 = x.1^2+x.2^2 := by
  simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three,meridionalEmbedding_coords]

/-- The axial component vanishes on z=0. In the upper half ball the logarithm
therefore involves the distance z to that plane. -/
theorem interior_cut_axial {q : ℝ → ℝ → ℝ} (hc : Continuous (azimuthalVorticity q))
    (hs : HasCompactSupport (azimuthalVorticity q)) (ho : ∀ r z, q r (-z) = -q r z) {B : Set Plane}
    (hB : MeasurableSet B) {Q ρ : ℝ} (hQ : 0≤Q) (hρ : 0<ρ) (hD : ∀ y ∈ reflectedCylindricalRing B, ‖y‖≤ρ)
    (hω : ∀ y ∈ reflectedCylindricalRing B, ‖azimuthalVorticity q y‖ ≤ Q*‖y‖)
    (x : Plane) (hz : 0 ≤ x.2) (hx : ‖meridionalEmbedding x‖ ≤ ρ/2) :
    |reflectedCutVelocity q B (meridionalEmbedding x) 2| ≤ 16*Q*ρ*x.2*(1+log (ρ/x.2)) := by
  let y : Plane := (x.1,0)
  have hy : ‖meridionalEmbedding y‖ ≤ ‖meridionalEmbedding x‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [meridionalEmbedding_norm_sq,meridionalEmbedding_norm_sq]
    simp [y,sq_nonneg]
  have hd : ‖meridionalEmbedding x-meridionalEmbedding y‖=x.2 := by
    apply (sq_eq_sq₀ (norm_nonneg _) hz).mp
    rw [← map_sub,meridionalEmbedding_norm_sq];simp [y]
  have H := interior_biot_log_increment hc hs (reflectedCut_measurable hB) hQ hρ hD
    (fun y hy => (hω y hy).trans (mul_le_mul_of_nonneg_left (hD y hy) hQ))
    (meridionalEmbedding x) (meridionalEmbedding y) hx (hy.trans hx)
  rw [hd] at H
  have hv := (PiLp.norm_apply_le (reflectedCutVelocity q B (meridionalEmbedding x) - reflectedCutVelocity q B (meridionalEmbedding y)) 2).trans H
  simpa only [PiLp.sub_apply,Real.norm_eq_abs,reflectedCut_equator hc hs ho hB,sub_zero,y] using hv

/-- The radial velocity vanishes on the axis. The distance in the logarithmic
increment is therefore the radial coordinate, including the axial endpoint. -/
theorem interior_cut_radial {q : ℝ → ℝ → ℝ} (hc : Continuous (azimuthalVorticity q))
    (hs : HasCompactSupport (azimuthalVorticity q)) {B : Set Plane}
    (hB : MeasurableSet B) {Q ρ : ℝ} (hQ : 0≤Q) (hρ : 0<ρ) (hD : ∀ y ∈ reflectedCylindricalRing B, ‖y‖≤ρ)
    (hω : ∀ y ∈ reflectedCylindricalRing B, ‖azimuthalVorticity q y‖ ≤ Q*‖y‖)
    (x : Plane) (hr : 0 ≤ x.1) (hx : ‖meridionalEmbedding x‖ ≤ ρ/2) :
    |reflectedCutVelocity q B (meridionalEmbedding x) 0| ≤ 16*Q*ρ*x.1*(1+log (ρ/x.1)) := by
  let y : Plane := (0,x.2)
  have hy : ‖meridionalEmbedding y‖ ≤ ‖meridionalEmbedding x‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [meridionalEmbedding_norm_sq,meridionalEmbedding_norm_sq]
    simp [y,sq_nonneg]
  have hd : ‖meridionalEmbedding x-meridionalEmbedding y‖=x.1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) hr).mp
    rw [← map_sub,meridionalEmbedding_norm_sq];simp [y]
  have H := interior_biot_log_increment hc hs (reflectedCut_measurable hB) hQ hρ hD
    (fun y hy => (hω y hy).trans (mul_le_mul_of_nonneg_left (hD y hy) hQ))
    (meridionalEmbedding x) (meridionalEmbedding y) hx (hy.trans hx)
  rw [hd] at H
  have hv := (PiLp.norm_apply_le (reflectedCutVelocity q B (meridionalEmbedding x) - reflectedCutVelocity q B (meridionalEmbedding y)) 0).trans H
  simpa only [PiLp.sub_apply,Real.norm_eq_abs,reflectedCut_axis hc hs hB,sub_zero,y] using hv

theorem interior_cut_velocity {q : ℝ → ℝ → ℝ} (hc : Continuous (azimuthalVorticity q))
    (hs : HasCompactSupport (azimuthalVorticity q)) (ho : ∀ r z, q r (-z) = -q r z) {B : Set Plane}
    (hB : MeasurableSet B) {Q ρ : ℝ} (hQ : 0≤Q) (hρ : 0<ρ) (hD : ∀ y ∈ reflectedCylindricalRing B, ‖y‖≤ρ)
    (hω : ∀ y ∈ reflectedCylindricalRing B, ‖azimuthalVorticity q y‖ ≤ Q*‖y‖)
    (x : Space) (hx : ‖x‖ ≤ ρ/2) :
    ‖reflectedCutVelocity q B x‖ ≤ 20*Q*ρ*‖x‖ := by
  have H := interior_biot_increment_origin hc hs (reflectedCut_measurable hB) hQ hρ hD hω x hx
  change ‖reflectedCutVelocity q B x - reflectedCutVelocity q B 0‖ ≤ _ at H
  rwa [reflectedCutVelocity_origin q hB ho,sub_zero] at H

end
end EulerBlowup
