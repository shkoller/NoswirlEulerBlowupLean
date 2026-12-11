import EulerBlowup.InverseRadius
import EulerBlowup.GreenTailStrain

/-! Axial compression due to the current vorticity inside a meridional disk. -/
namespace EulerBlowup
open Set Filter MeasureTheory Real
noncomputable section
local notation "Plane" => ℝ × ℝ

theorem disk_axialKernel_integral {ρ : ℝ} (hρ : 0 < ρ) :
    (∫ x in meridionalQuarterDisk ρ, 2*halfAxialKernel x*x.1) = 3/4*ρ := by
  let S : Set Plane := Ioo 0 ρ ×ˢ Ioo 0 (π/2)
  have hS : MeasurableSet S := measurableSet_Ioo.prod measurableSet_Ioo
  have hsub : S ⊆ polarCoord.target := fun _ h => ⟨h.1.1,by linarith [h.2.1,pi_pos],by linarith [h.2.2,pi_pos]⟩
  rw [← integral_indicator (measurableSet_meridionalQuarterDisk _),← integral_comp_polarCoord_symm]
  have h : (∫ y in polarCoord.target, y.1 • ((meridionalQuarterDisk ρ).indicator (fun x => 2*halfAxialKernel x*x.1) (polarCoord.symm y))) =
      ∫ y in polarCoord.target, S.indicator (fun y => 1*(3*cos y.2^3*sin y.2)) y := by
    apply setIntegral_congr_fun polarCoord.open_target.measurableSet
    intro y hy
    change y.1 • ((meridionalQuarterDisk ρ).indicator _ (polarCoord.symm y)) = S.indicator _ y
    by_cases hm : y ∈ S
    · rw [indicator_of_mem hm,indicator_of_mem ((polarSymm_mem_meridionalQuarterDisk hy).mpr hm),smul_eq_mul,
        halfAxialKernel,meridionalRadius_polarSymm hm.1.1]
      change y.1*(2*((3/2:ℝ)*(y.1*cos y.2)^2*(y.1*sin y.2)/y.1^5)*(y.1*cos y.2))=_
      field_simp [hm.1.1.ne']
    · rw [indicator_of_notMem hm,indicator_of_notMem (fun h => hm ((polarSymm_mem_meridionalQuarterDisk hy).mp h)),smul_zero]
  have hang : (∫ θ in (0:ℝ)..π/2, 3*cos θ^3*sin θ)=3/4 := by
    let g := fun θ : ℝ => -(3/4:ℝ)*cos θ^4
    have hd (θ : ℝ) : HasDerivAt g (3*cos θ^3*sin θ) θ := by
      convert (((Real.hasDerivAt_cos θ).pow 4).const_mul (-(3/4:ℝ))) using 1; ring
    have hc : Continuous (fun θ : ℝ => 3*cos θ^3*sin θ) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hd θ) (hc.intervalIntegrable ..)]
    simp [g]
  rw [h,setIntegral_indicator hS,inter_eq_right.mpr hsub,Measure.volume_eq_prod]
  change (∫ y in Ioo 0 ρ ×ˢ Ioo 0 (π/2), (fun _ : ℝ => (1:ℝ)) y.1 * (3*cos y.2^3*sin y.2) ∂volume.prod volume) = _
  rw [setIntegral_prod_mul (fun _ : ℝ => (1:ℝ)) (fun θ : ℝ => 3*cos θ^3*sin θ),← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le hρ.le,
    ← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le (by positivity : 0 ≤ π/2),hang]
  simp; ring

/-- A sharp cutoff of any collection of inducing rings is allowed. The bound
depends on a single supremum of specific vorticity over their union. -/
theorem interior_axial_strain_integrable {D : Set Plane} (hD : MeasurableSet D) {ρ Q : ℝ}
    (hρ : 0 < ρ) (hQ : 0 ≤ Q) (hsub : D ⊆ meridionalQuarterDisk ρ)
    {ω : Plane → ℝ} (hω : Measurable ω) (hpos : ∀ y ∈ D, 0 ≤ -ω y)
    (hbound : ∀ y ∈ D, -ω y ≤ Q*y.1) :
    IntegrableOn (fun y => axialKernel y.1 y.2 * (-ω y)) D ∧
    0 ≤ (∫ y in D, axialKernel y.1 y.2 * (-ω y)) ∧
    (∫ y in D, axialKernel y.1 y.2 * (-ω y)) ≤ 3/4*Q*ρ := by
  let f := fun x : Plane => 2*halfAxialKernel x*x.1
  have hfi : IntegrableOn f (meridionalQuarterDisk ρ) := by
    by_contra hbad
    have heq := integral_undef hbad
    change (∫ x in meridionalQuarterDisk ρ, 2*halfAxialKernel x*x.1) = 0 at heq
    rw [disk_axialKernel_integral hρ] at heq; linarith
  have hk (x : Plane) (hy : x ∈ meridionalQuarterDisk ρ) : 0 ≤ axialKernel x.1 x.2 := by
    have hz := hy.2.1
    change 0 < x.2 at hz
    unfold axialKernel
    positivity
  have hfn (x : Plane) (hx : x ∈ meridionalQuarterDisk ρ) : 0 ≤ f x := by
    rw [show f x = axialKernel x.1 x.2*x.1 by dsimp [f]; rw [halfAxialKernel_eq_axialKernel]; ring]
    exact mul_nonneg (hk x hx) (show 0 < x.1 from hx.1).le
  have hm : Measurable (fun y : Plane => axialKernel y.1 y.2*(-ω y)) := by unfold axialKernel; fun_prop
  have hn : ∀ᵐ y ∂volume.restrict D, 0 ≤ axialKernel y.1 y.2*(-ω y) :=
    (ae_restrict_mem hD).mono fun y hy => mul_nonneg (hk y (hsub hy)) (hpos y hy)
  have hs : ∀ᵐ y ∂volume.restrict D, axialKernel y.1 y.2*(-ω y) ≤ Q*f y := by
    filter_upwards [ae_restrict_mem hD] with y hy
    apply (mul_le_mul_of_nonneg_left (hbound y hy) (hk y (hsub hy))).trans_eq
    dsimp [f]; rw [halfAxialKernel_eq_axialKernel]; ring
  have hmajor : IntegrableOn (fun y => Q*f y) (meridionalQuarterDisk ρ) volume := hfi.const_mul Q
  have hsd := hmajor.mono_set hsub
  have hi := hsd.mono' hm.aestronglyMeasurable (show ∀ᵐ y ∂volume.restrict D, ‖axialKernel y.1 y.2*(-ω y)‖ ≤ Q*f y from by
    filter_upwards [hn,hs] with y h₀ hle; simpa only [Real.norm_eq_abs,abs_of_nonneg h₀] using hle)
  refine ⟨hi,integral_nonneg_of_ae hn,?_⟩
  apply (integral_mono_ae hi hsd hs).trans
  have H := setIntegral_mono_set hmajor ((ae_restrict_mem (measurableSet_meridionalQuarterDisk ρ)).mono
    fun y hy => mul_nonneg hQ (hfn y hy)) (ae_of_all _ fun _ h => hsub h)
  apply H.trans_eq
  rw [integral_const_mul, show (∫ y in meridionalQuarterDisk ρ, f y) = _ from disk_axialKernel_integral hρ]
  ring

theorem interior_axial_strain {D : Set Plane} (hD : MeasurableSet D) {ρ Q : ℝ}
    (hρ : 0 < ρ) (hQ : 0 ≤ Q) (hsub : D ⊆ meridionalQuarterDisk ρ)
    {ω : Plane → ℝ} (hω : Measurable ω) (hpos : ∀ y ∈ D, 0 ≤ -ω y)
    (hbound : ∀ y ∈ D, -ω y ≤ Q*y.1) :
    0 ≤ (∫ y in D, axialKernel y.1 y.2 * (-ω y)) ∧
    (∫ y in D, axialKernel y.1 y.2 * (-ω y)) ≤ 3/4*Q*ρ :=
  (interior_axial_strain_integrable hD hρ hQ hsub hω hpos hbound).2

end
end EulerBlowup
