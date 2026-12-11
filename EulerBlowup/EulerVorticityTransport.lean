import EulerBlowup.RectangleCurl
import EulerBlowup.MeridionalCirculation
import EulerBlowup.EulerMeridionalVolume
import EulerBlowup.InitialVelocityRegularity

/-! The transported azimuthal vorticity from Kelvin circulation and cylindrical volume. -/
namespace EulerBlowup
open Set Filter MeasureTheory
open scoped Topology
noncomputable section
local notation "Plane" => ℝ × ℝ

def meridionalCurl (v : Space → Space) (Y : Plane) : ℝ :=
  velocityCurl v (meridionalEmbedding Y) 1

private theorem meridional_circulation_sign {v : Space → Space} (hv : ContDiff ℝ 1 v)
    (Y : Plane) :
    let f := fun y => meridionalProjection (v (meridionalEmbedding y))
    (fderiv ℝ f Y (1,0)).2-(fderiv ℝ f Y (0,1)).1 = -meridionalCurl v Y := by
  have H := meridionalProjection.hasFDerivAt.comp Y
    (((hv.differentiable one_ne_zero _).hasFDerivAt).comp Y meridionalEmbedding.hasFDerivAt)
  dsimp only
  change (fderiv ℝ (meridionalProjection ∘ v ∘ meridionalEmbedding) Y (1,0)).2 -
    (fderiv ℝ (meridionalProjection ∘ v ∘ meridionalEmbedding) Y (0,1)).1 = _
  rw [H.fderiv]
  have e₁ : meridionalEmbedding (1,0) = EuclideanSpace.single 0 1 := by
    ext i; fin_cases i <;> simp [meridionalEmbedding_coords]
  have e₂ : meridionalEmbedding (0,1) = EuclideanSpace.single 2 1 := by
    ext i; fin_cases i <;> simp [meridionalEmbedding_coords]
  simp only [ContinuousLinearMap.comp_apply,e₁,e₂]
  change _ - _ = -((fderiv ℝ v (meridionalEmbedding Y) (EuclideanSpace.single 2 1)) 0 -
    (fderiv ℝ v (meridionalEmbedding Y) (EuclideanSpace.single 0 1)) 2)
  simp [meridionalProjection]

/-- Kelvin circulation on shrinking rectangles gives the vorticity times
the meridional Jacobian for a C¹ velocity. -/
theorem meridionalCurl_mul_det {α b : ℝ} {I : Set ℝ} {u₀ : Space → Space}
    {u : Space → ℝ → Space} {p : Space → ℝ → ℝ} {φ : Plane → ℝ → Plane}
    (he : ClassicalEulerOn α I u₀ u p) (hn : NoSwirlOn I u)
    (hf : IsMeridionalFlowOn I u φ) (hI : Icc 0 b ⊆ I)
    (hp : ContinuousOn (fun q : Space × ℝ => gradient (p · q.2) q.1) (univ ×ˢ Icc 0 b))
    (Y : Plane) {t : ℝ} (ht : t ∈ Icc 0 b) :
    meridionalCurl (u · t) (φ Y t) * LinearMap.det (fderiv ℝ (φ · t) Y).toLinearMap =
      meridionalCurl u₀ Y := by
  have h₀ : (0:ℝ) ∈ I := hI ⟨le_rfl,ht.1.trans ht.2⟩
  have hreg₀ : ContDiff ℝ 1 u₀ := (funext he.initial : (u · 0) = u₀) ▸ (he.space_regular 0 h₀).1.1
  have hreg := (he.space_regular t (hI ht)).1.1
  have reg (v : Space → Space) (hv : ContDiff ℝ 1 v) :
      ContDiff ℝ 1 (fun y => meridionalProjection (v (meridionalEmbedding y))) :=
    meridionalProjection.contDiff.comp (hv.comp meridionalEmbedding.contDiff)
  have L := materialRectangle_div_area (reg _ hreg) (hf.2.1 t (hI ht)) Y
  have L₀ := materialRectangle_div_area (reg _ hreg₀) contDiff_id Y
  simp_rw [meridional_materialRectangle_conserved he hn hf hI hp Y _ ht] at L
  have e := tendsto_nhds_unique L L₀
  rw [meridional_circulation_sign hreg,meridional_circulation_sign hreg₀] at e
  simpa using e

/-- The meridional azimuthal curl divided by radius is constant along particles
with positive initial radius. The argument uses only first spatial derivatives. -/
theorem meridionalCurl_transport {α b : ℝ} {I : Set ℝ} {u₀ : Space → Space}
    {u : Space → ℝ → Space} {p : Space → ℝ → ℝ} {φ : Plane → ℝ → Plane}
    (he : ClassicalEulerOn α I u₀ u p) (hn : NoSwirlOn I u)
    (hf : IsMeridionalFlowOn I u φ) (hI : Icc 0 b ⊆ I)
    (hp : ContinuousOn (fun q : Space × ℝ => gradient (p · q.2) q.1) (univ ×ˢ Icc 0 b))
    (Y : Plane) (hY : 0<Y.1) {t : ℝ} (ht : t ∈ Icc 0 b) :
    meridionalCurl (u · t) (φ Y t) = (φ Y t).1/Y.1 * meridionalCurl u₀ Y := by
  have H := meridionalCurl_mul_det he hn hf hI hp Y ht
  have D := euler_meridional_volume he hn hf hI Y ht
  field_simp [hY.ne']
  linear_combination -(meridionalCurl (u · t) (φ Y t))*D + (φ Y t).1*H

theorem meridionalCurl_initial {α : ℝ} (χ : RingCutoff) (hp : 0<α) (hα : α<1/3)
    (Y : Plane) (hY : 0<Y.1) :
    meridionalCurl (initialVelocity α χ) Y = initialVorticity α χ Y.1 Y.2 := by
  rw [meridionalCurl,velocityCurl_initialVelocity χ hp hα]
  rw [cartesianInitialVorticity,meridionalEmbedding_coords]
  simp [cylindricalRadius,PiLp.smul_apply,Real.sqrt_sq hY.le,hY.ne']

end
end EulerBlowup
