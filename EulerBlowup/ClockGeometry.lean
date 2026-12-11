import EulerBlowup.CylindricalVolume
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! Identification of the meridional clock from cylindrical volume and parity. -/
namespace EulerBlowup
open Filter Set
open scoped Topology
noncomputable section

/-- Both factors of the diagonal differential on the axis are determined by
the two-dimensional determinant. The sign comes from positivity of the transported radius. -/
theorem meridional_axis_factors {φ : ℝ × ℝ → ℝ × ℝ} (hc : ContDiff ℝ 1 φ) (z : ℝ)
    (haxis : ∀ z, (φ (0,z)).1 = 0) (heven : ∀ r, (φ (-r,z)).2 = (φ (r,z)).2)
    (hpos : ∀ r, 0 < r → 0 < (φ (r,z)).1)
    (hvol : ∀ r, 0 < r → (φ (r,z)).1 * LinearMap.det (fderiv ℝ φ (r,z)).toLinearMap = r) :
    let A := fderiv ℝ φ (0,z)
    let J := LinearMap.det A.toLinearMap
    0 < J ∧ A (1,0) = (J⁻¹,0) ∧ A (0,1) = (0,J^2) ∧ J = Real.sqrt (A (0,1)).2 := by
  let A := fderiv ℝ φ (0,z)
  let J := LinearMap.det A.toLinearMap
  have hf := (hc.differentiable one_ne_zero (0,z)).hasFDerivAt
  have hr : HasDerivAt (fun r : ℝ => (r,z)) (1,0) 0 :=
    (hasDerivAt_id (0:ℝ)).prodMk (hasDerivAt_const (0:ℝ) z)
  have hz : HasDerivAt (fun v : ℝ => ((0:ℝ),v)) (0,1) z :=
    (hasDerivAt_const z (0:ℝ)).prodMk (hasDerivAt_id z)
  have hrc : HasDerivAt (fun r => (φ (r,z)).1) (A (1,0)).1 0 :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 (hf.comp_hasDerivAt 0 hr)
  have hrz : HasDerivAt (fun r => (φ (r,z)).2) (A (1,0)).2 0 :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 (hf.comp_hasDerivAt 0 hr)
  have hzr : HasDerivAt (fun v => (φ (0,v)).1) (A (0,1)).1 z :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt z (hf.comp_hasDerivAt z hz)
  have haz : (A (0,1)).1 = 0 := by
    rw [funext haxis] at hzr
    exact hzr.unique (hasDerivAt_const z 0)
  have har : (A (1,0)).2 = 0 := by
    have hm : HasDerivAt (fun r => (φ (-r,z)).2) (-(A (1,0)).2) 0 := by
      have hneg : HasDerivAt (fun r => (φ (r,z)).2) (A (1,0)).2 (-(0:ℝ)) := by simpa using hrz
      simpa using hneg.comp (0:ℝ) (hasDerivAt_neg' (0:ℝ))
    rw [funext heven] at hm
    linarith [hm.unique hrz]
  have hdetc : Continuous (fun r : ℝ => LinearMap.det (fderiv ℝ φ (r,z)).toLinearMap) :=
    ContinuousLinearMap.continuous_det.comp ((hc.continuous_fderiv one_ne_zero).comp
      (continuous_id.prodMk continuous_const))
  have hax : (A (1,0)).1 * J = 1 := volume_on_axis hrc (haxis z) hdetc.continuousAt hvol
  have hlim : Tendsto (fun r : ℝ => (φ (r,z)).1 / r) (𝓝[>] 0) (𝓝 (A (1,0)).1) := by
    simpa [haxis,div_eq_inv_mul] using hrc.tendsto_slope_zero_right
  have hnon : 0 ≤ (A (1,0)).1 := ge_of_tendsto hlim (by
    filter_upwards [self_mem_nhdsWithin] with r hr'
    exact (div_pos (hpos r hr') hr').le)
  have hJ : 0 < J := pos_of_mul_pos_right (show 0 < (A (1,0)).1 * J by rw [hax]; norm_num) hnon
  have hrad : (A (1,0)).1 = J⁻¹ := by apply (eq_div_iff hJ.ne').2 at hax; simpa using hax
  have hdet : J = (A (1,0)).1 * (A (0,1)).2 := by simp [J, meridional_det A, haz]
  have hver : (A (0,1)).2 = J^2 := by
    calc
      _ = ((A (1,0)).1 * J) * (A (0,1)).2 := by rw [hax,one_mul]
      _ = ((A (1,0)).1 * (A (0,1)).2) * J := by ring
      _ = _ := by rw [← hdet,pow_two]
  exact ⟨hJ,Prod.ext hrad har,Prod.ext haz hver,by rw [hver,Real.sqrt_sq hJ.le]⟩

end
end EulerBlowup
