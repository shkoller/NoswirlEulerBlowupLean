import EulerBlowup.SchauderAnnulusCalculus
import EulerBlowup.SchauderAnnulusExteriorKernel

/-! The exterior convolution has a uniformly bounded Lipschitz derivative. -/

namespace EulerBlowup

open MeasureTheory Set Filter ContinuousLinearMap
open scoped Convolution ContDiff

noncomputable section

local notation "SecondDerivative" => (Space →L[ℝ] Space →L[ℝ] Space)

private theorem convolution_integrand_norm_le_of_bounded {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : Space →L[ℝ] E →L[ℝ] F) {w : Space → Space} {g : Space → E} {B : ℝ}
    (hB : ∀ z, ‖g z‖ ≤ B) (x y : Space) :
    ‖L (w y) (g (x-y))‖ ≤ (‖L‖ * B) * ‖w y‖ := by
  refine (L.le_opNorm₂ _ _).trans ?_
  calc
    _ ≤ (‖L‖ * ‖w y‖) * B := mul_le_mul_of_nonneg_left (hB _) (by positivity)
    _ = _ := by ring

private theorem convolutionExistsAt_of_bounded {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : Space →L[ℝ] E →L[ℝ] F) {w : Space → Space} {g : Space → E} {B : ℝ}
    (hw : Continuous w) (hi : Integrable w) (hg : Continuous g) (hB : ∀ z, ‖g z‖ ≤ B)
    (x : Space) : ConvolutionExistsAt w g x L volume :=
  (hi.norm.const_mul (‖L‖ * B)).mono'
    (((L.continuous.comp hw).clm_apply (hg.comp (continuous_const.sub continuous_id))).aestronglyMeasurable)
    (Eventually.of_forall (convolution_integrand_norm_le_of_bounded L hB x))

private theorem hasFDerivAt_convolution_right_of_bounded {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F]
    (L : Space →L[ℝ] E →L[ℝ] F) {w : Space → Space} {g : Space → E} {B : ℝ}
    (hw : Continuous w) (hi : Integrable w) (hg : ContDiff ℝ 1 g)
    (hB : ∀ z, ‖g z‖ ≤ B) (hD : ∀ z, ‖fderiv ℝ g z‖ ≤ B) (x : Space) :
    HasFDerivAt (w ⋆[L, volume] g) ((w ⋆[L.precompR Space, volume] fderiv ℝ g) x) x := by
  let L' := L.precompR Space
  have hgc := hg.continuous
  have hDc := hg.continuous_fderiv one_ne_zero
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ) (μ := volume)
    (F := fun z y : Space => L (w y) (g (z-y)))
    (F' := fun z y : Space => L' (w y) (fderiv ℝ g (z-y)))
    (s := univ) (x₀ := x) (by simp) ?_ (convolutionExistsAt_of_bounded L hw hi hgc hB x)
    ?_ ?_ (hi.norm.const_mul (‖L‖ * B)) ?_
  · exact Eventually.of_forall fun z =>
      (convolutionExistsAt_of_bounded L hw hi hgc hB z).aestronglyMeasurable
  · exact (convolutionExistsAt_of_bounded L' hw hi hDc hD x).aestronglyMeasurable
  · refine Eventually.of_forall fun y z _ => ?_
    change ‖(L (w y)).comp (fderiv ℝ g (z-y))‖ ≤ (‖L‖ * B) * ‖w y‖
    calc
      _ ≤ ‖L (w y)‖ * ‖fderiv ℝ g (z-y)‖ := opNorm_comp_le _ _
      _ ≤ (‖L‖ * ‖w y‖) * B :=
        mul_le_mul (L.le_opNorm _) (hD _) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  · refine Eventually.of_forall fun y z _ => ?_
    have hd : HasFDerivAt (fun a => g (a-y)) (fderiv ℝ g (z-y)) z := by
      simpa using ((hg.differentiable one_ne_zero (z-y)).hasFDerivAt.comp z
        ((hasFDerivAt_id z).sub_const y))
    exact (L (w y)).hasFDerivAt.comp z hd

private theorem norm_convolution_le_of_bounded {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : Space →L[ℝ] E →L[ℝ] F) {w : Space → Space} {g : Space → E} {B : ℝ}
    (hi : Integrable w) (hB : ∀ z, ‖g z‖ ≤ B) (x : Space) :
    ‖(w ⋆[L, volume] g) x‖ ≤ (‖L‖ * B) * ∫ y, ‖w y‖ := by
  rw [← integral_const_mul]
  exact norm_integral_le_of_norm_le (hi.norm.const_mul _)
    (Eventually.of_forall (convolution_integrand_norm_le_of_bounded L hB x))

/-- The far-kernel derivative bounds are uniform in the source, with linear
dependence on its integral norm. -/
theorem schauderFarConvolution_estimates_of_kernel_bound {w : Space → Space}
    (hw : Continuous w) (hi : Integrable w) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ z, ‖schauderFarKernel z‖ ≤ B ∧ ‖fderiv ℝ schauderFarKernel z‖ ≤ B ∧
      ‖fderiv ℝ (fderiv ℝ schauderFarKernel) z‖ ≤ B) :
    ContDiff ℝ 2 (biotKernelConvolution w schauderFarKernel) ∧
      (∀ x, ‖fderiv ℝ (biotKernelConvolution w schauderFarKernel) x‖ ≤ B * ∫ y, ‖w y‖) ∧
      ∀ x y, ‖fderiv ℝ (biotKernelConvolution w schauderFarKernel) x -
        fderiv ℝ (biotKernelConvolution w schauderFarKernel) y‖ ≤ (B * ∫ z, ‖w z‖) * ‖x-y‖ := by
  letI : NormedAddCommGroup SecondDerivative := inferInstance
  letI : NormedSpace ℝ SecondDerivative := inferInstance
  letI : CompleteSpace SecondDerivative := inferInstance
  letI : NormedAddCommGroup (SecondDerivative →L[ℝ] SecondDerivative) := inferInstance
  letI : NormedSpace ℝ (SecondDerivative →L[ℝ] SecondDerivative) := inferInstance
  letI : CompleteSpace (SecondDerivative →L[ℝ] SecondDerivative) := inferInstance
  let u := biotKernelConvolution w schauderFarKernel
  let L₁ := cartesianCrossCLM.precompR Space
  let L₂ := L₁.precompR Space
  have hL₁ : ‖L₁‖ ≤ 1 := (norm_precompR_le _ _).trans norm_cartesianCrossCLM_le
  have hL₂ : ‖L₂‖ ≤ 1 := (norm_precompR_le _ _).trans hL₁
  have hK2 : ContDiff ℝ 2 schauderFarKernel :=
    schauderFarKernel_contDiff.of_le (WithTop.coe_le_coe.mpr le_top)
  have hK1 : ContDiff ℝ 1 schauderFarKernel := hK2.of_le (by norm_num)
  have hDK : ContDiff ℝ 1 (fderiv ℝ schauderFarKernel) := hK2.fderiv_right (by norm_num)
  let A := B * ∫ y, ‖w y‖
  have hd (x : Space) : HasFDerivAt u ((w ⋆[L₁, volume] fderiv ℝ schauderFarKernel) x) x :=
    hasFDerivAt_convolution_right_of_bounded cartesianCrossCLM hw hi hK1
      (fun z => (hb z).1) (fun z => (hb z).2.1) x
  have hD : fderiv ℝ u = w ⋆[L₁, volume] fderiv ℝ schauderFarKernel := funext fun x => (hd x).fderiv
  have hdd (x : Space) : HasFDerivAt (fderiv ℝ u)
      ((w ⋆[L₂, volume] fderiv ℝ (fderiv ℝ schauderFarKernel)) x) x := by
    rw [hD]
    exact hasFDerivAt_convolution_right_of_bounded L₁ hw hi hDK
      (fun z => (hb z).2.1) (fun z => (hb z).2.2) x
  have hDD : fderiv ℝ (fderiv ℝ u) = w ⋆[L₂, volume] fderiv ℝ (fderiv ℝ schauderFarKernel) :=
    funext fun x => (hdd x).fderiv
  have hcontDD : Continuous (fderiv ℝ (fderiv ℝ u)) := by
    rw [hDD]
    have hbounded : BddAbove (range fun z => ‖fderiv ℝ (fderiv ℝ schauderFarKernel) z‖) :=
      ⟨B, fun _ ⟨z, hz⟩ => hz ▸ (hb z).2.2⟩
    exact hbounded.continuous_convolution_right_of_integrable L₂ hi
      (hDK.continuous_fderiv one_ne_zero)
  have hcontD : ContDiff ℝ 1 (fderiv ℝ u) :=
    contDiff_one_iff_fderiv.mpr ⟨fun x => (hdd x).differentiableAt, hcontDD⟩
  have hu : ContDiff ℝ 2 u := by
    change ContDiff ℝ (1+1) u
    exact contDiff_succ_iff_fderiv.mpr
      ⟨fun x => (hd x).differentiableAt, fun h => (WithTop.coe_ne_top h).elim, hcontD⟩
  have hbound {l : ℝ} (hl : l ≤ 1) : (l * B) * ∫ y, ‖w y‖ ≤ A := by
    calc
      _ ≤ (1 * B) * ∫ y, ‖w y‖ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hl hB) (integral_nonneg fun _ => norm_nonneg _)
      _ = A := by rw [one_mul]
  refine ⟨hu, fun x => ?_, fun x y => ?_⟩
  · change ‖fderiv ℝ u x‖ ≤ A
    rw [hD]
    exact (norm_convolution_le_of_bounded L₁ hi (fun z => (hb z).2.1) x).trans (hbound hL₁)
  · have hboundDD (z : Space) : ‖fderiv ℝ (fderiv ℝ u) z‖ ≤ A := by
      rw [hDD]
      exact (norm_convolution_le_of_bounded L₂ hi (fun z => (hb z).2.2) z).trans (hbound hL₂)
    exact convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => (hdd z).differentiableAt) (fun z _ => hboundDD z) (mem_univ y) (mem_univ x)

/-- The exterior convolution is twice continuously differentiable with a
globally bounded Lipschitz derivative. -/
theorem schauderFarConvolution_estimates {w : Space → Space} (hw : Continuous w) (hi : Integrable w) :
    ContDiff ℝ 2 (biotKernelConvolution w schauderFarKernel) ∧
      ∃ A : ℝ, 0 ≤ A ∧
        (∀ x, ‖fderiv ℝ (biotKernelConvolution w schauderFarKernel) x‖ ≤ A) ∧
        ∀ x y, ‖fderiv ℝ (biotKernelConvolution w schauderFarKernel) x -
          fderiv ℝ (biotKernelConvolution w schauderFarKernel) y‖ ≤ A * ‖x-y‖ := by
  obtain ⟨B, hB, hb⟩ := schauderFarKernel_uniform_bounds
  obtain ⟨hc, hd, hl⟩ := schauderFarConvolution_estimates_of_kernel_bound hw hi hB hb
  exact ⟨hc, B * ∫ y, ‖w y‖, mul_nonneg hB (integral_nonneg fun _ => norm_nonneg _), hd, hl⟩

end

end EulerBlowup
