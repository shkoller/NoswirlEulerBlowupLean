import EulerBlowup.NewtonLaplacian
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare

/-! A scalar potential for a continuous vector field with vanishing distributional curl. -/

namespace EulerBlowup
open MeasureTheory Set Filter ContinuousLinearMap
open scoped Topology ContDiff Convolution
noncomputable section

private abbrev scalarAction : Space →L[ℝ] ℝ →L[ℝ] Space := (lsmul ℝ ℝ).flip
private abbrev asForm : Space →L[ℝ] (Space →L[ℝ] ℝ) := innerSL ℝ
private abbrev axis (i : Fin 3) : Space := EuclideanSpace.single i 1

private theorem coordinateDerivative_reflect {g : Space → ℝ} (hg : Differentiable ℝ g)
    (x : Space) (j : Fin 3) (y : Space) :
    coordinateDerivative j (fun z => g (x-z)) y = -coordinateDerivative j g (x-y) := by
  have hd := (hg (x-y)).hasFDerivAt.comp y
    ((hasFDerivAt_const x y).sub (hasFDerivAt_id y))
  change HasFDerivAt (fun z => g (x-z)) _ y at hd
  rw [coordinateDerivative, hd.fderiv]
  simp [coordinateDerivative]

private theorem convolution_derivative_component {b : Space → Space} (hb : Continuous b)
    {g : Space → ℝ} (hg : ContDiff ℝ ∞ g) (hs : HasCompactSupport g) (x : Space) (i j : Fin 3) :
    (fderiv ℝ (b ⋆[scalarAction, volume] g) x (axis j)) i =
      ∫ y, b y i * coordinateDerivative j g (x-y) := by
  have hg₁ : ContDiff ℝ 1 g := hg.of_le (by simp)
  have hc : Continuous (coordinateDerivative j g) :=
    (hg₁.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hs' : HasCompactSupport (coordinateDerivative j g) := hs.fderiv_apply ℝ (axis j)
  have hi : Integrable (fun y => coordinateDerivative j g (x-y) • b y) volume :=
    hs'.convolutionExists_right scalarAction hb.locallyIntegrable hc x
  rw [(hs.hasFDerivAt_convolution_right scalarAction hb.locallyIntegrable hg₁ x).fderiv,
    convolution_precompR_apply scalarAction hb.locallyIntegrable (hs.fderiv ℝ)
      (hg₁.continuous_fderiv one_ne_zero)]
  let π := EuclideanSpace.proj (𝕜 := ℝ) i
  change π (∫ y, coordinateDerivative j g (x-y) • b y) = _
  rw [← π.integral_comp_comm hi]
  exact integral_congr_ae (Eventually.of_forall fun y => by
    change π (coordinateDerivative j g (x-y) • b y) = b y i * coordinateDerivative j g (x-y)
    rw [map_smul, smul_eq_mul, mul_comm]
    rfl)

private theorem form_derivative_symmetric_of_components (D : Space →L[ℝ] Space)
    (h : ∀ i j : Fin 3, (D (axis j)) i = (D (axis i)) j) (v w : Space) :
    asForm (D v) w = asForm (D w) v := by
  let L := asForm.comp D
  let B := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  have hB (i : Fin 3) : B i = axis i := by
    simp only [B, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply, axis]
  have hEq : L = L.flip := by
    apply ContinuousLinearMap.coe_injective
    apply B.ext
    intro i
    apply ContinuousLinearMap.coe_injective
    apply B.ext
    intro j
    change asForm (D (B i)) (B j) = asForm (D (B j)) (B i)
    rw [hB, hB]
    change inner ℝ (D (axis i)) (axis j) = inner ℝ (D (axis j)) (axis i)
    have he (k : Fin 3) (z : Space) : inner ℝ z (axis k) = z k := by
      simpa using EuclideanSpace.inner_single_right (𝕜 := ℝ) k 1 z
    rw [he, he]
    exact h j i
  exact congrArg (fun A : Space →L[ℝ] Space →L[ℝ] ℝ => A v w) hEq

private theorem smooth_pressure_form {b : Space → Space} (hb : Continuous b)
    (hweak : ∀ (ψ : Space → ℝ), ContDiff ℝ ∞ ψ → HasCompactSupport ψ → ∀ i j : Fin 3,
      (∫ y, b y i * coordinateDerivative j ψ y) = ∫ y, b y j * coordinateDerivative i ψ y)
    {g : Space → ℝ} (hg : ContDiff ℝ ∞ g) (hs : HasCompactSupport g) :
    let F := fun x => asForm ((b ⋆[scalarAction, volume] g) x)
    Differentiable ℝ F ∧ ∀ x v w, fderiv ℝ F x v w = fderiv ℝ F x w v := by
  intro F
  let u := b ⋆[scalarAction, volume] g
  have hg₁ : ContDiff ℝ 1 g := hg.of_le (by simp)
  have hu (x : Space) := hs.hasFDerivAt_convolution_right (μ := (volume : Measure Space))
    scalarAction hb.locallyIntegrable hg₁ x
  have hF (x : Space) : HasFDerivAt F (asForm.comp (fderiv ℝ u x)) x :=
    asForm.hasFDerivAt.comp x (hu x).differentiableAt.hasFDerivAt
  refine ⟨fun x => (hF x).differentiableAt, fun x v w => ?_⟩
  rw [(hF x).fderiv]
  apply form_derivative_symmetric_of_components
  intro i j
  change fderiv ℝ u x (axis j) i = fderiv ℝ u x (axis i) j
  rw [convolution_derivative_component hb hg hs, convolution_derivative_component hb hg hs]
  let ψ := fun y => g (x-y)
  have hψ : ContDiff ℝ ∞ ψ := hg.comp (contDiff_const.sub contDiff_id)
  have hψs : HasCompactSupport ψ := hs.comp_homeomorph (Homeomorph.subLeft x)
  have h := hweak ψ hψ hψs i j
  change (∫ y, b y i * coordinateDerivative j (fun z => g (x-z)) y) =
    ∫ y, b y j * coordinateDerivative i (fun z => g (x-z)) y at h
  simp_rw [coordinateDerivative_reflect (hg.differentiable (by simp)), mul_neg, integral_neg] at h
  exact neg_inj.mp h

private def pressureBump (n : ℕ) : ContDiffBump (0 : Space) :=
  ⟨(1/(n+1 : ℝ))/2, 1/(n+1 : ℝ), by positivity, by
    have hp : 0 < 1/(n+1 : ℝ) := by positivity
    linarith⟩

private theorem mollified_pressure_form_tendsto {b : Space → Space} (hb : Continuous b) :
    TendstoLocallyUniformly (fun n x => asForm ((b ⋆[scalarAction, volume] (pressureBump n).normed volume) x))
      (fun x => asForm (b x)) atTop := by
  apply asForm.uniformContinuous.comp_tendstoLocallyUniformly
  rw [tendstoLocallyUniformly_iff_forall_tendsto]
  intro x
  have hr : Tendsto (fun n => (pressureBump n).rOut) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have h₁ : Tendsto (fun p : ℕ × Space => b p.2) (atTop ×ˢ 𝓝 x) (𝓝 (b x)) :=
    (hb.tendsto x).comp tendsto_snd
  have h₂ : Tendsto (fun p : ℕ × Space =>
      (b ⋆[scalarAction, volume] (pressureBump p.1).normed volume) p.2)
      (atTop ×ˢ 𝓝 x) (𝓝 (b x)) := by
    have h := ContDiffBump.convolution_tendsto_right (μ := (volume : Measure Space))
      (φ := fun p : ℕ × Space => pressureBump p.1) (g := fun _ => b) (k := Prod.snd)
      (x₀ := x) (z₀ := b x) (hr.comp (tendsto_fst : Tendsto Prod.fst (atTop ×ˢ 𝓝 x) atTop))
      (Eventually.of_forall fun _ => hb.aestronglyMeasurable) ((hb.tendsto x).comp tendsto_snd) tendsto_snd
    exact h.congr fun p => congrFun
      (convolution_flip (lsmul ℝ ℝ) (f := (pressureBump p.1).normed volume) (g := b)).symm p.2
  exact (h₁.prodMk_nhds h₂).mono_right (nhds_le_uniformity (b x))

private theorem pressure_curveIntegral_tendsto {F : ℕ → Space → Space →L[ℝ] ℝ}
    {G : Space → Space →L[ℝ] ℝ} (hF : ∀ n, Continuous (F n)) (hG : Continuous G)
    (h : TendstoLocallyUniformly F G atTop) (x : Space) :
    Tendsto (fun n => curveIntegral (F n) (Path.segment (0 : Space) x)) atTop
      (𝓝 (curveIntegral G (Path.segment (0 : Space) x))) := by
  have hline : Continuous (fun t : ℝ => AffineMap.lineMap (0 : Space) x t) := by
    simp only [AffineMap.lineMap_apply_module]
    fun_prop
  have hcompact : IsCompact (segment ℝ (0 : Space) x) := by
    rw [segment_eq_image_lineMap]
    exact isCompact_Icc.image hline
  have hSeg := (tendstoLocallyUniformly_iff_forall_isCompact.mp h) _ hcompact
  have hint (H : Space → Space →L[ℝ] ℝ) (hH : Continuous H) :
      CurveIntegrable H (Path.segment (0 : Space) x) := by
    apply curveIntegrable_segment.mpr
    exact ((hH.comp hline).clm_apply (continuous_const (y := x - 0))).intervalIntegrable _ _
  rw [Metric.tendsto_nhds]
  intro ε hε
  let δ := ε/(2*(‖x‖+1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hSeg δ hδ] with n hn
  rw [dist_eq_norm, ← curveIntegral_sub (hint (F n) (hF n)) (hint G hG)]
  have hbd : ‖curveIntegral (F n-G) (Path.segment (0 : Space) x)‖ ≤ δ*‖x‖ := by
    simpa only [sub_zero] using norm_curveIntegral_segment_le («ω» := F n-G) (a := (0 : Space))
      (b := x) (C := δ) (fun z hz => by
        have hz' := hn z hz
        rw [dist_eq_norm] at hz'
        exact (norm_sub_rev _ _).le.trans hz'.le)
  apply hbd.trans_lt
  calc
    δ*‖x‖ ≤ δ*(‖x‖+1) := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hδ.le
    _ = ε/2 := by dsimp [δ]; field_simp
    _ < ε := by linarith

/-- A continuous field with symmetric distributional coordinate derivatives
is the gradient of a scalar potential on the whole space. -/
theorem exists_pressure_primitive_of_weak_symmetry {b : Space → Space} (hb : Continuous b)
    (hweak : ∀ (ψ : Space → ℝ), ContDiff ℝ ∞ ψ → HasCompactSupport ψ → ∀ i j : Fin 3,
      (∫ y, b y i * coordinateDerivative j ψ y) = ∫ y, b y j * coordinateDerivative i ψ y) :
    ∃ p : Space → ℝ, ∀ x, HasGradientAt p (b x) x := by
  let F (n : ℕ) (x : Space) := asForm ((b ⋆[scalarAction, volume] (pressureBump n).normed volume) x)
  let G (x : Space) := asForm (b x)
  let p (x : Space) := curveIntegral G (Path.segment 0 x)
  let pₙ (n : ℕ) (x : Space) := curveIntegral (F n) (Path.segment 0 x)
  have hF (n : ℕ) : Differentiable ℝ (F n) ∧
      ∀ x v w, fderiv ℝ (F n) x v w = fderiv ℝ (F n) x w v :=
    smooth_pressure_form hb hweak (pressureBump n).contDiff_normed (pressureBump n).hasCompactSupport_normed
  have hder (n : ℕ) (x : Space) : HasFDerivAt (pₙ n) (F n x) x := by
    have hd := convex_univ.hasFDerivWithinAt_curveIntegral_segment_of_hasFDerivWithinAt_symmetric
      («ω» := F n) (dω := fderiv ℝ (F n))
      (fun y _ => ((hF n).1 y).hasFDerivAt.hasFDerivWithinAt)
      (fun y _ v _ w _ => (hF n).2 y v w) (mem_univ (0 : Space)) (mem_univ x)
    exact hd.hasFDerivAt_of_univ
  have hu : TendstoLocallyUniformly F G atTop := mollified_pressure_form_tendsto hb
  have hp (x : Space) : Tendsto (fun n => pₙ n x) atTop (𝓝 (p x)) :=
    pressure_curveIntegral_tendsto (fun n => (hF n).1.continuous) (asForm.continuous.comp hb) hu x
  refine ⟨p, fun x => hasGradientAt_iff_hasFDerivAt.mpr ?_⟩
  change HasFDerivAt p (G x) x
  exact hasFDerivAt_of_tendstoLocallyUniformlyOn isOpen_univ
    (tendstoLocallyUniformlyOn_univ.mpr hu) (fun n x _ => hder n x) (fun x _ => hp x) (mem_univ x)

end
end EulerBlowup
