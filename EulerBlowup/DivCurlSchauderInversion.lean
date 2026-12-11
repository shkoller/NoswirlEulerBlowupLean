import EulerBlowup.CurlRegularity
import EulerBlowup.SchauderAnnulusCalculus

/-! Newtonian recovery of a compactly supported continuously differentiable field
from both its divergence and its curl. -/

namespace EulerBlowup

open MeasureTheory Set ContinuousLinearMap
open scoped ContDiff Convolution

noncomputable section

local notation "e" => fun i : Fin 3 => (EuclideanSpace.single i (1 : ℝ) : Space)
local notation "G" => Space →L[ℝ] Space
local notation "Cₙ" => (4 * Real.pi)⁻¹

/-- Trace as a continuous linear map on spatial derivatives. -/
def divCurlTrace : G →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun L => L.trace ℝ Space
      map_add' := fun A B => (LinearMap.trace ℝ Space).map_add A.toLinearMap B.toLinearMap
      map_smul' := fun a A => (LinearMap.trace ℝ Space).map_smul a A.toLinearMap }

private def divergence (w : Space → Space) (x : Space) : ℝ :=
  divCurlTrace (fderiv ℝ w x)

private theorem projected_derivative {w : Space → Space} (hw : ContDiff ℝ 1 w)
    (i j : Fin 3) (x : Space) :
    coordinateDerivative j (fun y => w y i) x = fderiv ℝ w x (e j) i :=
  congrArg (fun L : Space →L[ℝ] ℝ => L (e j))
    (((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x
      (hw.differentiable one_ne_zero x).hasFDerivAt).fderiv)

private theorem divergence_eq_sum {w : Space → Space} (hw : ContDiff ℝ 1 w) (x : Space) :
    divergence w x = ∑ j : Fin 3, coordinateDerivative j (fun y => w y j) x := by
  change LinearMap.trace ℝ Space (fderiv ℝ w x).toLinearMap = _
  rw [LinearMap.trace_eq_matrix_trace ℝ (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis]
  simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply, projected_derivative hw]
  apply Finset.sum_congr rfl
  intro j _
  change _ = _
  rw [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
  rfl

private theorem curl_eq_components {w : Space → Space} (hw : ContDiff ℝ 1 w) (i : Fin 3) (x : Space) :
    velocityCurl w x i = coordinateDerivative (i+1) (fun y => w y (i+2)) x -
      coordinateDerivative (i+2) (fun y => w y (i+1)) x := by
  simp only [projected_derivative hw]
  rfl

private theorem coordinateDerivative_contDiff_one {f : Space → ℝ} (hf : ContDiff ℝ 2 f)
    (i : Fin 3) : ContDiff ℝ 1 (coordinateDerivative i f) :=
  (hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

private theorem coordinateDerivative_comm {f : Space → ℝ} (hf : ContDiff ℝ 2 f)
    (i j : Fin 3) (x : Space) :
    coordinateDerivative i (coordinateDerivative j f) x =
      coordinateDerivative j (coordinateDerivative i f) x := by
  have hd (k : Fin 3) := (apply ℝ ℝ (e k)).hasFDerivAt.comp x
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x).hasFDerivAt
  have hsym := hf.contDiffAt.isSymmSndFDerivAt (x := x)
    (by norm_num [minSmoothness_of_isRCLikeNormedField])
  unfold coordinateDerivative
  simp only [show (fun y => (fderiv ℝ f y) (e j)) = (apply ℝ ℝ (e j)) ∘ fderiv ℝ f from rfl,
    show (fun y => (fderiv ℝ f y) (e i)) = (apply ℝ ℝ (e i)) ∘ fderiv ℝ f from rfl,
    (hd j).fderiv, (hd i).fderiv]
  exact hsym _ _

private theorem curl_curl_sub_grad_div {v : Space → Space} (hv : ContDiff ℝ 2 v)
    (i : Fin 3) (x : Space) :
    velocityCurl (velocityCurl v) x i - coordinateDerivative i (divergence v) x =
      -cartesianLaplacian (fun y => v y i) x := by
  have hv₁ : ContDiff ℝ 1 v := hv.of_le (by norm_num)
  have hcurl : ContDiff ℝ 1 (velocityCurl v) :=
    curlOfGradient.contDiff.comp (hv.fderiv_right (m := 1) (by norm_num))
  have hcomp (k : Fin 3) : ContDiff ℝ 2 (fun y => v y k) :=
    (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.comp hv
  have hcoord (j k : Fin 3) : ContDiff ℝ 1 (coordinateDerivative j (fun y => v y k)) :=
    coordinateDerivative_contDiff_one (hcomp k) j
  have hc (j : Fin 3) := funext (curl_eq_components hv₁ j)
  have hsub (j k l a b : Fin 3) :
      coordinateDerivative j (fun y => coordinateDerivative k (fun z => v z l) y -
        coordinateDerivative a (fun z => v z b) y) x =
      coordinateDerivative j (coordinateDerivative k (fun z => v z l)) x -
        coordinateDerivative j (coordinateDerivative a (fun z => v z b)) x :=
    congrArg (fun L : Space →L[ℝ] ℝ => L (e j))
      (fderiv_sub ((hcoord k l).differentiable one_ne_zero x)
        ((hcoord a b).differentiable one_ne_zero x))
  have hsum (F : Fin 3 → ℝ) : ∑ j, F j = F i + F (i+1) + F (i+2) := by
    rw [Fin.sum_univ_three]
    fin_cases i
    · rfl
    · change F 0 + F 1 + F 2 = F 1 + F 2 + F 0
      ring
    · change F 0 + F 1 + F 2 = F 2 + F 0 + F 1
      ring
  have hadd (j k l : Fin 3) :
      coordinateDerivative i (fun y => coordinateDerivative j (fun z => v z j) y +
        coordinateDerivative k (fun z => v z k) y + coordinateDerivative l (fun z => v z l) y) x =
      coordinateDerivative i (coordinateDerivative j (fun z => v z j)) x +
        coordinateDerivative i (coordinateDerivative k (fun z => v z k)) x +
          coordinateDerivative i (coordinateDerivative l (fun z => v z l)) x := by
    have h := fderiv_add (((hcoord j j).add (hcoord k k)).differentiable one_ne_zero x)
      ((hcoord l l).differentiable one_ne_zero x)
    have hjk := fderiv_add ((hcoord j j).differentiable one_ne_zero x)
      ((hcoord k k).differentiable one_ne_zero x)
    change fderiv ℝ (fun y => coordinateDerivative j (fun z => v z j) y +
      coordinateDerivative k (fun z => v z k) y) x = _ at hjk
    rw [hjk] at h
    exact congrArg (fun L : Space →L[ℝ] ℝ => L (e i)) h
  rw [curl_eq_components hcurl, hc (i+2), hc (i+1), hsub, hsub]
  rw [funext (divergence_eq_sum hv₁),
    show (fun y => ∑ j : Fin 3, coordinateDerivative j (fun z => v z j) y) = _ from
      funext (fun y => hsum (fun j => coordinateDerivative j (fun z => v z j) y)), hadd]
  rw [show i+1+1=i+2 by fin_cases i <;> rfl, show i+1+2=i by fin_cases i <;> rfl,
    show i+2+1=i by fin_cases i <;> rfl, show i+2+2=i+1 by fin_cases i <;> rfl]
  rw [coordinateDerivative_comm (hcomp (i+1)) (i+1) i,
    coordinateDerivative_comm (hcomp (i+2)) (i+2) i]
  unfold cartesianLaplacian
  rw [hsum]
  ring

private theorem newton_fderiv_source {w : Space → Space} (hw : ContDiff ℝ 1 w)
    (hs : HasCompactSupport w) (x : Space) :
    fderiv ℝ (newtonPotential w) x = Cₙ • ∫ y, ‖x-y‖⁻¹ • fderiv ℝ w y := by
  let L : Space →L[ℝ] ℝ →L[ℝ] Space := (lsmul ℝ ℝ).flip
  have hd := (hs.hasFDerivAt_convolution_left L hw locallyIntegrable_inverse_norm x).const_smul
    (Cₙ : ℝ)
  change HasFDerivAt (newtonPotential w) _ x at hd
  rw [hd.fderiv]
  rfl

private theorem newton_contDiff_two {w : Space → Space} (hw : ContDiff ℝ 1 w)
    (hs : HasCompactSupport w) : ContDiff ℝ 2 (newtonPotential w) := by
  let D : Space →L[ℝ] (Space →L[ℝ] ℝ) →L[ℝ] G := (smulRightL ℝ Space Space).flip
  let K (z : Space) : Space →L[ℝ] ℝ := -(innerSL ℝ (newtonGradientKernel z))
  let A : Space →L[ℝ] (Space →L[ℝ] ℝ) := -(innerSL ℝ)
  have hk : LocallyIntegrable K volume := by
    apply (locallyIntegrable_newtonGradientKernel.smul ‖A‖).mono
    · exact A.continuous.comp_aestronglyMeasurable
        locallyIntegrable_newtonGradientKernel.aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun z => ?_
      rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg (norm_nonneg A)]
      exact A.le_opNorm (newtonGradientKernel z)
  have hd : ContDiff ℝ 1 (w ⋆[D, volume] K) := hs.contDiff_convolution_left D
    (n := 1) hw hk
  change ContDiff ℝ (1+1) (newtonPotential w)
  refine contDiff_succ_iff_fderiv.mpr ⟨(newtonPotential_contDiff_one hw.continuous hs).differentiable
    one_ne_zero, by simp, ?_⟩
  simpa only [funext (fun x => (newtonPotential_hasFDerivAt hw.continuous hs x).fderiv)]
    using hd.const_smul (Cₙ : ℝ)

private theorem component_poisson {w : Space → Space} (hw : ContDiff ℝ 1 w)
    (hs : HasCompactSupport w) (i : Fin 3) :
    cartesianLaplacian (fun x => newtonPotential w x i) = fun x => -w x i := by
  let p := fun x => newtonPotential w x i
  let w₀ := fun x => -w x i
  have hp : ContDiff ℝ 2 p := (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp (newton_contDiff_two hw hs)
  have hl : Continuous (cartesianLaplacian p) := by
    apply continuous_finset_sum
    intro j _
    exact ((coordinateDerivative_contDiff_one hp j).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hr : Continuous w₀ := ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hw.continuous).neg
  apply Measure.eq_of_ae_eq (μ := volume) _ hl hr
  apply ae_eq_of_integral_contDiff_smul_eq hl.locallyIntegrable hr.locallyIntegrable
  intro ψ hψ hsψ
  have hψ₂ : ContDiff ℝ 2 ψ := hψ.of_le (WithTop.coe_le_coe.mpr le_top)
  have hL : Continuous (cartesianLaplacian ψ) := by
    apply continuous_finset_sum
    intro j _
    exact ((coordinateDerivative_contDiff_one hψ₂ j).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hLs : HasCompactSupport (cartesianLaplacian ψ) := by
    have h (j : Fin 3) := (hsψ.fderiv_apply ℝ (e j)).fderiv_apply ℝ (e j)
    unfold cartesianLaplacian
    simp_rw [Fin.sum_univ_three]
    exact ((h 0).add (h 1)).add (h 2)
  have hpInt : Integrable (fun x => cartesianLaplacian ψ x • newtonPotential w x) volume :=
    (hL.smul (newtonPotential_continuous hw.continuous hs)).integrable_of_hasCompactSupport
      (IsCompact.of_isClosed_subset hLs (isClosed_tsupport _)
        (tsupport_smul_subset_left (cartesianLaplacian ψ) (newtonPotential w)))
  have hwInt : Integrable (fun x => ψ x • w x) volume :=
    (hψ.continuous.smul hw.continuous).integrable_of_hasCompactSupport
      (IsCompact.of_isClosed_subset hsψ (isClosed_tsupport _) (tsupport_smul_subset_left ψ w))
  have h := congrArg (EuclideanSpace.proj (𝕜 := ℝ) i)
    (newtonPotential_weak_poisson hw.continuous hs hψ₂ hsψ)
  rw [← (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm hpInt,
    map_neg, ← (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm hwInt] at h
  have h' : (∫ x, cartesianLaplacian ψ x * p x) = -(∫ x, ψ x * w x i) := by
    simpa only [p, map_smul, smul_eq_mul] using h
  simp only [smul_eq_mul, w₀, mul_neg, integral_neg]
  calc
    _ = ∫ x, cartesianLaplacian p x * ψ x := integral_congr_ae
      (Filter.Eventually.of_forall fun _ => mul_comm ..)
    _ = ∫ x, p x * cartesianLaplacian ψ x := (integral_mul_laplacian hp hψ₂ hsψ).symm
    _ = ∫ x, cartesianLaplacian ψ x * p x := integral_congr_ae
      (Filter.Eventually.of_forall fun _ => mul_comm ..)
    _ = _ := h'

private theorem fderiv_source_integrable {w : Space → Space} (hw : ContDiff ℝ 1 w)
    (hs : HasCompactSupport w) (x : Space) :
    Integrable (fun y => ‖x-y‖⁻¹ • fderiv ℝ w y) :=
  (hs.fderiv ℝ).convolutionExists_left (lsmul ℝ ℝ).flip
    (hw.continuous_fderiv one_ne_zero) locallyIntegrable_inverse_norm x

private theorem newton_curl_eq_curl_source {w : Space → Space} (hw : ContDiff ℝ 1 w)
    (hs : HasCompactSupport w) : velocityCurl (newtonPotential w) = newtonPotential (velocityCurl w) := by
  funext x
  change curlOfGradient (fderiv ℝ (newtonPotential w) x) = _
  rw [newton_fderiv_source hw hs x, map_smul,
    ← curlOfGradient.integral_comp_comm (fderiv_source_integrable hw hs x)]
  simp only [newtonPotential, map_smul]
  rfl

private theorem newton_div_eq_div_source {w : Space → Space} (hw : ContDiff ℝ 1 w)
    (hs : HasCompactSupport w) :
    divergence (newtonPotential w) = fun x => newtonPotential (fun y => divergence w y • e 0) x 0 := by
  let T : ℝ →L[ℝ] Space := (lsmul ℝ ℝ).flip (e 0)
  let A := T.comp divCurlTrace
  have h (x : Space) : T (divergence (newtonPotential w) x) =
      newtonPotential (fun y => divergence w y • e 0) x := by
    change A (fderiv ℝ (newtonPotential w) x) = _
    rw [newton_fderiv_source hw hs x, map_smul,
      ← A.integral_comp_comm (fderiv_source_integrable hw hs x)]
    simp only [newtonPotential, map_smul]
    rfl
  funext x
  have hx := congrArg (fun a : Space => a 0) (h x)
  simpa [T, PiLp.smul_apply] using hx

private theorem sum_cross_cross_basis (z : Space) :
    (∑ j : Fin 3, cartesianCrossCLM (e j) (cartesianCrossCLM (e j) z)) = (-2 : ℝ) • z := by
  ext i
  rw [Fin.sum_univ_three]
  fin_cases i <;> simp [cartesianCrossCLM_apply, cartesianCross, crossProduct, PiLp.add_apply,
    PiLp.smul_apply] <;> ring

/-- Biot–Savart convolution with the Newtonian normalization used in the velocity. -/
def divCurlBiotSavart (w : Space → Space) (x : Space) : Space :=
  Cₙ • ∫ y, biotIntegrand w x y

private theorem coordinateDerivative_divPotential {d : Space → ℝ} (hd : Continuous d)
    (hs : HasCompactSupport d) (x : Space) (i : Fin 3) :
    coordinateDerivative i (fun y => newtonPotential (fun z => d z • e 0) y 0) x =
      ((1/2 : ℝ) • ∑ j : Fin 3, cartesianCrossCLM (e j)
        (divCurlBiotSavart (fun z => d z • e j) x)) i := by
  let w (j : Fin 3) (y : Space) := d y • e j
  let Q (j : Fin 3) := cartesianCrossCLM (e j)
  let K (y : Space) := newtonGradientKernel (x-y)
  let p := EuclideanSpace.proj (𝕜 := ℝ) i
  let p₀ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)
  have hw (j : Fin 3) : Continuous (w j) := hd.smul continuous_const
  have hsw (j : Fin 3) : HasCompactSupport (w j) :=
    hs.comp_left (g := fun a : ℝ => a • e j) (zero_smul _ _)
  have hi (j : Fin 3) := biotIntegrand_integrable (hw j) (hsw j) x
  have hBiot (j : Fin 3) (y : Space) : biotIntegrand (w j) x y = d y • Q j (K y) := by
    change (‖x-y‖^3)⁻¹ • cartesianCrossCLM (d y • e j) (x-y) =
      d y • cartesianCrossCLM (e j) ((‖x-y‖^3)⁻¹ • (x-y))
    rw [map_smul, ContinuousLinearMap.smul_apply, map_smul, smul_comm]
  have hsum : (∑ j : Fin 3, Q j (divCurlBiotSavart (w j) x)) =
      Cₙ • ∫ y, (-2 : ℝ) • (d y • K y) := by
    simp only [divCurlBiotSavart, map_smul, ← (Q _).integral_comp_comm (hi _), ← Finset.smul_sum]
    rw [← integral_finset_sum Finset.univ (fun j _ => (Q j).integrable_comp (hi j))]
    congr 1
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun y => by
      simp only [hBiot, map_smul, ← Finset.smul_sum]
      rw [show (∑ j : Fin 3, Q j (Q j (K y))) = (-2 : ℝ) • K y from sum_cross_cross_basis (K y),
        smul_comm (d y) (-2 : ℝ)]
  have hdp : fderiv ℝ (newtonPotential (w 0)) x =
      Cₙ • ∫ y, (-(innerSL ℝ (K y))).smulRight (w 0 y) :=
    (newtonPotential_hasFDerivAt (hw 0) (hsw 0) x).fderiv
  have hInt : Integrable (fun y => (-(innerSL ℝ (K y))).smulRight (w 0 y)) := by
    let A : Space →L[ℝ] (Space →L[ℝ] ℝ) := -(innerSL ℝ)
    have hK : LocallyIntegrable (A ∘ newtonGradientKernel) volume := by
      apply (locallyIntegrable_newtonGradientKernel.smul ‖A‖).mono
      · exact A.continuous.comp_aestronglyMeasurable
          locallyIntegrable_newtonGradientKernel.aestronglyMeasurable
      · refine Filter.Eventually.of_forall fun z => ?_
        rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg (norm_nonneg A)]
        exact A.le_opNorm (newtonGradientKernel z)
    exact (hsw 0).convolutionExists_left (smulRightL ℝ Space Space).flip (hw 0) hK x
  have hKint : Integrable (fun y => d y • K y) :=
    hs.convolutionExists_left (lsmul ℝ ℝ) hd locallyIntegrable_newtonGradientKernel x
  have heval (z : Space) : inner ℝ z (e i) = z i := by
    simpa using EuclideanSpace.inner_single_right (𝕜 := ℝ) i 1 z
  rw [projected_derivative (newtonPotential_contDiff_one (hw 0) (hsw 0)), hdp, hsum]
  change p₀ ((Cₙ • ∫ y, (-(innerSL ℝ (K y))).smulRight (w 0 y)) (e i)) =
    p ((1/2 : ℝ) • Cₙ • ∫ y, (-2 : ℝ) • (d y • K y))
  have hproj₀ := p₀.integral_comp_comm ((apply ℝ Space (e i)).integrable_comp hInt)
  change (∫ y, p₀ (((-(innerSL ℝ (K y))).smulRight (w 0 y)) (e i))) =
    p₀ (∫ y, ((-(innerSL ℝ (K y))).smulRight (w 0 y)) (e i)) at hproj₀
  have hproj := p.integral_comp_comm (hKint.smul (-2 : ℝ))
  change (∫ y, p ((-2 : ℝ) • d y • K y)) = p (∫ y, (-2 : ℝ) • d y • K y) at hproj
  rw [ContinuousLinearMap.smul_apply, integral_apply hInt,
    map_smul, ← hproj₀, map_smul, map_smul, ← hproj]
  simp only [← integral_smul]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun y => by
    simp [p, p₀, PiLp.smul_apply, smulRight_apply, heval, w]
    ring

/-- A continuously differentiable field with compact support is recovered from its
curl and divergence. The scalar divergence term uses three copies of the same
Biot–Savart kernel applied to the scalar source times the coordinate vectors. -/
theorem divCurlBiotSavart_reconstruct {w : Space → Space} (hw : ContDiff ℝ 1 w)
    (hs : HasCompactSupport w) :
    w = fun x => divCurlBiotSavart (velocityCurl w) x -
      (1/2 : ℝ) • ∑ j : Fin 3, cartesianCrossCLM (e j)
        (divCurlBiotSavart (fun y => (fderiv ℝ w y).trace ℝ Space • e j) x) := by
  have hCurlSupport : HasCompactSupport (velocityCurl w) :=
    (hs.fderiv ℝ).comp_left (map_zero curlOfGradient)
  have hCurlCont : Continuous (velocityCurl w) :=
    curlOfGradient.continuous.comp (hw.continuous_fderiv one_ne_zero)
  have hDivSupport : HasCompactSupport (divergence w) :=
    (hs.fderiv ℝ).comp_left (map_zero divCurlTrace)
  have hDivCont : Continuous (divergence w) :=
    divCurlTrace.continuous.comp (hw.continuous_fderiv one_ne_zero)
  funext x
  ext i
  have h := curl_curl_sub_grad_div (newton_contDiff_two hw hs) i x
  rw [newton_curl_eq_curl_source hw hs, newton_div_eq_div_source hw hs,
    velocityCurl_newtonPotential hCurlCont hCurlSupport, coordinateDerivative_divPotential hDivCont hDivSupport,
    congrFun (component_poisson hw hs i) x, neg_neg] at h
  exact h.symm

end
end EulerBlowup
