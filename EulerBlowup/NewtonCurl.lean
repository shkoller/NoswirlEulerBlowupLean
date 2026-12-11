import EulerBlowup.NewtonLaplacian
import EulerBlowup.VorticityDivergence
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! Weak and classical div–curl recovery for the potential of the prescribed vorticity. -/

namespace EulerBlowup
open MeasureTheory Set ContinuousLinearMap
open scoped Topology ContDiff
noncomputable section

def componentPairing (v : Space → Space) (i : Fin 3) (ψ : Space → ℝ) :=
  ∫ x, v x i * ψ x

theorem derivative_component {v : Space → Space} (hv : ContDiff ℝ 1 v) (i j : Fin 3) (x : Space) :
    coordinateDerivative j (fun y => v y i) x = fderiv ℝ v x (EuclideanSpace.single j 1) i := by
  exact congrArg (fun d : Space →L[ℝ] ℝ => d (EuclideanSpace.single j 1))
    (((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x
      (hv.differentiable one_ne_zero x).hasFDerivAt).fderiv)

private theorem curl_components {v : Space → Space} (hv : ContDiff ℝ 1 v) (x : Space) (i : Fin 3) :
    velocityCurl v x i = coordinateDerivative (i+1) (fun y => v y (i+2)) x -
      coordinateDerivative (i+2) (fun y => v y (i+1)) x := by
  simp only [derivative_component hv]
  rfl

private theorem divergence_components {v : Space → Space} (hv : ContDiff ℝ 1 v) (x : Space) :
    LinearMap.trace ℝ Space (fderiv ℝ v x).toLinearMap =
      ∑ i : Fin 3, coordinateDerivative i (fun y => v y i) x := by
  rw [LinearMap.trace_eq_matrix_trace ℝ (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis]
  simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply, derivative_component hv]
  apply Finset.sum_congr rfl
  intro i _
  change _ = _
  rw [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
  rfl

private theorem continuous_componentDerivative {v : Space → Space} (hv : ContDiff ℝ 1 v) (i j : Fin 3) :
    Continuous (coordinateDerivative j (fun y => v y i)) :=
  ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hv).continuous_fderiv one_ne_zero |>.clm_apply continuous_const

private theorem integrable_componentDerivative_mul {v : Space → Space} (hv : ContDiff ℝ 1 v)
    (i j : Fin 3) {ψ : Space → ℝ} (hc : Continuous ψ) (hs : HasCompactSupport ψ) :
    Integrable (fun x => coordinateDerivative j (fun y => v y i) x * ψ x) volume :=
  ((continuous_componentDerivative hv i j).mul hc).integrable_of_hasCompactSupport hs.mul_left

theorem pair_curl {v : Space → Space} (hv : ContDiff ℝ 1 v) (i : Fin 3)
    {ψ : Space → ℝ} (hψ : ContDiff ℝ 1 ψ) (hs : HasCompactSupport ψ) :
    componentPairing (velocityCurl v) i ψ =
      componentPairing v (i+1) (coordinateDerivative (i+2) ψ) -
      componentPairing v (i+2) (coordinateDerivative (i+1) ψ) := by
  have h (l j : Fin 3) : (∫ z, v z l * coordinateDerivative j ψ z) =
      -∫ z, coordinateDerivative j (fun y => v y l) z * ψ z := integral_mul_coord
    ((EuclideanSpace.proj (𝕜 := ℝ) l).contDiff.comp hv) hψ hs j
  unfold componentPairing
  simp_rw [curl_components hv, sub_mul]
  rw [integral_sub (integrable_componentDerivative_mul hv _ _ hψ.continuous hs)
    (integrable_componentDerivative_mul hv _ _ hψ.continuous hs)]
  change _ = (∫ x, (fun y => v y (i+1)) x * coordinateDerivative (i+2) ψ x) - _
  rw [h, h]
  ring

private theorem pair_div {v : Space → Space} (hv : ContDiff ℝ 1 v)
    {ψ : Space → ℝ} (hψ : ContDiff ℝ 1 ψ) (hs : HasCompactSupport ψ) :
    (∫ x, (LinearMap.trace ℝ Space (fderiv ℝ v x).toLinearMap) * ψ x) =
      -∑ i : Fin 3, componentPairing v i (coordinateDerivative i ψ) := by
  simp_rw [divergence_components hv, Finset.sum_mul]
  rw [integral_finset_sum _ (fun i _ => integrable_componentDerivative_mul hv i i hψ.continuous hs),
    ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have h := integral_mul_coord ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hv) hψ hs i
  change _ = -(∫ z, ((EuclideanSpace.proj i) ∘ v) z * coordinateDerivative i ψ z)
  rw [h, neg_neg]
  rfl

theorem coord_smooth {ψ : Space → ℝ} (h : ContDiff ℝ ∞ ψ) (i : Fin 3) :
    ContDiff ℝ ∞ (coordinateDerivative i ψ) :=
  (h.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem coordinateDerivative_comm_smooth {ψ : Space → ℝ} (h : ContDiff ℝ ∞ ψ) (i j : Fin 3) :
    coordinateDerivative i (coordinateDerivative j ψ) = coordinateDerivative j (coordinateDerivative i ψ) := by
  funext x
  have hd (l : Fin 3) := (apply ℝ ℝ (EuclideanSpace.single l (1:ℝ))).hasFDerivAt.comp x
    ((h.fderiv_right (m := 1) (by exact WithTop.coe_le_coe.mpr le_top)).differentiable one_ne_zero x).hasFDerivAt
  have hs := h.contDiffAt.isSymmSndFDerivAt (x := x) (by simp only [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.mpr le_top)
  change _ = _
  unfold coordinateDerivative
  simp only [show (fun y => (fderiv ℝ ψ y) (EuclideanSpace.single j 1)) =
    (apply ℝ ℝ (EuclideanSpace.single j (1:ℝ))) ∘ fderiv ℝ ψ from rfl,
    show (fun y => (fderiv ℝ ψ y) (EuclideanSpace.single i 1)) =
    (apply ℝ ℝ (EuclideanSpace.single i (1:ℝ))) ∘ fderiv ℝ ψ from rfl,
    (hd j).fderiv, (hd i).fderiv]
  exact hs _ _

private theorem pairing_laplacian {v : Space → Space} (hv : Continuous v) (i : Fin 3)
    {ψ : Space → ℝ} (hψ : ContDiff ℝ ∞ ψ) (ht : HasCompactSupport ψ) :
    componentPairing v i (cartesianLaplacian ψ) =
      ∑ k : Fin 3, componentPairing v i (coordinateDerivative k (coordinateDerivative k ψ)) := by
  unfold componentPairing cartesianLaplacian
  simp_rw [Finset.mul_sum]
  apply integral_finset_sum
  intro k _
  exact (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hv).mul
    (coord_smooth (coord_smooth hψ k) k).continuous).integrable_of_hasCompactSupport
    ((ht.fderiv_apply ℝ (EuclideanSpace.single k 1)).fderiv_apply ℝ (EuclideanSpace.single k 1)).mul_left

private theorem weak_curl_curl {v : Space → Space} (hv : ContDiff ℝ 1 v)
    (hdiv : ∀ x, LinearMap.trace ℝ Space (fderiv ℝ v x).toLinearMap = 0)
    (i : Fin 3) {ψ : Space → ℝ} (hψ : ContDiff ℝ ∞ ψ) (ht : HasCompactSupport ψ) :
    componentPairing (velocityCurl v) (i+1) (coordinateDerivative (i+2) ψ) -
      componentPairing (velocityCurl v) (i+2) (coordinateDerivative (i+1) ψ) =
      -componentPairing v i (cartesianLaplacian ψ) := by
  have h (j l : Fin 3) := pair_curl hv l ((coord_smooth hψ j).of_le (by exact_mod_cast (show (1 : ℕ∞) ≤ ⊤ from le_top))) (ht.fderiv_apply ℝ (EuclideanSpace.single j 1))
  have hz := pair_div hv (ψ := coordinateDerivative i ψ)
    ((coord_smooth hψ i).of_le (by simp)) (ht.fderiv_apply ℝ (EuclideanSpace.single i 1))
  have hall (F : Fin 3 → ℝ) : ∑ k, F k = F i + F (i+1) + F (i+2) := by
    rw [Fin.sum_univ_three]
    fin_cases i
    · rfl
    · change F 0 + F 1 + F 2 = F 1 + F 2 + F 0
      ring
    · change F 0 + F 1 + F 2 = F 2 + F 0 + F 1
      ring
  simp only [hdiv, zero_mul, integral_zero, hall] at hz
  rw [h, h, pairing_laplacian hv.continuous i hψ ht, hall]
  rw [show i+1+1=i+2 by fin_cases i <;> rfl, show i+1+2=i by fin_cases i <;> rfl,
    show i+2+1=i by fin_cases i <;> rfl, show i+2+2=i+1 by fin_cases i <;> rfl,
    coordinateDerivative_comm_smooth hψ i (i+2), coordinateDerivative_comm_smooth hψ i (i+1)]
  linarith

private theorem integral_component {v : Space → Space} (hv : Continuous v) (i : Fin 3)
    {ψ : Space → ℝ} (hψ : Continuous ψ) (ht : HasCompactSupport ψ) :
    (∫ x, ψ x • v x) i = componentPairing v i ψ := by
  have hi := (hψ.smul hv).integrable_of_hasCompactSupport (μ := volume) ht.smul_right
  change (EuclideanSpace.proj (𝕜 := ℝ) i) _ = _
  rw [← (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm hi]
  unfold componentPairing
  apply integral_congr_ae
  filter_upwards with x
  exact mul_comm _ _

/-- Biot–Savart recovers the source as a weak curl for every continuous,
compact, weakly divergence-free source. -/
theorem newtonPotential_weak_curl_curl {w : Space → Space} (hc : Continuous w)
    (hs : HasCompactSupport w)
    (hsol : ∀ ψ : Space → ℝ, ContDiff ℝ 1 ψ → (∫ y, fderiv ℝ ψ y (w y)) = 0)
    (i : Fin 3) {ψ : Space → ℝ} (hψ : ContDiff ℝ ∞ ψ) (ht : HasCompactSupport ψ) :
    (∫ x, (velocityCurl (newtonPotential w) x) (i+1) * coordinateDerivative (i+2) ψ x) -
    (∫ x, (velocityCurl (newtonPotential w) x) (i+2) * coordinateDerivative (i+1) ψ x) =
      ∫ x, w x i * ψ x := by
  have h := weak_curl_curl (newtonPotential_contDiff_one hc hs)
    (newtonPotential_divergence_free hc hs hsol) i hψ ht
  apply h.trans
  have hp := congrArg (fun w : Space => w i) (newtonPotential_weak_poisson hc hs
    (hψ.of_le (by exact WithTop.coe_le_coe.mpr le_top)) ht)
  have hΔ : HasCompactSupport (cartesianLaplacian ψ) := by
    unfold cartesianLaplacian
    simp_rw [Fin.sum_univ_three]
    let hc (i : Fin 3) := (ht.fderiv_apply ℝ (EuclideanSpace.single i 1)).fderiv_apply ℝ (EuclideanSpace.single i 1)
    exact ((hc 0).add (hc 1)).add (hc 2)
  have hC : Continuous (cartesianLaplacian ψ) :=
    continuous_finset_sum _ (fun k _ => (coord_smooth (coord_smooth hψ k) k).continuous)
  change (∫ x, cartesianLaplacian ψ x • newtonPotential w x) i =
    -((∫ x, ψ x • w x) i) at hp
  rw [integral_component (newtonPotential_continuous hc hs) i hC hΔ,
    integral_component hc i hψ.continuous ht] at hp
  change _ = componentPairing w i ψ
  rw [hp, neg_neg]

/-- Pointwise recovery requires only one continuous derivative of the velocity. -/
theorem initialVelocity_curl_of_contDiff {α : ℝ} (χ : RingCutoff) (hα₀ : 0 < α) (hα : α < 1/3)
    (hu : ContDiff ℝ 1 (initialVelocity α χ)) :
    velocityCurl (initialVelocity α χ) = cartesianInitialVorticity α χ := by
  have hc := cartesianInitialVorticity_continuous χ hα₀ hα
  have hs := cartesianInitialVorticity_hasCompactSupport χ hα₀ hα
  have heq (i : Fin 3) : (fun x => velocityCurl (initialVelocity α χ) x i) =
      (fun x => cartesianInitialVorticity α χ x i) := by
    have hl : Continuous (fun x => velocityCurl (initialVelocity α χ) x i) :=
      ((continuous_componentDerivative hu _ _).sub (continuous_componentDerivative hu _ _)).congr
        (fun x => (curl_components hu x i).symm)
    have hr := (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hc
    apply Measure.eq_of_ae_eq (μ := volume) _ hl hr
    apply ae_eq_of_integral_contDiff_smul_eq hl.locallyIntegrable hr.locallyIntegrable
    intro ψ hψ ht
    have h := pair_curl hu i (hψ.of_le (by simp)) ht
    rw [initialVelocity_eq_curl_newtonPotential χ hα₀ hα] at h
    have h' := newtonPotential_weak_curl_curl hc hs
      (fun _ h => cartesianInitialVorticity_weakly_divergence_free χ hα₀ hα h) i hψ ht
    have hp := h.trans h'
    rw [← initialVelocity_eq_curl_newtonPotential χ hα₀ hα] at hp
    simpa only [componentPairing, smul_eq_mul, mul_comm] using hp
  funext x
  ext i
  exact congrFun (heq i) x

private theorem curl_weak_divergence {v : Space → Space} (hv : ContDiff ℝ 1 v)
    {ψ : Space → ℝ} (hψ : ContDiff ℝ ∞ ψ) (ht : HasCompactSupport ψ) :
    ∑ i : Fin 3, componentPairing (velocityCurl v) i (coordinateDerivative i ψ) = 0 := by
  have h (i : Fin 3) := pair_curl hv i
    ((coord_smooth hψ i).of_le (by exact WithTop.coe_le_coe.mpr le_top)) (ht.fderiv_apply ℝ (EuclideanSpace.single i 1))
  simp_rw [h, Fin.sum_univ_three]
  change (componentPairing v 1 (coordinateDerivative 2 (coordinateDerivative 0 ψ)) -
    componentPairing v 2 (coordinateDerivative 1 (coordinateDerivative 0 ψ))) +
    (componentPairing v 2 (coordinateDerivative 0 (coordinateDerivative 1 ψ)) -
    componentPairing v 0 (coordinateDerivative 2 (coordinateDerivative 1 ψ))) +
    (componentPairing v 0 (coordinateDerivative 1 (coordinateDerivative 2 ψ)) -
    componentPairing v 1 (coordinateDerivative 0 (coordinateDerivative 2 ψ))) = _
  rw [coordinateDerivative_comm_smooth hψ (0:Fin 3) 1, coordinateDerivative_comm_smooth hψ (0:Fin 3) 2,
    coordinateDerivative_comm_smooth hψ (1:Fin 3) 2]
  ring

/-- The divergence of a classical curl vanishes against a smooth compact test. -/
theorem velocityCurl_gradient_test_smooth {v : Space → Space} (hv : ContDiff ℝ 1 v)
    {ψ : Space → ℝ} (hψ : ContDiff ℝ ∞ ψ) (ht : HasCompactSupport ψ) :
    (∫ x, fderiv ℝ ψ x (velocityCurl v x))=0 := by
  let W := velocityCurl v
  have cw (i : Fin 3) : Continuous (fun x => W x i) := by
    simp only [W,curl_components hv]
    exact (continuous_componentDerivative hv (i+2) (i+1)).sub (continuous_componentDerivative hv (i+1) (i+2))
  have vec (x) : W x=∑ i : Fin 3, (W x i) • EuclideanSpace.single i (1:ℝ) := by
    ext k
    fin_cases k <;> simp [Fin.sum_univ_three]
  have h (x) : fderiv ℝ ψ x (W x)=∑ i : Fin 3, W x i * coordinateDerivative i ψ x := by
    nth_rw 1 [vec x]; simp only [map_sum,map_smul,smul_eq_mul,coordinateDerivative]
  change (∫ x, fderiv ℝ ψ x (W x))=0
  simp_rw [h]
  rw [integral_finset_sum]
  · exact curl_weak_divergence hv hψ ht
  · intro i _
    exact ((cw i).mul (coord_smooth hψ i).continuous).integrable_of_hasCompactSupport
      (ht.fderiv_apply ℝ (EuclideanSpace.single i 1)).mul_left

/-- A curl which is itself continuously differentiable has zero classical divergence. -/
theorem velocityCurl_divergence_free_of_contDiff {v : Space → Space}
    (hv : ContDiff ℝ 1 v) (hu : ContDiff ℝ 1 (velocityCurl v)) (x : Space) :
    LinearMap.trace ℝ Space (fderiv ℝ (velocityCurl v) x).toLinearMap = 0 := by
  let d := fun y => LinearMap.trace ℝ Space (fderiv ℝ (velocityCurl v) y).toLinearMap
  have hd : Continuous d := (continuous_finset_sum Finset.univ
    (fun i _ => continuous_componentDerivative hu i i)).congr (fun y => (divergence_components hu y).symm)
  have ha : ∀ᵐ y ∂volume, d y = 0 := by
    apply ae_eq_zero_of_integral_contDiff_smul_eq_zero hd.locallyIntegrable
    intro ψ hψ ht
    have h := pair_div hu (hψ.of_le (by simp)) ht
    simpa only [d, curl_weak_divergence hv hψ ht, neg_zero, smul_eq_mul, mul_comm] using h
  exact congrFun (Measure.eq_of_ae_eq ha hd continuous_const) x

theorem initialVelocity_divergence_of_contDiff {α : ℝ} (χ : RingCutoff) (hα₀ : 0 < α)
    (hα : α < 1/3) (hu : ContDiff ℝ 1 (initialVelocity α χ)) (x : Space) :
    LinearMap.trace ℝ Space (fderiv ℝ (initialVelocity α χ) x).toLinearMap = 0 := by
  rw [initialVelocity_eq_curl_newtonPotential χ hα₀ hα] at hu ⊢
  exact velocityCurl_divergence_free_of_contDiff
    (newtonPotential_contDiff_one (cartesianInitialVorticity_continuous χ hα₀ hα)
      (cartesianInitialVorticity_hasCompactSupport χ hα₀ hα)) hu x

/-- The components of a continuously differentiable curl-free, divergence-free
field are weakly harmonic. -/
theorem weak_laplacian_eq_zero_of_curl_div {v : Space → Space} (hv : ContDiff ℝ 1 v)
    (hdiv : ∀ x, LinearMap.trace ℝ Space (fderiv ℝ v x).toLinearMap = 0)
    (hcurl : velocityCurl v = 0) (i : Fin 3) {ψ : Space → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hs : HasCompactSupport ψ) :
    (∫ x, v x i * cartesianLaplacian ψ x) = 0 := by
  have h := weak_curl_curl hv hdiv i hψ hs
  rw [hcurl] at h
  simpa [componentPairing] using h.symm

end
end EulerBlowup
