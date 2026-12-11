import EulerBlowup.NewtonDerivative
import EulerBlowup.NewtonMass
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-! The Newtonian fundamental solution of the negative Laplacian in three dimensions. -/

namespace EulerBlowup
open MeasureTheory Filter Set ContinuousLinearMap
open scoped Topology
noncomputable section

def coordinateDerivative (i : Fin 3) (f : Space → ℝ) (x : Space) : ℝ :=
  fderiv ℝ f x (EuclideanSpace.single i 1)

def cartesianLaplacian (f : Space → ℝ) (x : Space) : ℝ :=
  ∑ i, coordinateDerivative i (coordinateDerivative i f) x

private theorem coord_contDiff_one {f : Space → ℝ} (hf : ContDiff ℝ 2 f) (i : Fin 3) :
    ContDiff ℝ 1 (coordinateDerivative i f) :=
  (hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

private theorem coord_continuous {f : Space → ℝ} (hf : ContDiff ℝ 1 f) (i : Fin 3) :
    Continuous (coordinateDerivative i f) :=
  (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const

theorem integral_mul_coord {f g : Space → ℝ} (hf : ContDiff ℝ 1 f)
    (hg : ContDiff ℝ 1 g) (hs : HasCompactSupport g) (i : Fin 3) :
    ∫ z, f z * coordinateDerivative i g z = -∫ z, coordinateDerivative i f z * g z := by
  apply integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
  · exact ((coord_continuous hf i).mul hg.continuous).integrable_of_hasCompactSupport hs.mul_left
  · exact (hf.continuous.mul (coord_continuous hg i)).integrable_of_hasCompactSupport
      (hs.fderiv_apply ℝ (EuclideanSpace.single i 1)).mul_left
  · exact (hf.continuous.mul hg.continuous).integrable_of_hasCompactSupport hs.mul_left
  · exact fun x _ => (hf.differentiable one_ne_zero x)
  · exact fun x _ => (hg.differentiable one_ne_zero x)

theorem integral_mul_laplacian {f g : Space → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hs : HasCompactSupport g) :
    ∫ z, f z * cartesianLaplacian g z = ∫ z, cartesianLaplacian f z * g z := by
  have h₁ (i : Fin 3) := integral_mul_coord (hf.of_le (by norm_num)) (coord_contDiff_one hg i)
    (hs.fderiv_apply ℝ (EuclideanSpace.single i 1)) i
  have h₂ (i : Fin 3) := integral_mul_coord (coord_contDiff_one hf i) (hg.of_le (by norm_num)) hs i
  simp only [cartesianLaplacian, Finset.mul_sum, Finset.sum_mul]
  rw [integral_finset_sum, integral_finset_sum]
  · apply Finset.sum_congr rfl
    intro i _
    rw [h₁, h₂, neg_neg]
  · intro i _
    exact ((coord_continuous (coord_contDiff_one hf i) i).mul hg.continuous).integrable_of_hasCompactSupport hs.mul_left
  · intro i _
    exact (hf.continuous.mul (coord_continuous (coord_contDiff_one hg i) i)).integrable_of_hasCompactSupport
      ((hs.fderiv_apply ℝ (EuclideanSpace.single i 1)).fderiv_apply ℝ (EuclideanSpace.single i 1)).mul_left

private theorem regularizedDistance_smooth {e : ℝ} (he : 0 < e) :
    ContDiff ℝ 2 (regularizedInverseDistance e) := by
  unfold regularizedInverseDistance regularizedRadius
  exact (((contDiff_norm_sq ℝ).add contDiff_const).sqrt (fun _ => by positivity)).inv (fun _ => by positivity)

private theorem coord_regularizedDistance {e : ℝ} (he : 0 < e) (i : Fin 3) (x : Space) :
    coordinateDerivative i (regularizedInverseDistance e) x = -x i / (regularizedRadius e x)^3 := by
  rw [coordinateDerivative, (regularizedInverseDistance_hasFDerivAt he x).fderiv]
  change (-(regularizedRadius e x ^ 3)⁻¹) * (inner ℝ x (EuclideanSpace.single i 1)) = _
  rw [show inner ℝ x (EuclideanSpace.single i 1) = x i by
    simpa using EuclideanSpace.inner_single_right (𝕜 := ℝ) i 1 x]
  ring

private theorem coord_twice_regularizedDistance {e : ℝ} (he : 0 < e) (i : Fin 3) (x : Space) :
    coordinateDerivative i (coordinateDerivative i (regularizedInverseDistance e)) x =
      -(regularizedRadius e x ^ 3)⁻¹ + 3 * (x i)^2 / regularizedRadius e x ^ 5 := by
  rw [funext (coord_regularizedDistance he i)]
  have hs : 0 < regularizedRadius e x := Real.sqrt_pos.2 (by positivity)
  have hd := ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt (x := x)).neg.mul
    ((regularizedInverseDistance_hasFDerivAt he x).pow 3)
  have hfun : (fun z : Space => -z i / regularizedRadius e z ^ 3) =
      (-(EuclideanSpace.proj (𝕜 := ℝ) i : Space → ℝ)) * (fun z => regularizedInverseDistance e z ^ 3) := by
    funext z
    simp [regularizedInverseDistance, div_eq_mul_inv]
  rw [coordinateDerivative, hfun, hd.fderiv]
  have hsingle : (innerSL ℝ x) (EuclideanSpace.single i (1:ℝ)) = x i := by
    simpa using EuclideanSpace.inner_single_right (𝕜 := ℝ) i 1 x
  simp [regularizedInverseDistanceD, regularizedInverseDistance, smul_apply, hsingle, smul_eq_mul]
  field_simp
  ring

theorem cartesianLaplacian_regularizedInverseDistance {e : ℝ} (he : 0 < e) (x : Space) :
    cartesianLaplacian (regularizedInverseDistance e) x = -newtonMassKernel e x := by
  simp only [cartesianLaplacian, coord_twice_regularizedDistance he, Fin.sum_univ_three]
  have hp : 0 < regularizedRadius e x := Real.sqrt_pos.2 (by positivity)
  have hs : regularizedRadius e x ^ 2 = ‖x‖^2 + e := Real.sq_sqrt (by positivity)
  have hn := EuclideanSpace.real_norm_sq_eq x
  rw [Fin.sum_univ_three] at hn
  change _ = -(3*e / regularizedRadius e x ^ 5)
  field_simp
  nlinarith

private theorem laplacian_continuous {ψ : Space → ℝ} (hψ : ContDiff ℝ 2 ψ) :
    Continuous (cartesianLaplacian ψ) :=
  continuous_finset_sum _ (fun i _ => coord_continuous (coord_contDiff_one hψ i) i)

private theorem laplacian_compactlySupported {ψ : Space → ℝ} (hs : HasCompactSupport ψ) :
    HasCompactSupport (cartesianLaplacian ψ) := by
  have h (i : Fin 3) : HasCompactSupport (coordinateDerivative i (coordinateDerivative i ψ)) :=
    (hs.fderiv_apply ℝ (EuclideanSpace.single i 1)).fderiv_apply ℝ (EuclideanSpace.single i 1)
  unfold cartesianLaplacian
  simp_rw [Fin.sum_univ_three]
  exact ((h 0).add (h 1)).add (h 2)

/-- The inverse distance, divided by four pi, is the fundamental solution of −Δ. -/
theorem inverseDistance_fundamental_solution {ψ : Space → ℝ} (hψ : ContDiff ℝ 2 ψ)
    (hs : HasCompactSupport ψ) :
    (∫ z : Space, ‖z‖⁻¹ * cartesianLaplacian ψ z) = -(4 * Real.pi) * ψ 0 := by
  let δ := fun n : ℕ => 1 / (n+1 : ℝ)
  have hp (n) : 0 < δ n := by dsimp [δ]; positivity
  have ht : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let f := cartesianLaplacian ψ
  have hfc : Continuous f := laplacian_continuous hψ
  have hfs : HasCompactSupport f := laplacian_compactlySupported hs
  have hfi : Integrable (fun z => ‖z‖⁻¹ * ‖f z‖) volume :=
    locallyIntegrable_inverse_norm.integrable_smul_right_of_hasCompactSupport hfc.norm hfs.norm
  have hk (n) : Continuous (regularizedInverseDistance ((δ n)^2)) :=
    (regularizedDistance_smooth (sq_pos_of_pos (hp n))).continuous
  have h₁ := tendsto_integral_of_dominated_convergence (μ := volume) (fun z => ‖z‖⁻¹ * ‖f z‖)
    (F := fun n z => regularizedInverseDistance ((δ n)^2) z * f z) (f := fun z => ‖z‖⁻¹ * f z)
    (fun n => ((hk n).mul hfc).aestronglyMeasurable) hfi
    (fun n => (volume.ae_ne (0 : Space)).mono (fun z hz => by
      rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (by unfold regularizedInverseDistance regularizedRadius; positivity)]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      apply inv_anti₀ (norm_pos_iff.mpr hz)
      exact (Real.sqrt_sq (norm_nonneg z)).symm.trans_le (Real.sqrt_le_sqrt (by linarith [sq_nonneg (δ n)]))))
    ((volume.ae_ne (0 : Space)).mono (fun z hz => by
      have hr := (tendsto_const_nhds (x := ‖z‖^2)).add (ht.pow 2)
      simpa [regularizedInverseDistance, regularizedRadius] using
        (hr.sqrt.inv₀ (by simpa using hz)).mul_const (f z)))
  have ⟨M,hM⟩ := hs.exists_bound_of_continuous hψ.continuous
  have h₂ := newtonMassKernel_approximation (ω := fun y => ψ (-y))
    (hψ.continuous.comp continuous_neg) ⟨M,fun y => hM (-y)⟩ (0 : Space) hp ht
  simp only [zero_sub, neg_neg, neg_zero, smul_eq_mul] at h₂
  have heq (n : ℕ) : (∫ z, regularizedInverseDistance ((δ n)^2) z * f z) =
      -(∫ z, newtonMassKernel ((δ n)^2) z * ψ z) := by
    rw [integral_mul_laplacian (regularizedDistance_smooth (sq_pos_of_pos (hp n))) hψ hs]
    simp only [cartesianLaplacian_regularizedInverseDistance (sq_pos_of_pos (hp n)), neg_mul, integral_neg]
  simpa only [neg_mul] using tendsto_nhds_unique h₁ (h₂.neg.congr (fun n => (heq n).symm))

private theorem laplacian_translate {ψ : Space → ℝ} (hψ : ContDiff ℝ 2 ψ) (a x : Space) :
    cartesianLaplacian (fun y => ψ (y+a)) x = cartesianLaplacian ψ (x+a) := by
  have hcoord {g : Space → ℝ} (hg : Differentiable ℝ g) (i : Fin 3) (y : Space) :
      coordinateDerivative i (fun t => g (t+a)) y = coordinateDerivative i g (y+a) := by
    have h := (hg (y+a)).hasFDerivAt.comp y ((hasFDerivAt_id (𝕜 := ℝ) y).add_const a)
    change HasFDerivAt (fun t => g (t+a)) _ y at h
    simp [coordinateDerivative, h.fderiv]
  unfold cartesianLaplacian
  apply Finset.sum_congr rfl
  intro i _
  rw [funext (hcoord (hψ.differentiable (by norm_num)) i),
    hcoord ((coord_contDiff_one hψ i).differentiable one_ne_zero)]

private theorem integral_inverseDistance_shifted {ψ : Space → ℝ} (hψ : ContDiff ℝ 2 ψ)
    (hs : HasCompactSupport ψ) (y : Space) :
    (∫ x : Space, ‖x-y‖⁻¹ * cartesianLaplacian ψ x) = -(4*Real.pi)*ψ y := by
  have h := inverseDistance_fundamental_solution
    (ψ := fun z => ψ (z+y)) (hψ.comp (contDiff_id.add contDiff_const))
    (hs.comp_homeomorph (Homeomorph.addRight y))
  simp only [laplacian_translate hψ, zero_add] at h
  rw [← integral_add_right_eq_self (fun x : Space => ‖x-y‖⁻¹ * cartesianLaplacian ψ x) y]
  simpa only [add_sub_cancel_right] using h

/-- The negative Laplacian of the Newtonian vector potential equals its source
when tested against any compactly supported twice continuously differentiable scalar. -/
theorem newtonPotential_weak_poisson {ω : Space → Space} (hc : Continuous ω)
    (hs : HasCompactSupport ω) {ψ : Space → ℝ} (hψ : ContDiff ℝ 2 ψ) (ht : HasCompactSupport ψ) :
    (∫ x, cartesianLaplacian ψ x • newtonPotential ω x) = -∫ x, ψ x • ω x := by
  let g := cartesianLaplacian ψ
  have hg : Continuous g := laplacian_continuous hψ
  have hgs : HasCompactSupport g := laplacian_compactlySupported ht
  let H := fun y x : Space => (‖x-y‖⁻¹ * g x) • ω y
  have hi (y : Space) : Integrable (fun x => ‖x-y‖⁻¹ * g x) volume := by
    have h := hgs.convolutionExists_left (ContinuousLinearMap.mul ℝ ℝ).flip hg locallyIntegrable_inverse_norm y
    change Integrable (fun x => ‖y-x‖⁻¹ * g x) volume at h
    simpa only [norm_sub_rev y] using h
  have hpair : Integrable (Function.uncurry H) (volume.prod volume) := by
    have hm : Measurable (Function.uncurry H) :=
      (((continuous_snd.sub continuous_fst).norm.measurable.inv.mul (hg.measurable.comp measurable_snd)).smul
        (hc.measurable.comp measurable_fst))
    apply (integrable_prod_iff hm.aestronglyMeasurable).2
    refine ⟨.of_forall fun y => (hi y).smul_const (ω y), ?_⟩
    have hconv := hgs.norm.continuous_convolution_left (ContinuousLinearMap.mul ℝ ℝ).flip
      hg.norm locallyIntegrable_inverse_norm
    have hprod := (hconv.mul hc.norm).integrable_of_hasCompactSupport (μ := volume) hs.norm.mul_left
    apply hprod.congr (.of_forall fun y => ?_)
    change (∫ x, ‖y-x‖⁻¹ * ‖g x‖) * ‖ω y‖ = ∫ x, ‖H y x‖
    rw [← integral_mul_const]
    simp only [H, norm_smul, Real.norm_eq_abs, abs_mul, abs_inv, abs_norm]
    apply integral_congr_ae
    filter_upwards with x
    rw [norm_sub_rev y x]
  have hswap := integral_integral_swap (f := H) hpair
  have hA (y : Space) : (∫ x, H y x) = (-(4*Real.pi) * ψ y) • ω y := by
    rw [show (∫ x, H y x) = (∫ x, ‖x-y‖⁻¹ * g x) • ω y from integral_smul_const ..,
      integral_inverseDistance_shifted hψ ht]
  have hB (x : Space) : (∫ y, H y x) = g x • ∫ y, ‖x-y‖⁻¹ • ω y := by
    rw [← integral_smul]
    apply integral_congr_ae
    filter_upwards with y
    simp only [H, smul_smul, mul_comm]
  simp only [hA, hB, mul_smul, integral_smul] at hswap
  have hrewrite (x : Space) : g x • newtonPotential ω x =
      (4*Real.pi)⁻¹ • (g x • ∫ y, ‖x-y‖⁻¹ • ω y) := smul_comm ..
  change (∫ x, g x • newtonPotential ω x) = _
  simp_rw [hrewrite]
  rw [integral_smul, ← hswap, smul_smul]
  rw [show (4*Real.pi)⁻¹ * -(4*Real.pi) = -1 by field_simp, neg_one_smul]

end
end EulerBlowup
