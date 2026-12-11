import EulerBlowup.NewtonLaplacian
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.MeasureTheory.Function.L2Space

/-! Scalar uniqueness for the weak Laplace equation with finite energy. -/
namespace EulerBlowup
open MeasureTheory Filter Set ContinuousLinearMap
open scoped Topology ContDiff Convolution

noncomputable section

private abbrev multiplication := ContinuousLinearMap.mul ℝ ℝ

private theorem recovery_coord_smooth {g : Space → ℝ} (hg : ContDiff ℝ ∞ g) (i : Fin 3) :
    ContDiff ℝ ∞ (coordinateDerivative i g) :=
  (hg.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

private theorem recovery_coord_convolution {f g : Space → ℝ}
    (hf : Continuous f) (hg : ContDiff ℝ ∞ g) (hs : HasCompactSupport g) (i : Fin 3) :
    coordinateDerivative i (f ⋆[multiplication, volume] g) =
      f ⋆[multiplication, volume] coordinateDerivative i g := by
  funext x
  have hg₁ : ContDiff ℝ 1 g := hg.of_le (by simp)
  rw [coordinateDerivative,
    (hs.hasFDerivAt_convolution_right multiplication hf.locallyIntegrable hg₁ x).fderiv,
    convolution_precompR_apply multiplication hf.locallyIntegrable (hs.fderiv ℝ)
      (hg₁.continuous_fderiv one_ne_zero)]
  rfl

private theorem recovery_coord_reflect {g : Space → ℝ} (hg : Differentiable ℝ g)
    (x : Space) (i : Fin 3) :
    coordinateDerivative i (fun y => g (x-y)) = fun y => -coordinateDerivative i g (x-y) := by
  funext y
  have hd := (hg (x-y)).hasFDerivAt.comp y
    ((hasFDerivAt_const x y).sub (hasFDerivAt_id y))
  change HasFDerivAt (fun t => g (x-t)) _ y at hd
  rw [coordinateDerivative,hd.fderiv]
  simp [coordinateDerivative]

private theorem recovery_laplacian_reflect {g : Space → ℝ} (hg : ContDiff ℝ ∞ g) (x y : Space) :
    cartesianLaplacian (fun z => g (x-z)) y = cartesianLaplacian g (x-y) := by
  unfold cartesianLaplacian
  apply Finset.sum_congr rfl
  intro i _
  have hi := recovery_coord_reflect (hg.differentiable (by simp)) x i
  have hd := recovery_coord_reflect ((recovery_coord_smooth hg i).differentiable (by simp)) x i
  rw [hi]
  change coordinateDerivative i (-(fun z => coordinateDerivative i g (x-z))) y = _
  rw [coordinateDerivative,fderiv_neg]
  change -coordinateDerivative i (fun z => coordinateDerivative i g (x-z)) y = _
  rw [hd,neg_neg]

private theorem recovery_convolution_harmonic {f g : Space → ℝ}
    (hf : Continuous f) (hg : ContDiff ℝ ∞ g) (hs : HasCompactSupport g)
    (hweak : ∀ ψ : Space → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      (∫ y, f y * cartesianLaplacian ψ y) = 0) (x : Space) :
    cartesianLaplacian (f ⋆[multiplication, volume] g) x = 0 := by
  let H := fun i : Fin 3 => fun y : Space =>
    f y * coordinateDerivative i (coordinateDerivative i g) (x-y)
  have hi (i : Fin 3) : Integrable (H i) := by
    change ConvolutionExistsAt f (coordinateDerivative i (coordinateDerivative i g))
      x multiplication volume
    exact ((hs.fderiv_apply ℝ (EuclideanSpace.single i 1)).fderiv_apply ℝ
      (EuclideanSpace.single i 1)).convolutionExists_right multiplication hf.locallyIntegrable
        (recovery_coord_smooth (recovery_coord_smooth hg i) i).continuous x
  have hsum : cartesianLaplacian (f ⋆[multiplication, volume] g) x =
      ∫ y, f y * cartesianLaplacian g (x-y) := by
    unfold cartesianLaplacian
    simp_rw [Finset.mul_sum]
    rw [integral_finset_sum _ (fun i _ => hi i)]
    apply Finset.sum_congr rfl
    intro i _
    rw [recovery_coord_convolution hf hg hs i,
      recovery_coord_convolution hf (recovery_coord_smooth hg i) (hs.fderiv_apply ℝ _) i,
      convolution_def]
    rfl
  rw [hsum]
  let ψ := fun y => g (x-y)
  have hψ : ContDiff ℝ ∞ ψ := hg.comp (contDiff_const.sub contDiff_id)
  have hψs : HasCompactSupport ψ := hs.comp_homeomorph (Homeomorph.subLeft x)
  simpa only [ψ,recovery_laplacian_reflect hg] using hweak ψ hψ hψs

private theorem recovery_tail_sq {f : Space → ℝ} (hf : Continuous f)
    (h₂ : Integrable (fun x => f x ^ 2)) :
    Tendsto (fun n : ℕ => ∫ x, if (n:ℝ) < ‖x‖ then (f x)^2 else 0) atTop (𝓝 0) := by
  suffices h : Tendsto (fun n : ℕ => ∫ x, if (n:ℝ) < ‖x‖ then (f x)^2 else 0)
      atTop (𝓝 (∫ _ : Space, (0:ℝ))) by simpa only [integral_zero] using h
  apply tendsto_integral_of_dominated_convergence (fun x => f x^2)
  · intro n
    exact (Measurable.ite (isOpen_lt continuous_const continuous_norm).measurableSet
      (hf.measurable.pow_const _) measurable_const).aestronglyMeasurable
  · exact h₂
  · intro n
    exact Eventually.of_forall fun x => by
      split
      · rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (f x))]
      · rw [norm_zero]
        exact sq_nonneg _
  · apply Eventually.of_forall
    intro x
    obtain ⟨n,hn⟩ := exists_nat_ge ‖x‖
    have htail : (fun k : ℕ => if (k:ℝ) < ‖x‖ then (f x)^2 else 0) =ᶠ[atTop] fun _ => 0 := by
      filter_upwards [eventually_ge_atTop n] with k hk
      exact if_neg (not_lt.mpr (hn.trans (Nat.cast_le.mpr hk)))
    exact tendsto_const_nhds.congr' htail.symm

private theorem recovery_convolution_small {f g : Space → ℝ} (hf : Continuous f)
    (hg : Continuous g) (hs : HasCompactSupport g) (h₂ : Integrable (fun x => (f x)^2))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, ∀ x : Space, R < ‖x‖ → ‖(f ⋆[multiplication, volume] g) x‖ < ε := by
  let J := ∫ z, (g z)^2
  have hJ : 0 ≤ J := integral_nonneg (fun _ => sq_nonneg _)
  let δ := ε/(J+1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hδJ : δ*J ≤ ε := by
    have hδE : δ*(J+1) = ε := div_mul_cancel₀ _ (by positivity)
    nlinarith
  have hv : ∀ᶠ n : ℕ in atTop, (∫ z, if (n:ℝ) < ‖z‖ then (f z)^2 else 0) < ε*δ :=
    (recovery_tail_sq hf h₂).eventually (gt_mem_nhds (mul_pos hε hδ))
  obtain ⟨R,hR⟩ := hv.exists
  obtain ⟨M,hM⟩ := hs.isCompact.exists_bound_of_continuousOn continuous_id.continuousOn
  refine ⟨(R:ℝ)+M,fun x hx => ?_⟩
  let F := fun y : Space => if (R:ℝ) < ‖y‖ then (f y)^2 else 0
  have hF : Integrable F := by
    change Integrable (({y : Space | (R:ℝ) < ‖y‖}).indicator (fun y => (f y)^2))
    exact h₂.indicator (isOpen_lt continuous_const continuous_norm).measurableSet
  have hG : Integrable (fun y => (g (x-y))^2) :=
    ((hg.pow 2).integrable_of_hasCompactSupport
      (by simpa only [pow_two] using (hs.mul_left (f := g)))).comp_sub_left x
  have hmajor (y : Space) : ‖f y*g (x-y)‖ ≤ (δ⁻¹*F y+δ*(g (x-y))^2)/2 := by
    by_cases hy : (R:ℝ) < ‖y‖
    · rw [show F y = (f y)^2 from if_pos hy,Real.norm_eq_abs,abs_mul]
      have he := sq_nonneg (|f y|-δ*|g (x-y)|)
      have zz : (|f y| * |g (x-y)| * 2)*δ ≤ (f y)^2+δ^2*(g (x-y))^2 :=
        by nlinarith only [he,sq_abs (f y),sq_abs (g (x-y))]
      apply (le_div_iff₀ (by norm_num : (0:ℝ)<2)).mpr
      exact ((le_div_iff₀ hδ).mpr zz).trans_eq (by field_simp [hδ.ne'])
    · have hzero : g (x-y) = 0 := by
        by_contra hn
        have hb := hM (x-y) ((subset_tsupport _) hn)
        have hxy := norm_add_le (x-y) y
        rw [sub_add_cancel] at hxy
        exact hx.not_ge (hxy.trans (add_le_add hb (le_of_not_gt hy)) |>.trans_eq (add_comm ..))
      simp [F,hy,hzero]
  rw [convolution_def]
  change ‖∫ y, f y*g (x-y)‖ < ε
  refine (norm_integral_le_of_norm_le
    (((hF.const_mul _).add (hG.const_mul _)).div_const 2)
    (Eventually.of_forall hmajor)).trans_lt ?_
  have hGI : (∫ y, (g (x-y))^2) = J :=
    integral_sub_left_eq_self (fun y => (g y)^2) volume x
  have hF' : δ⁻¹*(∫ y, F y) < ε := by
    rw [← div_eq_inv_mul]
    exact (div_lt_iff₀ hδ).2 hR
  simp only [Pi.add_apply]
  rw [integral_div,integral_add (hF.const_mul _) (hG.const_mul _),
    integral_const_mul,integral_const_mul,hGI]
  linarith only [hF',hδJ]

private def recoveryPositiveSquare (t : ℝ) : ℝ := (max t 0)^2

private theorem recoveryPositiveSquare_hasDerivAt (t : ℝ) :
    HasDerivAt recoveryPositiveSquare (2*max t 0) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [max_eq_right ht.le,mul_zero]
    apply (hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds ht] with s hs
    simp only [recoveryPositiveSquare,max_eq_right hs.le,zero_pow (by decide : 2 ≠ 0)]
  · rw [max_self,mul_zero,hasDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [Metric.ball_mem_nhds (0:ℝ) hc] with s hs
    have hs' : |s| ≤ c := (by simpa only [Metric.mem_ball,dist_zero_right,Real.norm_eq_abs] using hs : |s| < c).le
    have hm : max s 0 ≤ |s| := max_le (le_abs_self _) (abs_nonneg _)
    have hsq : (max s 0)^2 ≤ |s|^2 := pow_le_pow_left₀ (le_max_right _ _) hm 2
    simp only [recoveryPositiveSquare,max_self,zero_pow (by decide : 2 ≠ 0),sub_zero,
      smul_zero,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (max s 0))]
    exact hsq.trans (by simpa only [pow_two] using mul_le_mul_of_nonneg_right hs' (abs_nonneg s))
  · rw [max_eq_left ht.le]
    have hd := (hasDerivAt_id t).pow 2
    apply (by simpa using hd : HasDerivAt (fun s : ℝ => s^2) (2*t) t).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds ht] with s hs
    exact congrArg (· ^ 2) (max_eq_left hs.le)

private theorem recoveryPositiveSquare_contDiff : ContDiff ℝ 1 recoveryPositiveSquare := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t => (recoveryPositiveSquare_hasDerivAt t).differentiableAt,?_⟩
  have hd : deriv recoveryPositiveSquare = fun x => 2*max x 0 :=
    funext (fun x => (recoveryPositiveSquare_hasDerivAt x).deriv)
  rw [hd]
  exact (continuous_id.max continuous_const).const_mul 2

private theorem recovery_harmonic_nonpos {g : Space → ℝ}
    (hg : ContDiff ℝ ∞ g) (hLap : ∀ x, cartesianLaplacian g x = 0)
    (hsmall : ∀ ε > 0, ∃ R : ℝ, ∀ x : Space, R < ‖x‖ → ‖g x‖ < ε) :
    ∀ x, g x ≤ 0 := by
  intro a
  by_contra! ha
  let c := g a/2
  have hc : 0 < c := half_pos ha
  let test := fun y => recoveryPositiveSquare (g y-c)
  have ht (y : Space) : HasFDerivAt test ((2*max (g y-c) 0) • fderiv ℝ g y) y := by
    exact (recoveryPositiveSquare_hasDerivAt (g y-c)).comp_hasFDerivAt y
      ((hg.differentiable (by simp) y).hasFDerivAt.sub_const c)
  have htc : ContDiff ℝ 1 test := recoveryPositiveSquare_contDiff.comp ((hg.of_le (by simp)).sub contDiff_const)
  obtain ⟨R,hR⟩ := hsmall c hc
  have hts : HasCompactSupport test := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:Space) R)
    intro y hy
    by_contra hn
    have hb : R < ‖y‖ := by
      rw [Metric.mem_closedBall,dist_zero_right,not_le] at hn
      exact hn
    have hlt : g y < c := (le_abs_self _).trans_lt (by simpa only [Real.norm_eq_abs] using hR y hb)
    apply hy
    simp [test,recoveryPositiveSquare,max_eq_right (sub_nonpos.mpr hlt.le)]
  let E := fun (i : Fin 3) (y : Space) => (2*max (g y-c) 0)*(coordinateDerivative i g y)^2
  have heq (i : Fin 3) (y : Space) :
      coordinateDerivative i g y*coordinateDerivative i test y = E i y := by
    rw [show coordinateDerivative i test y = _ from congrArg (fun (d : Space →L[ℝ] ℝ) =>
      d (EuclideanSpace.single i 1)) (ht y).fderiv]
    simp [E,coordinateDerivative,smul_eq_mul]
    ring
  have hgi (i : Fin 3) : ContDiff ℝ 1 (coordinateDerivative i g) :=
    (recovery_coord_smooth hg i).of_le (by simp)
  have hI (i : Fin 3) : Integrable (fun y => coordinateDerivative i (coordinateDerivative i g) y * test y) :=
    (((hgi i).continuous_fderiv one_ne_zero |>.clm_apply continuous_const).mul
      htc.continuous).integrable_of_hasCompactSupport hts.mul_left
  have hEi (i : Fin 3) : Integrable (E i) := by
    have he : E i = fun y => coordinateDerivative i g y*coordinateDerivative i test y :=
      funext (fun y => (heq i y).symm)
    rw [he]
    exact ((hgi i).continuous.mul
      (htc.continuous_fderiv one_ne_zero |>.clm_apply continuous_const)).integrable_of_hasCompactSupport
        (hts.fderiv_apply ℝ (EuclideanSpace.single i 1)).mul_left
  have hnonneg (i : Fin 3) (y : Space) : 0 ≤ E i y :=
    mul_nonneg (mul_nonneg (by norm_num) (le_max_right ..)) (sq_nonneg _)
  have hsum : ∑ i : Fin 3, (∫ y, E i y) = 0 := by
    have h (i : Fin 3) : (∫ y, E i y) = -∫ y, coordinateDerivative i (coordinateDerivative i g) y*test y := by
      simpa only [heq] using integral_mul_coord (hgi i) htc hts i
    rw [Finset.sum_congr rfl (fun i _ => h i),Finset.sum_neg_distrib,
      ← integral_finset_sum _ (fun i _ => hI i)]
    simp_rw [← Finset.sum_mul]
    change -(∫ y, cartesianLaplacian g y*test y) = 0
    simp only [hLap,zero_mul,integral_zero,neg_zero]
  have hzero (i : Fin 3) (y : Space) : E i y = 0 := by
    have hInt : (∫ y, E i y) = 0 := le_antisymm (hsum ▸ Finset.single_le_sum
      (f := fun j => ∫ y, E j y) (fun j _ => integral_nonneg (hnonneg j)) (Finset.mem_univ i))
      (integral_nonneg (hnonneg i))
    have hae := (integral_eq_zero_iff_of_nonneg (hnonneg i) (hEi i)).mp hInt
    have hC : Continuous (E i) := ((hg.continuous.sub continuous_const).max continuous_const
      |>.const_mul 2).mul ((hgi i).continuous.pow 2)
    exact congrFun (Measure.eq_of_ae_eq hae hC continuous_const) y
  have hdt (y : Space) : fderiv ℝ test y = 0 := by
    by_cases hy : max (g y-c) 0 = 0
    · rw [(ht y).fderiv,hy,mul_zero,zero_smul]
    · have hp : 0 < 2*max (g y-c) 0 :=
        mul_pos (by norm_num) ((le_max_right _ _).lt_of_ne' hy)
      have hcoeff (i : Fin 3) : coordinateDerivative i g y = 0 :=
        sq_eq_zero_iff.mp ((mul_eq_zero.mp (hzero i y)).resolve_left hp.ne')
      have hD : fderiv ℝ g y = 0 := by
        ext v
        have hv := (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr v
        rw [← hv,map_sum]
        simp only [EuclideanSpace.basisFun_repr,
          EuclideanSpace.basisFun_apply,map_smul,smul_eq_mul,zero_apply]
        exact Finset.sum_eq_zero (fun i _ => mul_eq_zero_of_right _ (hcoeff i))
      rw [(ht y).fderiv,hD,smul_zero]
  obtain ⟨K,hK⟩ := exists_gt (max R 0)
  let y : Space := EuclideanSpace.single 0 K
  have hyR : R < ‖y‖ := by
    rw [show ‖y‖ = |K| by simp [y],abs_of_pos ((le_max_right ..).trans_lt hK)]
    exact (le_max_left ..).trans_lt hK
  have hy0 : test y = 0 := by
    have hh : g y ≤ c := ((le_abs_self _).trans_lt (by simpa only [Real.norm_eq_abs] using hR y hyR)).le
    simp [test,recoveryPositiveSquare,max_eq_right (sub_nonpos.mpr hh)]
  have he : test = fun _ => (0:ℝ) :=
    eq_of_fderiv_eq (htc.differentiable one_ne_zero) (differentiable_const (c := (0:ℝ)))
      (fun x => (hdt x).trans (fderiv_const_apply _).symm) y hy0
  have htpos : 0 < test a := by
    change 0 < (max (g a-c) 0)^2
    rw [max_eq_left (by dsimp [c]; linarith)]
    exact sq_pos_of_pos (by dsimp [c]; linarith)
  exact htpos.ne' (congrFun he a)

private theorem recovery_harmonic_eq_zero {g : Space → ℝ} (hg : ContDiff ℝ ∞ g)
    (hLap : ∀ x, cartesianLaplacian g x = 0)
    (hsmall : ∀ ε > 0, ∃ R : ℝ, ∀ x : Space, R < ‖x‖ → ‖g x‖ < ε) : g = 0 := by
  have hn (x : Space) : cartesianLaplacian (-g) x = 0 := by
    have h (i : Fin 3) (f : Space → ℝ) :
        coordinateDerivative i (-f) = -coordinateDerivative i f := by
      funext y
      simp [coordinateDerivative,fderiv_neg]
    unfold cartesianLaplacian
    simp_rw [h,Pi.neg_apply]
    rw [Finset.sum_neg_distrib]
    change -(cartesianLaplacian g x) = 0
    rw [hLap,neg_zero]
  have hnsmall : ∀ ε > 0, ∃ R : ℝ, ∀ x : Space, R < ‖x‖ → ‖(-g) x‖ < ε := by
    simpa only [Pi.neg_apply,norm_neg] using hsmall
  have h₁ := recovery_harmonic_nonpos hg hLap hsmall
  have h₂ := recovery_harmonic_nonpos hg.neg hn hnsmall
  funext x
  change g x = 0
  exact le_antisymm (h₁ x) (by have hh := h₂ x; change -g x ≤ 0 at hh; linarith)

/-- A continuous real-valued weakly harmonic function of finite energy is zero. -/
theorem weaklyHarmonic_eq_zero_of_memLp_two {f : Space → ℝ} (hf : Continuous f)
    (h₂ : MemLp f 2 volume)
    (hweak : ∀ ψ : Space → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      (∫ y, f y * cartesianLaplacian ψ y) = 0) : f = 0 := by
  have hfi : Integrable (fun x => (f x)^2) := by
    simpa only [Real.norm_eq_abs,sq_abs] using
      (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp h₂
  let δ := fun n : ℕ => 1/(n+1:ℝ)
  have hδ (n : ℕ) : 0 < δ n := by dsimp [δ]; positivity
  let φ : ℕ → ContDiffBump (0:Space) := fun n =>
    ⟨δ n/2,δ n,half_pos (hδ n),half_lt_self (hδ n)⟩
  have ht : Tendsto (fun n => (φ n).rOut) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have he (n : ℕ) : ((φ n).normed volume ⋆[lsmul ℝ ℝ,volume] f) = 0 := by
    have hswap : ((φ n).normed volume ⋆[lsmul ℝ ℝ,volume] f) =
        f ⋆[multiplication,volume] (φ n).normed volume := by
      rw [← convolution_flip]
      congr 1
      ext
      exact mul_comm _ _
    rw [hswap]
    have hs : HasCompactSupport ((φ n).normed volume) := (φ n).hasCompactSupport_normed
    have hg : ContDiff ℝ ∞ ((φ n).normed volume) := (φ n).contDiff_normed
    have hC := hs.contDiff_convolution_right multiplication (μ := volume)
      hf.locallyIntegrable hg
    exact recovery_harmonic_eq_zero hC
      (recovery_convolution_harmonic hf hg hs hweak)
      (fun _ hε => recovery_convolution_small hf hg.continuous hs hfi hε)
  funext x
  have h := ContDiffBump.convolution_tendsto_right_of_continuous (μ := volume) ht hf x
  simp_rw [he,Pi.zero_apply] at h
  exact tendsto_nhds_unique h tendsto_const_nhds

end
end EulerBlowup
