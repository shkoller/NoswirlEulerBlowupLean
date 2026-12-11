import EulerBlowup.PicardJacobian
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! Time differentiation of Biot–Savart in the material coordinates of the Picard flow. -/

namespace EulerBlowup
open Set Filter MeasureTheory Metric ContinuousLinearMap
open scoped Topology BoundedContinuousFunction
noncomputable section

private abbrev separ {α : ℝ} (f : holderDisplacement α) (a b : Space) : Space :=
  (a-b) + (f.val.1 a-f.val.1 b)

/-- The two terms in the time derivative of the material Biot–Savart integrand. -/
def picardAccelerationIntegrand {α : ℝ} (ω : Space → Space) (f V : holderDisplacement α)
    (a b : Space) : Space :=
  cartesianCrossCLM (fderiv ℝ V.val.1 b (ω b)) (newtonGradientKernel (separ f a b)) +
    cartesianCrossCLM (ω b + fderiv ℝ f.val.1 b (ω b))
      (fderiv ℝ newtonGradientKernel (separ f a b) (V.val.1 a-V.val.1 b))

/-- Material acceleration evaluated along a displacement and its time derivative. -/
def picardMaterialAcceleration {α : ℝ} (ω : Space → Space) (f V : holderDisplacement α)
    (a : Space) : Space :=
  (4*Real.pi)⁻¹ • ∫ b, picardAccelerationIntegrand ω f V a b

private theorem displacement_norm_sub_le {α : ℝ} (f : holderDisplacement α) (a b : Space) :
    ‖f.val.1 a-f.val.1 b‖ ≤ ‖f‖*‖a-b‖ :=
  convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (f := f.val.1) (fun x _ => ((holderDisplacement.regular f).differentiable one_ne_zero) x)
    (fun x _ => ((holderDisplacement.bounds f).1 x).2) (mem_univ b) (mem_univ a)

private theorem separation_norm_lower {α : ℝ} {f : holderDisplacement α} (hf : ‖f‖ ≤ 1/8)
    (a b : Space) : ‖a-b‖/2 ≤ ‖separ f a b‖ := by
  have h₁ := displacement_norm_sub_le f a b
  have h₂ : ‖f.val.1 a-f.val.1 b‖ ≤ (1/8)*‖a-b‖ :=
    h₁.trans (mul_le_mul_of_nonneg_right hf (norm_nonneg _))
  have h₃ := norm_sub_le (separ f a b) (f.val.1 a-f.val.1 b)
  change ‖(a-b + (f.val.1 a-f.val.1 b)) - (f.val.1 a-f.val.1 b)‖ ≤ _ at h₃
  rw [add_sub_cancel_right] at h₃
  linarith [norm_nonneg (a-b)]

private theorem separation_ne_zero {α : ℝ} {f : holderDisplacement α} (hf : ‖f‖ ≤ 1/8)
    {a b : Space} (hab : a ≠ b) : separ f a b ≠ 0 := by
  apply norm_ne_zero_iff.mp
  exact (lt_of_lt_of_le (half_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hab)))
    (separation_norm_lower hf a b)).ne'

private theorem newtonGradientKernel_norm (p : Space) :
    ‖newtonGradientKernel p‖ = (‖p‖^2)⁻¹ := by
  by_cases hp : p = 0
  · simp [hp, newtonGradientKernel]
  have hn := (norm_pos_iff.mpr hp).ne'
  rw [newtonGradientKernel, norm_smul, Real.norm_of_nonneg (by positivity)]
  field_simp

private theorem newtonGradientKernel_fderiv_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p : Space, p ≠ 0 →
      ‖fderiv ℝ newtonGradientKernel p‖ ≤ C*(‖p‖^3)⁻¹ := by
  have hc : ContinuousOn (fderiv ℝ newtonGradientKernel) (sphere (0 : Space) 1) := by
    intro p hp
    have hz : p ≠ 0 := by
      rintro rfl
      simp at hp
    exact ((newtonGradientKernel_contDiffAt_ne (n := 1) hz).fderiv_right (m := 0) (by norm_num)).continuousAt.continuousWithinAt
  obtain ⟨B, hB⟩ := (isCompact_sphere (0 : Space) 1).exists_bound_of_continuousOn hc
  let C := max 0 B
  refine ⟨C, le_max_left .., ?_⟩
  intro p hp
  let t := ‖p‖⁻¹
  have hn := norm_pos_iff.mpr hp
  have ht : 0 < t := inv_pos.mpr hn
  have hmem : t • p ∈ sphere (0 : Space) 1 := by
    rw [mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg ht.le]
    exact inv_mul_cancel₀ hn.ne'
  have hts : t • p ≠ 0 := smul_ne_zero ht.ne' hp
  have hin := ((newtonGradientKernel_contDiffAt_ne (n := 1) hts).differentiableAt one_ne_zero).hasFDerivAt
  have hout := ((newtonGradientKernel_contDiffAt_ne (n := 1) hp).differentiableAt one_ne_zero).hasFDerivAt
  have hd : HasFDerivAt (fun x : Space => newtonGradientKernel (t • x))
      (t • fderiv ℝ newtonGradientKernel (t • p)) p := by
    have h := hin.comp p ((hasFDerivAt_id p).const_smul t)
    convert h using 1
    ext x
    simp
  have hd' := hout.const_smul ((t^2)⁻¹)
  have hf : (fun x : Space => newtonGradientKernel (t • x)) =
      fun x : Space => (t^2)⁻¹ • newtonGradientKernel x :=
    funext (newtonGradientKernel_homogeneous ht)
  rw [hf] at hd
  have hnorm := congrArg norm (hd.fderiv.symm.trans hd'.fderiv)
  simp only [norm_smul, Real.norm_of_nonneg ht.le,
    Real.norm_of_nonneg (by positivity : 0 ≤ (t^2)⁻¹)] at hnorm
  calc
    _ = t^2*((t^2)⁻¹*‖fderiv ℝ newtonGradientKernel p‖) := by field_simp
    _ = t^2*(t*‖fderiv ℝ newtonGradientKernel (t • p)‖) := by rw [← hnorm]
    _ ≤ t^2*(t*C) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left ((hB _ hmem).trans (le_max_right _ _)) ht.le) (sq_nonneg t)
    _ = C*(‖p‖^3)⁻¹ := by simp only [t, inv_pow]; ring

private theorem picard_kernel_size {α : ℝ} {f : holderDisplacement α} (hf : ‖f‖ ≤ 1/8)
    {a b : Space} (hab : a ≠ b) :
    ‖newtonGradientKernel (separ f a b)‖ ≤ 4*(‖a-b‖^2)⁻¹ := by
  have hp := half_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hab))
  rw [newtonGradientKernel_norm]
  calc
    _ ≤ ((‖a-b‖/2)^2)⁻¹ := inv_anti₀ (by positivity)
      (pow_le_pow_left₀ hp.le (separation_norm_lower hf a b) _)
    _ = _ := by rw [div_pow, inv_div]; norm_num; ring

private theorem picard_coefficient_size {α : ℝ} (ω : Space → Space) {f : holderDisplacement α}
    (hf : ‖f‖ ≤ 1/8) (b : Space) :
    ‖ω b + fderiv ℝ f.val.1 b (ω b)‖ ≤ 2*‖ω b‖ := by
  have h := (fderiv ℝ f.val.1 b).le_opNorm (ω b)
  have h' := mul_le_mul_of_nonneg_right (((holderDisplacement.bounds f).1 b).2.trans hf) (norm_nonneg (ω b))
  linarith [norm_add_le (ω b) (fderiv ℝ f.val.1 b (ω b)), norm_nonneg (ω b)]

private theorem picard_integrand_size {α : ℝ} (ω : Space → Space) {f : holderDisplacement α}
    (hf : ‖f‖ ≤ 1/8) (a b : Space) :
    ‖picardBiotIntegrand ω f.val.1 a b‖ ≤ 8*((‖a-b‖^2)⁻¹*‖ω b‖) := by
  by_cases hab : a = b
  · subst b
    simp only [picardBiotIntegrand, sub_self, add_zero, newtonGradientKernel, smul_zero, map_zero, norm_zero]
    positivity
  exact (norm_cartesianCross_le ..).trans ((mul_le_mul (picard_coefficient_size ω hf b)
    (picard_kernel_size hf hab) (norm_nonneg _) (by positivity)).trans_eq (by ring))

/-- The derivative of the material integrand is dominated by the inverse-square
kernel times the size of the initial vortex vector. -/
theorem picard_acceleration_integrand_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {α M : ℝ} (ω : Space → Space) (f V : holderDisplacement α),
      ‖f‖ ≤ 1/8 → ‖V‖ ≤ M → ∀ a b : Space,
      ‖picardAccelerationIntegrand ω f V a b‖ ≤ C*M*((‖a-b‖^2)⁻¹*‖ω b‖) := by
  obtain ⟨C, hC, hDK⟩ := newtonGradientKernel_fderiv_bound
  refine ⟨4+16*C, by positivity, ?_⟩
  intro α M ω f V hf hV a b
  have hM : 0 ≤ M := (norm_nonneg V).trans hV
  by_cases hab : a = b
  · subst b
    simp only [picardAccelerationIntegrand, separ, sub_self, add_zero, newtonGradientKernel,
      smul_zero, map_zero, norm_zero]
    positivity
  have hA : ‖fderiv ℝ V.val.1 b (ω b)‖ ≤ M*‖ω b‖ :=
    ((fderiv ℝ V.val.1 b).le_opNorm (ω b)).trans
      (mul_le_mul_of_nonneg_right (((holderDisplacement.bounds V).1 b).2.trans hV) (norm_nonneg _))
  have hr := norm_pos_iff.mpr (sub_ne_zero.mpr hab)
  have hB : ‖fderiv ℝ newtonGradientKernel (separ f a b)‖ ≤ (8*C)*(‖a-b‖^3)⁻¹ := by
    calc
      _ ≤ C*(‖separ f a b‖^3)⁻¹ := hDK _ (separation_ne_zero hf hab)
      _ ≤ C*((‖a-b‖/2)^3)⁻¹ := mul_le_mul_of_nonneg_left
        (inv_anti₀ (by positivity) (pow_le_pow_left₀ (half_pos hr).le (separation_norm_lower hf a b) _)) hC
      _ = _ := by rw [div_pow, inv_div]; norm_num; ring
  have hΔ : ‖V.val.1 a-V.val.1 b‖ ≤ M*‖a-b‖ :=
    (displacement_norm_sub_le V a b).trans (mul_le_mul_of_nonneg_right hV (norm_nonneg _))
  have hKΔ : ‖fderiv ℝ newtonGradientKernel (separ f a b) (V.val.1 a-V.val.1 b)‖ ≤
      (8*C*M)*(‖a-b‖^2)⁻¹ := by
    calc
      _ ≤ ‖fderiv ℝ newtonGradientKernel (separ f a b)‖*‖V.val.1 a-V.val.1 b‖ :=
        (fderiv ℝ newtonGradientKernel (separ f a b)).le_opNorm _
      _ ≤ ((8*C)*(‖a-b‖^3)⁻¹)*(M*‖a-b‖) := mul_le_mul hB hΔ (norm_nonneg _) (by positivity)
      _ = _ := by field_simp [hr.ne']
  unfold picardAccelerationIntegrand
  refine (norm_add_le ..).trans ((add_le_add (norm_cartesianCross_le ..) (norm_cartesianCross_le ..)).trans ?_)
  exact (add_le_add (mul_le_mul hA (picard_kernel_size hf hab) (norm_nonneg _) (by positivity))
    (mul_le_mul (picard_coefficient_size ω hf b) hKΔ (norm_nonneg _) (by positivity))).trans_eq (by ring)

private theorem picardAcceleration_integrand_deriv {α T : ℝ} (ω : Space → Space)
    {f V : ℝ → holderDisplacement α} {t : ℝ}
    (h : HasDerivWithinAt f (V t) (Icc 0 T) t) (hf : ‖f t‖ ≤ 1/8) (a b : Space) :
    HasDerivWithinAt (fun s => picardBiotIntegrand ω (f s).val.1 a b)
      (picardAccelerationIntegrand ω (f t) (V t) a b) (Icc 0 T) t := by
  by_cases hab : a = b
  · subst b
    simpa only [picardAccelerationIntegrand, picardBiotIntegrand, separ, sub_self, add_zero, newtonGradientKernel,
      smul_zero, map_zero] using
      (hasDerivWithinAt_const (x := t) (s := Icc 0 T) (c := (0 : Space)))
  have he (x : Space) : HasDerivWithinAt (fun s => (f s).val.1 x) ((V t).val.1 x) (Icc 0 T) t :=
    (displacementEval α x).hasFDerivAt.comp_hasDerivWithinAt t h
  have hD : HasDerivWithinAt (fun s => fderiv ℝ (f s).val.1 b)
      (fderiv ℝ (V t).val.1 b) (Icc 0 T) t := by
    simpa only [holderDisplacement.derivative] using
      (displacementGradientEval α b).hasFDerivAt.comp_hasDerivWithinAt t h
  have hA := ((ContinuousLinearMap.apply ℝ Space (ω b)).hasFDerivAt.comp_hasDerivWithinAt t hD).const_add (ω b)
  have hsep := ((he a).sub (he b)).const_add (a-b)
  have hK := ((newtonGradientKernel_contDiffAt_ne (n := 1) (separation_ne_zero hf hab)).differentiableAt
    one_ne_zero).hasFDerivAt.comp_hasDerivWithinAt t hsep
  have hC := cartesianCrossCLM.hasFDerivAt.comp_hasDerivWithinAt t hA
  exact hC.clm_apply hK

private theorem measurable_picardBiotIntegrand {α : ℝ} {ω : Space → Space} (hc : Continuous ω)
    (f : holderDisplacement α) (a : Space) : Measurable (picardBiotIntegrand ω f.val.1 a) := by
  have hsep : Continuous (fun b => separ f a b) :=
    (continuous_const.sub continuous_id).add (continuous_const.sub (holderDisplacement.regular f).continuous)
  have hK : Measurable newtonGradientKernel := ((continuous_norm.pow 3).measurable.inv).smul
    (measurable_id : Measurable (fun p : Space => p))
  have hA := hc.add (((holderDisplacement.regular f).continuous_fderiv one_ne_zero).clm_apply hc)
  exact continuous_cartesianCross.measurable.comp (hA.measurable.prodMk (hK.comp hsep.measurable))

private theorem measurable_picardAccelerationIntegrand {α : ℝ} {ω : Space → Space} (hc : Continuous ω)
    (f V : holderDisplacement α) (a : Space) : Measurable (picardAccelerationIntegrand ω f V a) := by
  have hsep : Continuous (fun b => separ f a b) :=
    (continuous_const.sub continuous_id).add (continuous_const.sub (holderDisplacement.regular f).continuous)
  have hK : Measurable newtonGradientKernel := ((continuous_norm.pow 3).measurable.inv).smul
    (measurable_id : Measurable (fun p : Space => p))
  have hA := hc.add (((holderDisplacement.regular f).continuous_fderiv one_ne_zero).clm_apply hc)
  have hA' := ((holderDisplacement.regular V).continuous_fderiv one_ne_zero).clm_apply hc
  have hΔ : Continuous (fun b => V.val.1 a-V.val.1 b) := continuous_const.sub (holderDisplacement.regular V).continuous
  have hDK : Measurable (fun b => fderiv ℝ newtonGradientKernel (separ f a b)) :=
    (measurable_fderiv ℝ newtonGradientKernel).comp hsep.measurable
  let E : Space →L[ℝ] (Space →L[ℝ] Space) →L[ℝ] Space := ContinuousLinearMap.apply ℝ Space
  have hK' := E.continuous₂.measurable.comp (hΔ.measurable.prodMk hDK)
  exact (continuous_cartesianCross.measurable.comp (hA'.measurable.prodMk (hK.comp hsep.measurable))).add
    (continuous_cartesianCross.measurable.comp (hA.measurable.prodMk hK'))

private theorem picard_inverseSquare_majorant {ω : Space → Space} {S R W : ℝ}
    (hs : tsupport ω ⊆ closedBall (0 : Space) S) (hW : ∀ b, ‖ω b‖ ≤ W)
    {a : Space} (ha : ‖a‖+S ≤ R) (b : Space) :
    (‖a-b‖^2)⁻¹*‖ω b‖ ≤ W*(if ‖a-b‖ ≤ R then (‖a-b‖^2)⁻¹ else 0) := by
  by_cases h : ‖a-b‖ ≤ R
  · simp only [if_pos h]
    simpa only [mul_comm W _] using mul_le_mul_of_nonneg_left (hW b) (by positivity : 0 ≤ (‖a-b‖^2)⁻¹)
  · have hw : ω b = 0 := by
      by_contra hne
      have hb := hs (subset_tsupport _ hne)
      rw [mem_closedBall_zero_iff] at hb
      exact h ((norm_sub_le a b).trans ((add_le_add le_rfl hb).trans ha))
    simp [hw, h]

private theorem integrable_picard_inverseSquare_weight {ω : Space → Space} (hc : Continuous ω)
    (hs : HasCompactSupport ω) (a : Space) : Integrable (fun b => (‖a-b‖^2)⁻¹*‖ω b‖) := by
  obtain ⟨S,hS⟩ := hs.isBounded.subset_closedBall (0 : Space)
  obtain ⟨W,hW⟩ := hs.exists_bound_of_continuous hc
  let k := fun z : Space => if ‖z‖ ≤ ‖a‖+S then (‖z‖^2)⁻¹ else 0
  have hk : Integrable k := integrable_truncated_inverse_square (‖a‖+S)
  apply (((integrable_comp_sub_left k a).2 hk).const_mul W).mono'
  · exact (((continuous_const.sub continuous_id).norm.pow 2).measurable.inv.mul hc.norm.measurable).aestronglyMeasurable
  · exact Eventually.of_forall fun b => by
      rw [Real.norm_of_nonneg (by positivity)]
      exact picard_inverseSquare_majorant hS hW le_rfl b

/-- Differentiation under the material Biot–Savart integral on the entire closed
slab, with within-time derivatives at the endpoints. -/
theorem picard_material_velocity_hasDerivWithinAt {α T M : ℝ} {ω : Space → Space}
    (hc : Continuous ω) (hs : HasCompactSupport ω) {f V : ℝ → holderDisplacement α}
    (ode : ∀ t ∈ Icc 0 T, HasDerivWithinAt f (V t) (Icc 0 T) t)
    (small : ∀ t ∈ Icc 0 T, ‖f t‖ ≤ 1/8) (bounded : ∀ t ∈ Icc 0 T, ‖V t‖ ≤ M)
    {t : ℝ} (ht : t ∈ Icc 0 T) (a : Space) :
    HasDerivWithinAt (fun s => picardMaterialVelocity ω (f s) a)
      (picardMaterialAcceleration ω (f t) (V t) a) (Icc 0 T) t := by
  let K (s : ℝ) (b : Space) := picardBiotIntegrand ω (f s).val.1 a b
  let W (b : Space) := (‖a-b‖^2)⁻¹*‖ω b‖
  have hW : Integrable W := integrable_picard_inverseSquare_weight hc hs a
  have hKi (s : ℝ) (h : s ∈ Icc 0 T) : Integrable (K s) :=
    (hW.const_mul 8).mono' (measurable_picardBiotIntegrand hc (f s) a).aestronglyMeasurable
      (Eventually.of_forall (picard_integrand_size ω (small s h) a))
  obtain ⟨C, hC, hMajor⟩ := picard_acceleration_integrand_bound
  let B := fun b => C*M*W b
  have hB : Integrable B := hW.const_mul (C*M)
  have hder (s : ℝ) (hs' : s ∈ Icc 0 T) (b : Space) :
      HasDerivWithinAt (fun τ => K τ b) (picardAccelerationIntegrand ω (f s) (V s) a b) (Icc 0 T) s :=
    picardAcceleration_integrand_deriv ω (ode s hs') (small s hs') a b
  let L := 𝓝[Icc 0 T \ {t}] t
  have hmem : ∀ᶠ s in L, s ∈ Icc 0 T \ {t} := self_mem_nhdsWithin
  have hlim : Tendsto (fun s => ∫ b, slope (fun τ => K τ b) t s) L
      (𝓝 (∫ b, picardAccelerationIntegrand ω (f t) (V t) a b)) := by
    refine tendsto_integral_filter_of_dominated_convergence (μ := (volume : Measure Space))
      (l := L) (F := fun s b => slope (fun τ => K τ b) t s) B ?_ ?_ hB ?_
    · filter_upwards [hmem] with s hs'
      simp_rw [slope_def_module]
      exact ((hKi s hs'.1).aestronglyMeasurable.sub (hKi t ht).aestronglyMeasurable).const_smul ((s-t)⁻¹ : ℝ)
    · filter_upwards [hmem] with s hs'
      refine Eventually.of_forall fun b => ?_
      have hst : s ≠ t := fun h => hs'.2 (Set.mem_singleton_iff.mpr h)
      have hl := (convex_Icc (0 : ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun τ hτ => hder τ hτ b) (fun τ hτ => hMajor ω (f τ) (V τ) (small τ hτ) (bounded τ hτ) a b)
        ht hs'.1
      rw [slope_def_module, norm_smul, norm_inv]
      calc
        _ ≤ ‖s-t‖⁻¹*(B b*‖s-t‖) := mul_le_mul_of_nonneg_left hl (by positivity)
        _ = B b*(‖s-t‖⁻¹*‖s-t‖) := by ring
        _ = B b := by rw [inv_mul_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hst)), mul_one]
    · exact Eventually.of_forall fun b => hasDerivWithinAt_iff_tendsto_slope.mp (hder t ht b)
  have hEq : (fun s => ∫ b, slope (fun τ => K τ b) t s) =ᶠ[L]
      fun s => slope (fun τ => ∫ b, K τ b) t s := by
    filter_upwards [hmem] with s hs'
    simp_rw [slope_def_module]
    rw [integral_smul, integral_sub (hKi s hs'.1) (hKi t ht)]
  have hres := hasDerivWithinAt_iff_tendsto_slope.mpr (hlim.congr' hEq)
  exact hres.const_smul ((4*Real.pi)⁻¹ : ℝ)

private theorem continuousOn_picard_path_eval {α T : ℝ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {g : ℝ → holderDisplacement α}
    (hg : ContinuousOn g (Icc 0 T)) (L : holderDisplacement α →L[ℝ] (Space →ᵇ E))
    {b : ℝ × Space → Space} (hb : Continuous b) :
    ContinuousOn (fun p : ℝ × Space => L (g p.1) (b p)) (Icc 0 T ×ˢ univ) := by
  have htime : ContinuousOn (fun p : ℝ × Space => g p.1) (Icc 0 T ×ˢ univ) :=
    hg.comp continuous_fst.continuousOn (fun _ hp => hp.1)
  exact (ContinuousEval.continuous_eval (F := Space →ᵇ E)).comp_continuousOn
    ((L.continuous.comp_continuousOn htime).prodMk hb.continuousOn)

private theorem continuousOn_picardAccelerationIntegrand_shift {α T : ℝ}
    {ω : Space → Space} (hc : Continuous ω) {f V : ℝ → holderDisplacement α}
    (hf : ContinuousOn f (Icc 0 T)) (hV : ContinuousOn V (Icc 0 T))
    (small : ∀ t ∈ Icc 0 T, ‖f t‖ ≤ 1/8) {z : Space} (hz : z ≠ 0) :
    ContinuousOn (fun p : ℝ × Space => picardAccelerationIntegrand ω (f p.1) (V p.1) p.2 (p.2-z))
      (Icc 0 T ×ˢ univ) := by
  let S : Set (ℝ × Space) := Icc 0 T ×ˢ univ
  have shift : Continuous (fun p : ℝ × Space => p.2-z) := continuous_snd.sub continuous_const
  have he {g : ℝ → holderDisplacement α} (hg : ContinuousOn g (Icc 0 T))
      {b : ℝ × Space → Space} (hb : Continuous b) :
      ContinuousOn (fun p : ℝ × Space => (g p.1).val.1 (b p)) S :=
    continuousOn_picard_path_eval hg ((ContinuousLinearMap.fst ℝ _ _).comp (holderDisplacement α).subtypeL) hb
  have hd {g : ℝ → holderDisplacement α} (hg : ContinuousOn g (Icc 0 T)) :
      ContinuousOn (fun p : ℝ × Space => fderiv ℝ (g p.1).val.1 (p.2-z)) S := by
    let L : holderDisplacement α →L[ℝ] (Space →ᵇ (Space →L[ℝ] Space)) :=
      (ContinuousLinearMap.fst ℝ _ _).comp
        ((ContinuousLinearMap.snd ℝ _ _).comp (holderDisplacement α).subtypeL)
    simpa only [holderDisplacement.derivative] using continuousOn_picard_path_eval hg L shift
  let P (p : ℝ × Space) := separ (f p.1) p.2 (p.2-z)
  have hsep : ContinuousOn P S :=
    ((continuous_snd.sub shift).continuousOn).add ((he hf continuous_snd).sub (he hf shift))
  have hne (p : ℝ × Space) (hp : p ∈ S) : P p ≠ 0 := by
    apply separation_ne_zero (small p.1 hp.1)
    intro heq
    have hn : p.2-(p.2-z) = 0 := sub_eq_zero.mpr heq
    rw [sub_sub_cancel] at hn
    exact hz hn
  have hK : ContinuousOn (newtonGradientKernel ∘ P) S := fun p hp =>
    (newtonGradientKernel_contDiffAt_ne (n := 1) (hne p hp)).continuousAt.comp_continuousWithinAt
      (hsep p hp)
  have hDK : ContinuousOn (fderiv ℝ newtonGradientKernel ∘ P) S := fun p hp =>
    ((newtonGradientKernel_contDiffAt_ne (n := 1) (hne p hp)).fderiv_right (m := 0)
      (by norm_num)).continuousAt.comp_continuousWithinAt (hsep p hp)
  have hω : ContinuousOn (fun p : ℝ × Space => ω (p.2-z)) S := (hc.comp shift).continuousOn
  have hA := hω.add ((hd hf).clm_apply hω)
  have hA' := (hd hV).clm_apply hω
  have hK' := hDK.clm_apply ((he hV continuous_snd).sub (he hV shift))
  exact ((cartesianCrossCLM.continuous.comp_continuousOn hA').clm_apply hK).add
    ((cartesianCrossCLM.continuous.comp_continuousOn hA).clm_apply hK')

/-- The material acceleration is jointly continuous in time and label on the
closed slab. Translating the integration variable fixes the singular point. -/
theorem picard_material_acceleration_continuousOn {α T M : ℝ} {ω : Space → Space}
    (hc : Continuous ω) (hs : HasCompactSupport ω) {f V : ℝ → holderDisplacement α}
    (hf : ContinuousOn f (Icc 0 T)) (hV : ContinuousOn V (Icc 0 T))
    (small : ∀ t ∈ Icc 0 T, ‖f t‖ ≤ 1/8) (bounded : ∀ t ∈ Icc 0 T, ‖V t‖ ≤ M) :
    ContinuousOn (fun p : ℝ × Space => picardMaterialAcceleration ω (f p.1) (V p.1) p.2)
      (Icc 0 T ×ˢ univ) := by
  obtain ⟨S,hS⟩ := hs.isBounded.subset_closedBall (0 : Space)
  obtain ⟨W,hW⟩ := hs.exists_bound_of_continuous hc
  obtain ⟨C,hC,hMajor⟩ := picard_acceleration_integrand_bound
  let F (p : ℝ × Space) (z : Space) := picardAccelerationIntegrand ω (f p.1) (V p.1) p.2 (p.2-z)
  have hrep : (fun p : ℝ × Space => picardMaterialAcceleration ω (f p.1) (V p.1) p.2) =
      fun p => (4*Real.pi)⁻¹ • ∫ z, F p z := by
    funext p
    rw [picardMaterialAcceleration]
    change _ = (4*Real.pi)⁻¹ • ∫ z, picardAccelerationIntegrand ω (f p.1) (V p.1) p.2 (p.2-z)
    rw [integral_sub_left_eq_self]
  rw [hrep]
  intro p hp
  apply ContinuousWithinAt.const_smul
  let R := ‖p.2‖+1+S
  let B (z : Space) := (C*M*W)*(if ‖z‖ ≤ R then (‖z‖^2)⁻¹ else 0)
  have hM := (norm_nonneg _).trans (bounded p.1 hp.1)
  have hB : Integrable B := (integrable_truncated_inverse_square R).const_mul (C*M*W)
  refine continuousWithinAt_of_dominated (F := F) ?_ ?_ hB ?_
  · exact Eventually.of_forall fun q => ((measurable_picardAccelerationIntegrand hc (f q.1) (V q.1) q.2).comp
      (continuous_const.sub continuous_id).measurable).aestronglyMeasurable
  · have hnear : ∀ᶠ q : ℝ × Space in 𝓝 p, ‖q.2‖ < ‖p.2‖+1 :=
      continuous_snd.norm.continuousAt.eventually_lt_const (by linarith)
    filter_upwards [self_mem_nhdsWithin, hnear.filter_mono nhdsWithin_le_nhds] with q hq hqa
    refine Eventually.of_forall fun z => ?_
    have hR : ‖q.2‖+S ≤ R := by dsimp [R]; linarith
    have hbound := (hMajor ω (f q.1) (V q.1) (small q.1 hq.1) (bounded q.1 hq.1) q.2 (q.2-z)).trans
      (mul_le_mul_of_nonneg_left (picard_inverseSquare_majorant hS hW hR (q.2-z)) (mul_nonneg hC hM))
    simpa only [F, sub_sub_cancel, B, mul_assoc] using hbound
  · exact (volume.ae_ne (0 : Space)).mono fun z hz =>
      continuousOn_picardAccelerationIntegrand_shift hc hf hV small hz p hp

/-- The pointwise time derivative of material velocity exists at every label,
including at both endpoints, and is jointly continuous on the closed slab. -/
theorem picard_material_velocity_time_c1 {α T M : ℝ} {ω : Space → Space}
    (hc : Continuous ω) (hs : HasCompactSupport ω) {f V : ℝ → holderDisplacement α}
    (hf : ContinuousOn f (Icc 0 T)) (hV : ContinuousOn V (Icc 0 T))
    (ode : ∀ t ∈ Icc 0 T, HasDerivWithinAt f (V t) (Icc 0 T) t)
    (small : ∀ t ∈ Icc 0 T, ‖f t‖ ≤ 1/8) (bounded : ∀ t ∈ Icc 0 T, ‖V t‖ ≤ M) :
    ContinuousOn (fun p : ℝ × Space => picardMaterialAcceleration ω (f p.1) (V p.1) p.2)
      (Icc 0 T ×ˢ univ) ∧
    ∀ t ∈ Icc 0 T, ∀ a : Space,
      HasDerivWithinAt (fun s => picardMaterialVelocity ω (f s) a)
        (picardMaterialAcceleration ω (f t) (V t) a) (Icc 0 T) t :=
  ⟨picard_material_acceleration_continuousOn hc hs hf hV small bounded,
    fun _ ht a => picard_material_velocity_hasDerivWithinAt hc hs ode small bounded ht a⟩

end
end EulerBlowup
