import EulerBlowup.InitialVelocityRegularity

/-! A uniform `C^{1,α}` Biot–Savart estimate for sources in a fixed ball. -/

namespace EulerBlowup
open MeasureTheory Set Metric
noncomputable section

theorem integral_norm_le_of_tsupport_subset_closedBall {ω : Space → Space} {S M : ℝ}
    (hw : Continuous ω) (hs : tsupport ω ⊆ closedBall 0 S) (hM : ∀ x, ‖ω x‖ ≤ M) :
    (∫ x, ‖ω x‖) ≤ (volume (closedBall (0 : Space) S)).toReal * M := by
  let K := closedBall (0 : Space) S
  have hk : IsCompact K := isCompact_closedBall _ _
  have hmeas : MeasurableSet K := hk.measurableSet
  have heq : K.indicator (fun x => ‖ω x‖) = fun x => ‖ω x‖ := by
    apply Set.indicator_eq_self.mpr
    intro x hx
    apply hs
    exact subset_tsupport _ (by simpa [Function.mem_support] using hx)
  calc
    (∫ x, ‖ω x‖) = ∫ x in K, ‖ω x‖ := by
      rw [← integral_indicator hmeas, heq]
    _ ≤ ∫ _ in K, M :=
      integral_mono_ae (hw.norm.continuousOn.integrableOn_compact hk)
        (integrableOn_const hk.measure_ne_top) (Filter.Eventually.of_forall hM)
    _ = _ := by rw [setIntegral_const, smul_eq_mul]; rfl

/-- The same positive constant controls the velocity, the spatial derivative,
and the derivative's `α`-Hölder seminorm for every source in the given ball. -/
theorem biotSavart_uniform_holder_estimates {α : ℝ} (hα : 0 < α) (hα₁ : α < 1) (S : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ω : Space → Space} {M H : ℝ}, Continuous ω →
      tsupport ω ⊆ closedBall 0 S → 0 ≤ M → 0 ≤ H → (∀ x, ‖ω x‖ ≤ M) →
      (∀ x y, ‖ω x-ω y‖ ≤ H*‖x-y‖^α) →
      let v := fun x => (4*Real.pi)⁻¹ • ∫ y, biotIntegrand ω x y
      ContDiff ℝ 1 v ∧
        (∀ x, ‖v x‖ ≤ C*(M+H) ∧ ‖fderiv ℝ v x‖ ≤ C*(M+H)) ∧
        ∀ x y, ‖fderiv ℝ v x-fderiv ℝ v y‖ ≤ (C*(M+H))*‖x-y‖^α := by
  obtain ⟨N, hN, hnear⟩ := biotIntegrand_integral_uniform_bound
  obtain ⟨B, hB, hb⟩ := schauderFarKernel_uniform_bounds
  let V := (volume (closedBall (0:Space) S)).toReal
  let W := schauderAnnulusDerivativeMoment α
  let G := (1-(2:ℝ)^(-α))⁻¹
  let D := dyadicHolderFactor α
  let c : ℝ := (4*Real.pi)⁻¹
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  have hW : 0 ≤ W := schauderAnnulusDerivativeMoment_nonneg α
  have hG : 0 ≤ G := inv_nonneg.mpr
    (sub_nonneg.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr hα)).le)
  have hD : 0 ≤ D := dyadicHolderFactor_nonneg hα hα₁
  let K := 1 + (N+V) + (B*V+W*G) + (2*(B*V)+W*D)
  have hK : 0 < K := by
    dsimp [K]
    positivity
  have hc : 0 < ‖c‖ := norm_pos_iff.mpr <| inv_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero)
  have hKvel : N+V ≤ K := by
    dsimp [K]
    linarith [mul_nonneg hB hV, mul_nonneg hW hG, mul_nonneg hW hD]
  have hKder : B*V+W*G ≤ K := by
    dsimp [K]
    linarith [mul_nonneg hB hV, mul_nonneg hW hD]
  have hKhold : 2*(B*V)+W*D ≤ K := by
    dsimp [K]
    linarith [mul_nonneg hB hV, mul_nonneg hW hG]
  refine ⟨‖c‖*K, mul_pos hc hK, ?_⟩
  intro ω M H hw hs hM₀ hH₀ hM hh
  have hs' : HasCompactSupport ω := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall _ _) ((subset_tsupport ω).trans hs)
  have hi : Integrable ω := hw.integrable_of_hasCompactSupport hs'
  let A := H*W
  let F := B * ∫ y, ‖ω y‖
  let u := fun x => ∫ y, biotIntegrand ω x y
  have hF₀ : 0 ≤ F := mul_nonneg hB (integral_nonneg fun _ => norm_nonneg _)
  have hm := integral_norm_le_of_tsupport_subset_closedBall hw hs hM
  have hF : F ≤ (B*V)*(M+H) := by
    calc
      _ ≤ B*(V*M) := mul_le_mul_of_nonneg_left hm hB
      _ = (B*V)*M := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hH₀) (mul_nonneg hB hV)
  have hA : A ≤ W*(M+H) := (mul_comm H W).le.trans
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hM₀) hW)
  have hU (x : Space) : ‖u x‖ ≤ K*(M+H) := by
    calc
      _ ≤ M*N+∫ y, ‖ω y‖ := hnear hi hM x
      _ ≤ M*N+V*M := add_le_add le_rfl hm
      _ = (N+V)*M := by ring
      _ ≤ (N+V)*(M+H) := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hH₀) (add_nonneg hN hV)
      _ ≤ _ := mul_le_mul_of_nonneg_right hKvel (add_nonneg hM₀ hH₀)
  have ha := schauderDyadicConvolution_uniform_estimates hw hα.le hH₀ hh
  obtain ⟨hfar, hfarD, hfarL⟩ := schauderFarConvolution_estimates_of_kernel_bound hw hi hB hb
  obtain ⟨hu, hdu, hhu⟩ := holderDerivative_of_annular_bounds hα hα₁ (mul_nonneg hH₀ hW) hF₀
    (biotIntegrand_integral_eq_far_add_tsum hw hs') (hfar.of_le (by norm_num))
    hfarD hfarL (fun n => (schauderDyadicConvolution_contDiff_two hw n).of_le (by norm_num))
    (schauderDyadicVelocity_summable hw hs' 0) (fun n => (ha n).1)
    (fun n x y => ((ha n).2 x y).trans_eq (mul_right_comm _ _ _))
  have hDer (x : Space) : ‖fderiv ℝ u x‖ ≤ K*(M+H) := by
    calc
      _ ≤ F+A*G := hdu x
      _ ≤ (B*V)*(M+H)+(W*(M+H))*G := add_le_add hF (mul_le_mul_of_nonneg_right hA hG)
      _ = (B*V+W*G)*(M+H) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hKder (add_nonneg hM₀ hH₀)
  have hHold : 2*F+A*D ≤ K*(M+H) := by
    calc
      _ ≤ 2*((B*V)*(M+H))+(W*(M+H))*D :=
        add_le_add (mul_le_mul_of_nonneg_left hF two_pos.le) (mul_le_mul_of_nonneg_right hA hD)
      _ = (2*(B*V)+W*D)*(M+H) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hKhold (add_nonneg hM₀ hH₀)
  change ContDiff ℝ 1 (fun x => c • u x) ∧ _
  have hd (x : Space) : fderiv ℝ (fun y => c • u y) x = c • fderiv ℝ u x :=
    (((hu.differentiable one_ne_zero x).hasFDerivAt).const_smul c).fderiv
  refine ⟨hu.const_smul c, fun x => ?_, fun x y => ?_⟩
  · rw [hd, norm_smul, norm_smul, mul_assoc]
    exact ⟨mul_le_mul_of_nonneg_left (hU x) (norm_nonneg _),
      mul_le_mul_of_nonneg_left (hDer x) (norm_nonneg _)⟩
  · have heq : c • fderiv ℝ u x - c • fderiv ℝ u y = c • (fderiv ℝ u x-fderiv ℝ u y) := by
      ext a i
      simp [smul_sub]
    rw [hd, hd, heq, norm_smul,
      show ‖c‖*K*(M+H)*‖x-y‖^α = ‖c‖*((K*(M+H))*‖x-y‖^α) by ring]
    exact mul_le_mul_of_nonneg_left
      ((hhu x y).trans (mul_le_mul_of_nonneg_right hHold (Real.rpow_nonneg (norm_nonneg _) _)))
      (norm_nonneg _)

theorem biotIntegrand_sub (ω ξ : Space → Space) (x y : Space) :
    biotIntegrand (fun z => ω z - ξ z) x y = biotIntegrand ω x y - biotIntegrand ξ x y := by
  simp only [biotIntegrand, ← cartesianCrossCLM_apply]
  rw [map_sub cartesianCrossCLM, ContinuousLinearMap.sub_apply, smul_sub]

/-- Uniform control of velocity differences by differences of vorticities
supported in a common ball. -/
theorem biotSavart_uniform_holder_sub_estimates {α : ℝ} (hα : 0 < α) (hα₁ : α < 1) (S : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ω ξ : Space → Space} {M H : ℝ}, Continuous ω → Continuous ξ →
      tsupport ω ⊆ closedBall 0 S → tsupport ξ ⊆ closedBall 0 S → 0 ≤ M → 0 ≤ H →
      (∀ x, ‖ω x-ξ x‖ ≤ M) →
      (∀ x y, ‖(ω x-ξ x)-(ω y-ξ y)‖ ≤ H*‖x-y‖^α) →
      let v := fun x => (4*Real.pi)⁻¹ • ∫ y, biotIntegrand ω x y
      let w := fun x => (4*Real.pi)⁻¹ • ∫ y, biotIntegrand ξ x y
      ContDiff ℝ 1 (fun x => v x-w x) ∧
        (∀ x, ‖v x-w x‖ ≤ C*(M+H) ∧ ‖fderiv ℝ (fun z => v z-w z) x‖ ≤ C*(M+H)) ∧
        ∀ x y, ‖fderiv ℝ (fun z => v z-w z) x-fderiv ℝ (fun z => v z-w z) y‖ ≤
          (C*(M+H))*‖x-y‖^α := by
  obtain ⟨C, hC, h⟩ := biotSavart_uniform_holder_estimates hα hα₁ S
  refine ⟨C, hC, ?_⟩
  intro ω ξ M H hw hz hs ht hM₀ hH₀ hM hH
  have hcω := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall _ _) ((subset_tsupport ω).trans hs)
  have hcξ := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall _ _) ((subset_tsupport ξ).trans ht)
  have hsupport : tsupport (fun x => ω x-ξ x) ⊆ closedBall 0 S := by
    apply closure_minimal _ isClosed_closedBall
    intro x hx
    by_contra hxn
    have hω : ω x = 0 := by
      by_contra hn
      exact hxn (hs (subset_tsupport _ hn))
    have hξ : ξ x = 0 := by
      by_contra hn
      exact hxn (ht (subset_tsupport _ hn))
    exact hx (by simp [hω, hξ])
  have heq : (fun x => (4*Real.pi)⁻¹ • ∫ y, biotIntegrand (fun z => ω z-ξ z) x y) =
      fun x => ((4*Real.pi)⁻¹ • ∫ y, biotIntegrand ω x y) -
        (4*Real.pi)⁻¹ • ∫ y, biotIntegrand ξ x y := by
    funext x
    simp_rw [biotIntegrand_sub]
    rw [integral_sub (biotIntegrand_integrable hw hcω x) (biotIntegrand_integrable hz hcξ x), smul_sub]
  have hr := h (hw.sub hz) hsupport hM₀ hH₀ hM hH
  dsimp only at hr
  rw [heq] at hr
  simpa only [congrFun heq] using hr

end
end EulerBlowup
