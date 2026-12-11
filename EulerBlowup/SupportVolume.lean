import EulerBlowup.NewtonMass
import EulerBlowup.BiotSavartVelocity
import Mathlib.Analysis.Real.Pi.Bounds

/-! The support-volume bounds for a vortex ring and its reflection from Section 5. -/
namespace EulerBlowup
open Set MeasureTheory Metric Filter
noncomputable section

private def excess (a : ℝ) (x : Space) : ℝ :=
  (if ‖x‖ ≤ a then (‖x‖^2)⁻¹ else 0) - (closedBall 0 a).indicator (fun _ => (a^2)⁻¹) x

private theorem excess_integrable (a : ℝ) : Integrable (excess a) :=
  (integrable_truncated_inverse_square a).sub
    ((integrableOn_const (isCompact_closedBall (0:Space) a).measure_ne_top).integrable_indicator measurableSet_closedBall)

private theorem excess_integral {a : ℝ} (ha : 0 < a) : (∫ x, excess a x) = 8*Real.pi*a/3 := by
  unfold excess
  rw [integral_sub (integrable_truncated_inverse_square a)
    ((integrableOn_const (isCompact_closedBall (0:Space) a).measure_ne_top).integrable_indicator measurableSet_closedBall),
    integral_indicator_const _ measurableSet_closedBall]
  rw [integral_fun_norm_addHaar (volume : Measure Space) (fun r : ℝ => if r ≤ a then (r^2)⁻¹ else 0)]
  simp only [finrank_euclideanSpace_fin, Nat.reduceSub, nsmul_eq_mul, smul_eq_mul]
  have hi : (∫ r in Ioi (0:ℝ), r^2*(if r ≤ a then (r^2)⁻¹ else 0)) = a := by
    calc
      _ = ∫ r in Ioi (0:ℝ), (Ioc 0 a).indicator (fun _ : ℝ => (1:ℝ)) r := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro r hr
        by_cases hl : r ≤ a
        · simp [indicator_of_mem (show r ∈ Ioc 0 a from ⟨hr,hl⟩),hl,(show 0 < r from hr).ne']
        · simp [hl]
      _ = a := by
        rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
          inter_eq_left.mpr (show Ioc 0 a ⊆ Ioi 0 from fun _ h => h.1),setIntegral_const]
        simp [Measure.real,ENNReal.toReal_ofReal ha.le]
  rw [hi]
  simp [Measure.real, ENNReal.toReal_ofReal ha.le, ENNReal.toReal_ofReal (by positivity : 0 ≤ Real.pi*4/3)]
  field_simp
  ring

/-- For support of volume at most twice a³, subtract the kernel value at radius a.
The remaining positive part has integral 8πa/3. -/
theorem inverseSquare_support_volume {S : Set Space} (hm : MeasurableSet S) (hfin : volume S ≠ ⊤)
    (x : Space) {a : ℝ} (ha : 0 < a) (hvol : volume.real S ≤ 2*a^3) :
    IntegrableOn (fun y => (‖x-y‖^2)⁻¹) S ∧ (∫ y in S, (‖x-y‖^2)⁻¹) ≤ (8*Real.pi/3+2)*a := by
  let f := S.indicator (fun y => (‖x-y‖^2)⁻¹)
  let g := fun y => excess a (x-y) + S.indicator (fun _ => (a^2)⁻¹) y
  have hi := (integrable_comp_sub_left (excess a) x).2 (excess_integrable a)
  have hc : Integrable (S.indicator (fun _ => (a^2)⁻¹)) := (integrableOn_const hfin).integrable_indicator hm
  have hg : Integrable g := hi.add hc
  have hfmeas : Measurable f :=
    (((continuous_const.sub continuous_id).norm.pow 2).measurable.inv).indicator hm
  have hfpos (y : Space) : 0 ≤ f y := indicator_nonneg (fun _ _ => by positivity) _
  have hfg : f ≤ᵐ[volume] g := by
    have hn : ∀ᵐ y ∂(volume : Measure Space), y ≠ x := by simp [ae_iff]
    filter_upwards [hn] with y hxy
    have hdist : 0 < ‖x-y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy.symm)
    by_cases hr : ‖x-y‖ ≤ a
    · have hmB : x-y ∈ closedBall (0:Space) a := by simpa [mem_closedBall,dist_zero_right] using hr
      have hInv := inv_anti₀ (sq_pos_of_pos hdist) (pow_le_pow_left₀ hdist.le hr 2)
      by_cases hy : y ∈ S <;> simp [f,g,excess,hr,hmB,hy,hInv]
    · have hmB : x-y ∉ closedBall (0:Space) a := by simpa [mem_closedBall,dist_zero_right] using hr
      have hInv := inv_anti₀ (sq_pos_of_pos ha) (pow_le_pow_left₀ ha.le (le_of_not_ge hr) 2)
      by_cases hy : y ∈ S <;> simp [f,g,excess,hr,hmB,hy,hInv]
  have hf : Integrable f := hg.mono' hfmeas.aestronglyMeasurable
    (hfg.mono (fun y hy => by rwa [Real.norm_eq_abs,abs_of_nonneg (hfpos y)]))
  refine ⟨(integrable_indicator_iff hm).mp hf,?_⟩
  rw [← integral_indicator hm]
  apply (integral_mono_ae hf hg hfg).trans
  change (∫ y, excess a (x-y) + S.indicator (fun _ => (a^2)⁻¹) y) ≤ _
  rw [integral_add hi hc,integral_sub_left_eq_self,excess_integral ha,integral_indicator_const _ hm,smul_eq_mul]
  have h := mul_le_mul_of_nonneg_right hvol (inv_nonneg.mpr (sq_nonneg a))
  have he : 2*a^3*(a^2)⁻¹ = 2*a := by field_simp
  linarith

/-- Restrict the Cartesian integral to a measurable inducing set. The
amplitude bound is needed only on that set. -/
theorem biotSavart_restrict_volume {ω : Space → Space} (hc : Continuous ω) (hs : HasCompactSupport ω)
    {S : Set Space} (hm : MeasurableSet S) (hfin : volume S ≠ ⊤)
    {M a : ℝ} (hM₀ : 0 ≤ M) (hM : ∀ y ∈ S, ‖ω y‖ ≤ M) (ha : 0 < a) (hvol : volume.real S ≤ 2*a^3) (x : Space) :
    ‖(4*Real.pi)⁻¹ • ∫ y in S, biotIntegrand ω x y‖ ≤ M*a := by
  obtain ⟨hi,hk⟩ := inverseSquare_support_volume hm hfin x ha hvol
  have hbound (y : Space) (hy : y ∈ S) : ‖biotIntegrand ω x y‖ ≤ M*(‖x-y‖^2)⁻¹ :=
    ((biotIntegrand_norm_le ..).trans (mul_le_mul_of_nonneg_left (hM y hy) (by positivity))).trans_eq (mul_comm ..)
  have hent := (norm_integral_le_integral_norm (μ := volume.restrict S) (fun y => biotIntegrand ω x y)).trans
    (integral_mono_ae (biotIntegrand_integrable hc hs x).integrableOn.norm (hi.const_mul M)
      ((ae_restrict_mem hm).mono hbound))
  rw [integral_const_mul] at hent
  have h := hent.trans (mul_le_mul_of_nonneg_left hk hM₀)
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),← div_eq_inv_mul]
  apply (div_le_iff₀ (by positivity : 0 < 4*Real.pi)).mpr
  apply h.trans
  have hpi : 8*Real.pi/3+2 ≤ 4*Real.pi := by linarith [Real.pi_gt_three]
  nlinarith [mul_nonneg (mul_nonneg hM₀ ha.le) (sub_nonneg.mpr hpi)]

theorem biotSavart_support_volume {ω : Space → Space} (hc : Continuous ω) (hs : HasCompactSupport ω)
    {S : Set Space} (hm : MeasurableSet S) (hfin : volume S ≠ ⊤) (hsupp : Function.support ω ⊆ S)
    {M a : ℝ} (hM : ∀ y, ‖ω y‖ ≤ M) (ha : 0 < a) (hvol : volume.real S ≤ 2*a^3) (x : Space) :
    ‖(4*Real.pi)⁻¹ • ∫ y, biotIntegrand ω x y‖ ≤ M*a := by
  have hsupp' : Function.support (biotIntegrand ω x) ⊆ S := by
    intro y h
    apply hsupp
    contrapose! h
    simp [biotIntegrand,Function.notMem_support.mp h,cartesianCross]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (f := biotIntegrand ω x) (s := S) (fun y hy => Function.notMem_support.mp (fun h => hy (hsupp' h)))]
  exact biotSavart_restrict_volume hc hs hm hfin ((norm_nonneg (ω 0)).trans (hM 0)) (fun y _ => hM y) ha hvol x

end
end EulerBlowup
