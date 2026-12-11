import EulerBlowup.VerticalPairAngular
import Mathlib.MeasureTheory.Constructions.HaarToSphere

/-! Integrability of the vertical pair kernels against bounded planar vorticity density. -/

namespace EulerBlowup

open MeasureTheory MeasureTheory.Measure Set Filter
open scoped ENNReal NNReal

noncomputable section

local notation "Plane" => ℝ × ℝ

private def truncatedInverseLabelNorm (x : Plane) : ℝ := if ‖x‖ ≤ 1 then ‖x‖⁻¹ else 0

private theorem truncatedInverseLabelNorm_integrable : Integrable truncatedInverseLabelNorm := by
  letI : (volume : Measure Plane).IsAddHaarMeasure := by rw [Measure.volume_eq_prod]; infer_instance
  apply (integrable_fun_norm_addHaar (volume : Measure Plane)
    (f := fun r : ℝ => if r ≤ 1 then r⁻¹ else 0)).2
  have hi : Integrable ((Ioc 0 1).indicator (fun _ : ℝ => (1 : ℝ))) :=
    (integrableOn_const measure_Ioc_lt_top.ne).integrable_indicator measurableSet_Ioc
  apply hi.integrableOn.congr_fun _ measurableSet_Ioi
  intro r hr
  have hr' : 0 < r := hr
  have hdim : Module.finrank ℝ Plane = 2 := by simp [Module.finrank_prod]
  by_cases h : r ≤ 1
  · simp [indicator_of_mem (show r ∈ Ioc 0 1 from ⟨hr', h⟩), h, hr'.ne', hdim]
  · simp [h]

/-- Inverse planar distance is integrable on pairs of labels under a finite
measure with bounded density. -/
theorem integrable_inverseLabelDistance {μ : Measure Plane} [IsFiniteMeasure μ]
    {C : ℝ≥0} (hμ : μ ≤ (C : ℝ≥0∞) • volume) :
    Integrable (fun p : Plane × Plane => ‖p.1-p.2‖⁻¹) (μ.prod μ) := by
  letI : (volume : Measure Plane).IsAddHaarMeasure := by rw [Measure.volume_eq_prod]; infer_instance
  let g := truncatedInverseLabelNorm
  let f := fun p : Plane × Plane => ‖p.1-p.2‖⁻¹
  let M := (C : ℝ) * (∫ z, g z) + μ.real univ
  have hgm (z : Plane) : 0 ≤ g z := by unfold g truncatedInverseLabelNorm; split <;> positivity
  have hm : Measurable f := ((measurable_fst.sub measurable_snd).norm).inv
  have hf (x y : Plane) : ‖x-y‖⁻¹ ≤ g (x-y) + 1 := by
    by_cases h : ‖x-y‖ ≤ 1
    · simp only [g, truncatedInverseLabelNorm, if_pos h]
      exact le_add_of_nonneg_right zero_le_one
    · simp only [g, truncatedInverseLabelNorm, if_neg h, zero_add]
      exact inv_le_one_of_one_le₀ (le_of_not_ge h)
  have hsection (x : Plane) : Integrable (fun y => f (x,y)) μ ∧
      ∫ y, ‖f (x,y)‖ ∂μ ≤ M := by
    have hgv := (integrable_comp_sub_left g x).2 truncatedInverseLabelNorm_integrable
    have hgc : Integrable (fun y => g (x-y)) ((C : ℝ≥0∞) • volume) := hgv.smul_measure_nnreal
    have hgi := hgc.mono_measure hμ
    have hmajor : Integrable (fun y => g (x-y) + 1) μ := hgi.add (integrable_const 1)
    have hnorm : ∀ y : Plane, ‖f (x,y)‖ ≤ g (x-y) + 1 := fun y => by
      simpa only [f, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg (x-y)))] using hf x y
    have hfi := hmajor.mono' (hm.comp measurable_prodMk_left).aestronglyMeasurable (.of_forall hnorm)
    refine ⟨hfi, (integral_mono_ae hfi.norm hmajor (.of_forall hnorm)).trans ?_⟩
    have hd := integral_mono_measure hμ (.of_forall fun y => hgm (x-y)) hgc
    rw [integral_smul_measure, ENNReal.coe_toReal, smul_eq_mul,
      integral_sub_left_eq_self g volume x] at hd
    rw [integral_add hgi (integrable_const 1), integral_const, smul_eq_mul, mul_one]
    exact add_le_add hd le_rfl
  refine (integrable_prod_iff hm.aestronglyMeasurable).2 ⟨.of_forall fun x => (hsection x).1, ?_⟩
  refine (integrable_const M).mono' (hm.aestronglyMeasurable.norm.integral_prod_right') ?_
  filter_upwards with x
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  exact (hsection x).2

theorem norm_plane_sq_le (x : Plane) : ‖x‖^2 ≤ x.1^2+x.2^2 := by
  rw [Prod.norm_def]
  rcases le_total ‖x.1‖ ‖x.2‖ with h | h
  · rw [max_eq_right h, Real.norm_eq_abs, sq_abs]
    exact le_add_of_nonneg_left (sq_nonneg _)
  · rw [max_eq_left h, Real.norm_eq_abs, sq_abs]
    exact le_add_of_nonneg_right (sq_nonneg _)

theorem ae_label_pair_ne {μ : Measure Plane} [IsFiniteMeasure μ] {C : ℝ≥0}
    (hμ : μ ≤ (C : ℝ≥0∞) • volume) : ∀ᵐ p ∂μ.prod μ, p.1 ≠ p.2 := by
  have hv (x : Plane) : (volume : Measure Plane) {x} = 0 := by
    have he : {x} = {x.1} ×ˢ {x.2} := by ext y; simp [Prod.ext_iff]
    rw [Measure.volume_eq_prod, he, Measure.prod_prod]
    simp
  letI : NoAtoms μ := ⟨fun x => le_antisymm ((hμ {x}).trans_eq (by
    rw [Measure.smul_apply, hv, smul_zero])) bot_le⟩
  have hm : MeasurableSet {p : Plane × Plane | p.1 ≠ p.2} :=
    (isClosed_eq continuous_fst continuous_snd).isOpen_compl.measurableSet
  apply (ae_prod_iff_ae_ae hm).2
  exact .of_forall fun x => (μ.ae_ne x).mono fun _ h => h.symm

/-- The inverse squared direct denominator is integrable against the
two label measures and full-angle measure. The assumptions are a bounded
label density, a positive transported radius floor and an inverse-Lipschitz
bound on the transport restricted to the label set. -/
theorem verticalPair_inverseDenominator_integrable {μ : Measure Plane} [IsFiniteMeasure μ]
    {C : ℝ≥0} (hμ : μ ≤ (C : ℝ≥0∞) • volume) {s : Set Plane} (hs : ∀ᵐ x ∂μ, x ∈ s)
    {φ : Plane → Plane} (hφ : Measurable φ) {e c : ℝ} (he : 0 < e) (hc : 0 < c)
    (hr : ∀ x ∈ s, e ≤ (φ x).1) (hsep : ∀ x ∈ s, ∀ y ∈ s, c*‖x-y‖ ≤ ‖φ x-φ y‖) :
    Integrable (fun p : (Plane × Plane) × ℝ =>
      (verticalPairDenominator false (φ p.1.1) (φ p.1.2) p.2)⁻¹)
      ((μ.prod μ).prod verticalPairAngleMeasure) := by
  let b := 2*e/Real.pi
  let f := fun p : (Plane × Plane) × ℝ => (verticalPairDenominator false (φ p.1.1) (φ p.1.2) p.2)⁻¹
  have hm : Measurable f := by
    simp only [f, verticalPairDenominator, verticalPairHorizontal, Bool.false_eq_true, if_false]
    fun_prop
  have hsection : ∀ᵐ p : Plane × Plane ∂μ.prod μ,
      Integrable (fun t => f (p,t)) verticalPairAngleMeasure ∧
        (∫ t, ‖f (p,t)‖ ∂verticalPairAngleMeasure) ≤ (2*Real.pi)/(c*b)*‖p.1-p.2‖⁻¹ := by
    filter_upwards [quasiMeasurePreserving_fst.ae hs, quasiMeasurePreserving_snd.ae hs, ae_label_pair_ne hμ]
      with p hx hy hn
    have hdist := norm_pos_iff.mpr (sub_ne_zero.mpr hn)
    have ha : 0 < c*‖p.1-p.2‖ := mul_pos hc hdist
    have hsq : (c*‖p.1-p.2‖)^2 ≤ ((φ p.1).1-(φ p.2).1)^2 + ((φ p.1).2-(φ p.2).2)^2 :=
      (pow_le_pow_left₀ ha.le (hsep p.1 hx p.2 hy) 2).trans (norm_plane_sq_le (φ p.1-φ p.2))
    obtain ⟨hi, hi'⟩ := verticalPair_inverseDenominator_angle_bound ha he (hr p.1 hx) (hr p.2 hy) hsq
    refine ⟨hi, hi'.trans_eq ?_⟩
    change (2*Real.pi)/((c*‖p.1-p.2‖)*b) = _
    rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_inv, mul_inv]
    ring
  refine (integrable_prod_iff hm.aestronglyMeasurable).2 ⟨hsection.mono fun _ h => h.1, ?_⟩
  apply ((integrable_inverseLabelDistance hμ).const_mul ((2*Real.pi)/(c*b))).mono'
    hm.aestronglyMeasurable.norm.integral_prod_right'
  filter_upwards [hsection] with p hp
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  exact hp.2

theorem verticalPair_kernel_integrable {μ : Measure Plane} [IsFiniteMeasure μ]
    {C : ℝ≥0} (hμ : μ ≤ (C : ℝ≥0∞) • volume) {s : Set Plane} (hs : ∀ᵐ x ∂μ, x ∈ s)
    {φ : Plane → Plane} (hφ : Measurable φ) {e c R : ℝ} (he : 0 < e) (hc : 0 < c)
    (hr : ∀ x ∈ s, e ≤ (φ x).1) (hR : ∀ x ∈ s, (φ x).1 ≤ R)
    (hz : ∀ x ∈ s, 0 ≤ (φ x).2) (hsep : ∀ x ∈ s, ∀ y ∈ s, c*‖x-y‖ ≤ ‖φ x-φ y‖)
    (b : Bool) : Integrable (fun p : (Plane × Plane) × ℝ => verticalPairKernel b (φ p.1.1) (φ p.1.2) p.2)
      ((μ.prod μ).prod verticalPairAngleMeasure) := by
  let κ := (μ.prod μ).prod verticalPairAngleMeasure
  let f := fun p : (Plane × Plane) × ℝ => verticalPairKernel b (φ p.1.1) (φ p.1.2) p.2
  have hm : Measurable f := by
    cases b <;>
      simp [f, verticalPairKernel, verticalPairDenominator, verticalPairHorizontal, verticalPairNumerator] <;>
      fun_prop
  have hp : QuasiMeasurePreserving (Prod.fst : (Plane × Plane) × ℝ → Plane × Plane) κ (μ.prod μ) :=
    quasiMeasurePreserving_fst
  have hx := ((quasiMeasurePreserving_fst (μ := μ) (ν := μ)).comp hp).ae hs
  have hy := ((quasiMeasurePreserving_snd (μ := μ) (ν := μ)).comp hp).ae hs
  have ht := (quasiMeasurePreserving_snd (μ := μ.prod μ) (ν := verticalPairAngleMeasure)).ae
    verticalPairAngleMeasure_ae_pos
  apply ((verticalPair_inverseDenominator_integrable hμ hs hφ he hc hr hsep).const_mul R).mono'
    hm.aestronglyMeasurable
  filter_upwards [hx, hy, ht] with p hpx hpy hθ
  have hD : 0 < verticalPairDenominator false (φ p.1.1) (φ p.1.2) p.2 :=
    add_pos_of_pos_of_nonneg (verticalPairHorizontal_pos (he.trans_le (hr _ hpx))
      (he.trans_le (hr _ hpy)) hθ) (sq_nonneg _)
  exact (norm_verticalPairKernel_le b (he.le.trans (hr _ hpy)) (hz _ hpx) (hz _ hpy) p.2 hD).trans
    (mul_le_mul_of_nonneg_right (hR _ hpy) (inv_nonneg.mpr hD.le))

end

end EulerBlowup
