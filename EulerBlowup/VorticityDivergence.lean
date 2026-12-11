import EulerBlowup.InitialMoments
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! Azimuthal vorticity pairs to zero with gradients, including after
spherical restriction. Along each horizontal circle the pairing is an angular derivative. -/

namespace EulerBlowup

open MeasureTheory Set
open scoped ContDiff Interval

noncomputable section

private def horizontalRotation (θ : ℝ) (x : Space) : Space :=
  WithLp.toLp 2 ![Real.cos θ * x 0 - Real.sin θ * x 1,
    Real.sin θ * x 0 + Real.cos θ * x 1, x 2]

private def angularVector (x : Space) : Space := WithLp.toLp 2 ![-x 1, x 0, 0]

private theorem continuous_angularVector : Continuous angularVector := by
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro i
  fin_cases i
  · exact (PiLp.continuous_apply 2 _ (1 : Fin 3)).neg
  · exact PiLp.continuous_apply 2 _ (0 : Fin 3)
  · exact continuous_const

private theorem horizontalRotation_inverse (θ : ℝ) (x : Space) :
    horizontalRotation (-θ) (horizontalRotation θ x) = x := by
  ext i
  fin_cases i <;> simp [horizontalRotation, Real.cos_neg, Real.sin_neg]
  · linear_combination (x 0) * Real.sin_sq_add_cos_sq θ
  · linear_combination (x 1) * Real.sin_sq_add_cos_sq θ

private theorem horizontalRotation_horizontal_sq (θ : ℝ) (x : Space) :
    horizontalRotation θ x 0 ^ 2 + horizontalRotation θ x 1 ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  change (Real.cos θ * x 0 - Real.sin θ * x 1) ^ 2 +
    (Real.sin θ * x 0 + Real.cos θ * x 1) ^ 2 = _
  linear_combination (x 0 ^ 2 + x 1 ^ 2) * Real.sin_sq_add_cos_sq θ

private def horizontalRotationEquiv (θ : ℝ) : Space ≃ₗᵢ[ℝ] Space where
  toFun := horizontalRotation θ
  invFun := horizontalRotation (-θ)
  left_inv := horizontalRotation_inverse θ
  right_inv x := by simpa only [neg_neg] using horizontalRotation_inverse (-θ) x
  map_add' x y := by
    ext i
    fin_cases i <;> simp [horizontalRotation, PiLp.add_apply] <;> ring
  map_smul' c x := by
    ext i
    fin_cases i <;> simp [horizontalRotation, PiLp.smul_apply] <;> ring
  norm_map' x := by
    have hs := EuclideanSpace.real_norm_sq_eq (horizontalRotation θ x)
    have ht := EuclideanSpace.real_norm_sq_eq x
    rw [Fin.sum_univ_three] at hs ht
    rw [horizontalRotation_horizontal_sq] at hs
    have he : horizontalRotation θ x 2 = x 2 := rfl
    rw [he, ← ht] at hs
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hs

private theorem horizontalRotation_norm (θ : ℝ) (x : Space) :
    ‖horizontalRotation θ x‖ = ‖x‖ :=
  (horizontalRotationEquiv θ).norm_map x

private theorem horizontalRotation_zero (x : Space) : horizontalRotation 0 x = x := by
  ext i
  fin_cases i <;> simp [horizontalRotation]

private theorem horizontalRotation_two_pi (x : Space) :
    horizontalRotation (2 * Real.pi) x = x := by
  ext i
  fin_cases i <;> simp [horizontalRotation, Real.cos_two_pi, Real.sin_two_pi]

private theorem continuous_horizontalRotation :
    Continuous (fun p : ℝ × Space => horizontalRotation p.1 p.2) := by
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro i
  have hx (j : Fin 3) : Continuous (fun p : ℝ × Space => p.2 j) :=
    (PiLp.continuous_apply 2 _ j).comp continuous_snd
  have hc := Real.continuous_cos.comp (continuous_fst (X := ℝ) (Y := Space))
  have hs := Real.continuous_sin.comp (continuous_fst (X := ℝ) (Y := Space))
  fin_cases i
  · simpa only [Matrix.cons_val_zero] using (hc.mul (hx 0)).sub (hs.mul (hx 1))
  · simpa only [Matrix.cons_val_one] using (hs.mul (hx 0)).add (hc.mul (hx 1))
  · simpa using hx 2

private theorem hasDerivAt_horizontalRotation (θ : ℝ) (x : Space) :
    HasDerivAt (fun t => horizontalRotation t x) (angularVector (horizontalRotation θ x)) θ := by
  have hv : HasDerivAt (fun t : ℝ => ![Real.cos t * x 0 - Real.sin t * x 1,
      Real.sin t * x 0 + Real.cos t * x 1, x 2])
      (![-(Real.sin θ * x 0 + Real.cos θ * x 1),
        Real.cos θ * x 0 - Real.sin θ * x 1, 0] : Fin 3 → ℝ) θ := by
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · simpa only [Matrix.cons_val_zero, neg_add, neg_mul, sub_eq_add_neg] using
        ((Real.hasDerivAt_cos θ).mul_const (x 0)).sub ((Real.hasDerivAt_sin θ).mul_const (x 1))
    · simpa only [Matrix.cons_val_one, neg_mul, sub_eq_add_neg] using
        ((Real.hasDerivAt_sin θ).mul_const (x 0)).add ((Real.hasDerivAt_cos θ).mul_const (x 1))
    · simpa using hasDerivAt_const θ (x 2)
  exact ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.hasFDerivAt).comp_hasDerivAt θ hv

private theorem horizontalRotation_cylindricalRadius (θ : ℝ) (x : Space) :
    cylindricalRadius (horizontalRotation θ x) = cylindricalRadius x := by
  simp only [cylindricalRadius, horizontalRotation_horizontal_sq]

private theorem horizontalRotation_axial (θ : ℝ) (x : Space) :
    horizontalRotation θ x 2 = x 2 := rfl

private theorem horizontalRotation_meridional (θ r z : ℝ) :
    horizontalRotation θ (WithLp.toLp 2 ![r, 0, z]) =
      WithLp.toLp 2 ![r * Real.cos θ, r * Real.sin θ, z] := by
  ext i
  fin_cases i <;> simp [horizontalRotation, mul_comm]

attribute [local irreducible] horizontalRotation

private theorem ae_cylindricalRadius_pos : ∀ᵐ x : Space, 0 < cylindricalRadius x := by
  let p : Space →ₗ[ℝ] ℝ := EuclideanSpace.projₗ 0
  have hp : LinearMap.ker p ≠ ⊤ := by
    intro hk
    have hm : EuclideanSpace.single (0 : Fin 3) (1 : ℝ) ∈ LinearMap.ker p := by
      rw [hk]
      exact Submodule.mem_top
    have he : (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 0 = 0 := LinearMap.mem_ker.mp hm
    simp at he
  rw [ae_iff]
  refine measure_mono_null (t := (LinearMap.ker p : Set Space)) ?_
    (Measure.addHaar_submodule volume _ hp)
  intro x hx
  change ¬ 0 < cylindricalRadius x at hx
  change x 0 = 0
  have hs : x 0 ^ 2 + x 1 ^ 2 = 0 :=
    (Real.sqrt_eq_zero (by positivity)).mp
      (le_antisymm (not_lt.mp hx) (Real.sqrt_nonneg _))
  by_contra hn
  nlinarith [sq_pos_of_ne_zero hn, sq_nonneg (x 1)]

private theorem integrable_rotated_gradient_pairing {w : Space → Space}
    (hw : Measurable w) (hs : HasCompactSupport w) (hb : ∃ M : ℝ, ∀ x, ‖w x‖ ≤ M)
    {ψ : Space → ℝ} (hD : Continuous (fderiv ℝ ψ)) (T : ℝ) :
    let g := fun x : Space => fderiv ℝ ψ x (w x)
    Integrable g ∧ Integrable (fun p : ℝ × Space => g (horizontalRotation p.1 p.2))
      ((volume.restrict (Ioc 0 T)).prod volume) := by
  obtain ⟨R, hR⟩ := hs.isBounded.exists_norm_le
  obtain ⟨M, hM⟩ := hb
  let g := fun x : Space => fderiv ℝ ψ x (w x)
  let F := fun p : ℝ × Space => g (horizontalRotation p.1 p.2)
  let B := Metric.closedBall (0 : Space) R
  let J := Ioc 0 T
  have hB : IsCompact B := isCompact_closedBall _ _
  have hEval : Continuous (fun p : (Space →L[ℝ] ℝ) × Space => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  have hg : Measurable g := hEval.measurable.comp (hD.measurable.prodMk hw)
  have hF : Measurable F := hg.comp continuous_horizontalRotation.measurable
  obtain ⟨L, hL⟩ := hB.exists_bound_of_continuousOn hD.continuousOn
  have hgB {x : Space} (hx : x ∈ B) : ‖g x‖ ≤ L * M :=
    ((fderiv ℝ ψ x).le_opNorm (w x)).trans
      (mul_le_mul (hL x hx) (hM x) (norm_nonneg _) ((norm_nonneg _).trans (hL x hx)))
  have hgs : Function.support g ⊆ B := by
    intro x hx
    have hx' : x ∈ Function.support w := by
      intro hz
      exact hx (by simp [g, hz])
    simpa only [B, Metric.mem_closedBall, dist_zero_right] using hR x (subset_tsupport _ hx')
  refine ⟨(integrableOn_iff_integrable_of_support_subset hgs).mp ?_, ?_⟩
  · apply Measure.integrableOn_of_bounded hB.measure_lt_top.ne hg.aestronglyMeasurable
    filter_upwards [ae_restrict_mem hB.measurableSet] with x hx using hgB hx
  have hball (θ : ℝ) (x : Space) : horizontalRotation θ x ∈ B ↔ x ∈ B := by
    simp only [B, Metric.mem_closedBall, dist_zero_right, horizontalRotation_norm]
  have hsupport : Function.support F ⊆ (univ : Set ℝ) ×ˢ B := by
    intro p hp
    exact ⟨mem_univ _, (hball _ _).mp (hgs hp)⟩
  apply (integrableOn_iff_integrable_of_support_subset hsupport).mp
  have hj : J ×ˢ B ⊆ Icc (0 : ℝ) T ×ˢ B := prod_mono Ioc_subset_Icc_self subset_rfl
  have hK : IsCompact (Icc (0 : ℝ) T ×ˢ B) := isCompact_Icc.prod hB
  have hi : IntegrableOn F (J ×ˢ B) (volume.prod volume) := by
    apply Measure.integrableOn_of_bounded ((measure_mono hj).trans_lt hK.measure_lt_top).ne
      hF.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod hB.measurableSet)] with p hp
    exact hgB ((hball _ _).mpr hp.2)
  simpa only [IntegrableOn, ← Measure.prod_restrict, Measure.restrict_univ] using hi

private theorem integral_rotate_gradient_pairing_eq_zero {w : Space → Space} {q : ℝ → ℝ → ℝ}
    (hq : ∀ x, 0 < cylindricalRadius x → w x = azimuthalVorticity q x)
    {ψ : Space → ℝ} (hψ : ContDiff ℝ 1 ψ) (x : Space) (hx : 0 < cylindricalRadius x) :
    (∫ θ in Ioc 0 (2 * Real.pi), fderiv ℝ ψ (horizontalRotation θ x)
      (w (horizontalRotation θ x))) = 0 := by
  let a := q (cylindricalRadius x) (x 2) / cylindricalRadius x
  let f := fun θ => fderiv ℝ ψ (horizontalRotation θ x) (w (horizontalRotation θ x))
  change (∫ θ in Ioc 0 (2 * Real.pi), f θ) = 0
  have hp (θ : ℝ) : f θ =
      a * fderiv ℝ ψ (horizontalRotation θ x) (angularVector (horizontalRotation θ x)) := by
    have hr := horizontalRotation_cylindricalRadius θ x
    have hz := horizontalRotation_axial θ x
    have hrad : 0 < cylindricalRadius (horizontalRotation θ x) := by rwa [hr]
    have hwq := hq (horizontalRotation θ x) hrad
    simp only [f, hwq, azimuthalVorticity, hr, hz, map_smul, smul_eq_mul, a, angularVector]
  have hd (θ : ℝ) : HasDerivAt (fun t => a * ψ (horizontalRotation t x)) (f θ) θ := by
    have hdψ := (hψ.differentiable one_ne_zero (horizontalRotation θ x)).hasFDerivAt
    rw [hp]
    exact (hdψ.comp_hasDerivAt θ (hasDerivAt_horizontalRotation θ x)).const_mul a
  have hparam : Continuous (fun θ : ℝ => (θ, x)) := continuous_id.prodMk continuous_const
  have hrot : Continuous (fun θ => horizontalRotation θ x) :=
    continuous_horizontalRotation.comp hparam
  have hc : Continuous f := by
    rw [funext hp]
    exact continuous_const.mul (((hψ.continuous_fderiv one_ne_zero).comp hrot).clm_apply
      (continuous_angularVector.comp hrot))
  have hT : 0 ≤ 2 * Real.pi := mul_nonneg two_pos.le Real.pi_pos.le
  calc
    (∫ θ in Ioc 0 (2 * Real.pi), f θ) = ∫ θ in 0..(2 * Real.pi), f θ :=
      (intervalIntegral.integral_of_le hT).symm
    _ = a * ψ (horizontalRotation (2 * Real.pi) x) - a * ψ (horizontalRotation 0 x) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hd θ)
        (hc.intervalIntegrable 0 (2 * Real.pi))
    _ = a * ψ x - a * ψ x := congrArg₂ (· - ·)
      (congrArg (fun y => a * ψ y) (horizontalRotation_two_pi x))
      (congrArg (fun y => a * ψ y) (horizontalRotation_zero x))
    _ = 0 := sub_self _

/-- A bounded Borel field with compact support is weakly divergence free if it has
azimuthal form at every point of positive cylindrical radius. The gradient pairing
is integrable, and the values at cylindrical radius zero are arbitrary. -/
theorem azimuthalVorticity_gradient_pairing {w : Space → Space} {q : ℝ → ℝ → ℝ}
    (hw : Measurable w) (hs : HasCompactSupport w) (hb : ∃ M : ℝ, ∀ x, ‖w x‖ ≤ M)
    (hq : ∀ x, 0 < cylindricalRadius x → w x = azimuthalVorticity q x)
    {ψ : Space → ℝ} (hψ : ContDiff ℝ 1 ψ) :
    Integrable (fun x => fderiv ℝ ψ x (w x)) ∧ (∫ x, fderiv ℝ ψ x (w x)) = 0 := by
  let g := fun x : Space => fderiv ℝ ψ x (w x)
  let F := fun p : ℝ × Space => g (horizontalRotation p.1 p.2)
  let T := 2 * Real.pi
  let J := Ioc 0 T
  have hT : 0 < T := mul_pos two_pos Real.pi_pos
  have ⟨hgi, hFi⟩ := integrable_rotated_gradient_pairing hw hs hb
    (hψ.continuous_fderiv one_ne_zero) T
  refine ⟨hgi, ?_⟩
  have hrotation (θ : ℝ) : (∫ x : Space, F (θ, x)) = ∫ x : Space, g x :=
    (horizontalRotationEquiv θ).measurePreserving.integral_comp
      (horizontalRotationEquiv θ).toMeasurableEquiv.measurableEmbedding g
  have hs := integral_integral_swap (f := fun θ x => F (θ, x)) hFi
  have hright : (∫ x, ∫ θ in J, F (θ, x)) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [ae_cylindricalRadius_pos] with x hx using
      integral_rotate_gradient_pairing_eq_zero hq hψ x hx
  have hzero : (∫ θ in J, (∫ x : Space, g x)) = 0 := by
    change (∫ θ in J, ∫ x, F (θ, x)) = (∫ x, ∫ θ in J, F (θ, x)) at hs
    simpa only [hrotation, hright] using hs
  rw [setIntegral_const, smul_eq_mul] at hzero
  have hvol : volume.real J = T := by
    change (volume J).toReal = T
    simp only [J, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal hT.le]
  rw [hvol] at hzero
  exact (mul_eq_zero.mp hzero).resolve_left hT.ne'

/-- Borel measurability of the meridional amplitude gives a Borel Cartesian field. -/
theorem measurable_azimuthalVorticity {q : ℝ → ℝ → ℝ} (hq : Measurable (Function.uncurry q)) :
    Measurable (azimuthalVorticity q) := by
  have hr := cylindricalRadius_lipschitz.continuous.measurable
  have hz := (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) (2 : Fin 3)).measurable
  exact ((hq.comp (hr.prodMk hz)).div hr).smul continuous_angularVector.measurable

/-- A bounded, compactly supported representative of a Borel meridional amplitude
has the same integrable gradient pairing after arbitrary changes at radius zero. -/
theorem azimuthalVorticity_gradient_pairing_of_measurable_amplitude
    {w : Space → Space} {q : ℝ → ℝ → ℝ} (hm : Measurable (Function.uncurry q))
    (hs : HasCompactSupport (azimuthalVorticity q))
    (hb : ∃ M : ℝ, ∀ x, ‖azimuthalVorticity q x‖ ≤ M)
    (hq : ∀ x, 0 < cylindricalRadius x → w x = azimuthalVorticity q x)
    {ψ : Space → ℝ} (hψ : ContDiff ℝ 1 ψ) :
    Integrable (fun x => fderiv ℝ ψ x (w x)) ∧ (∫ x, fderiv ℝ ψ x (w x)) = 0 := by
  obtain ⟨hi, hz⟩ := azimuthalVorticity_gradient_pairing (measurable_azimuthalVorticity hm)
    hs hb (fun _ _ => rfl) hψ
  have he : (fun x => fderiv ℝ ψ x (w x)) =ᵐ[volume]
      (fun x => fderiv ℝ ψ x (azimuthalVorticity q x)) := by
    filter_upwards [ae_cylindricalRadius_pos] with x hx using congrArg (fderiv ℝ ψ x) (hq x hx)
  exact ⟨hi.congr he.symm, (integral_congr_ae he).trans hz⟩

/-- The same cancellation expressed as the meridional integral of the
angular derivative of the test function. Each angular derivative is continuous. -/
theorem azimuthalVorticity_gradient_pairing_eq_cylindrical_integral
    {w : Space → Space} {q : ℝ → ℝ → ℝ} (hw : Measurable w)
    (hs : HasCompactSupport w) (hb : ∃ M : ℝ, ∀ x, ‖w x‖ ≤ M)
    (hq : ∀ x, 0 < cylindricalRadius x → w x = azimuthalVorticity q x)
    {ψ : Space → ℝ} (hψ : ContDiff ℝ 1 ψ) :
    (∫ x, fderiv ℝ ψ x (w x)) = ∫ p : ℝ × ℝ in {p | 0 < p.1}, q p.1 p.2 *
      (∫ θ in 0..(2 * Real.pi), deriv (fun t : ℝ =>
        ψ (WithLp.toLp 2 ![p.1 * Real.cos t, p.1 * Real.sin t, p.2])) θ) := by
  have hD : Continuous (fderiv ℝ ψ) := hψ.continuous_fderiv one_ne_zero
  have hcircle (r z : ℝ) : (∫ θ in 0..(2 * Real.pi), deriv (fun t : ℝ =>
      ψ (WithLp.toLp 2 ![r * Real.cos t, r * Real.sin t, z])) θ) = 0 := by
    let x : Space := WithLp.toLp 2 ![r, 0, z]
    let f := fun θ => ψ (horizontalRotation θ x)
    have hf (θ : ℝ) : f θ = ψ (WithLp.toLp 2 ![r * Real.cos θ, r * Real.sin θ, z]) :=
      congrArg ψ (horizontalRotation_meridional θ r z)
    have hd (θ : ℝ) : HasDerivAt f
        (fderiv ℝ ψ (horizontalRotation θ x) (angularVector (horizontalRotation θ x))) θ :=
      ((hψ.differentiable one_ne_zero _).hasFDerivAt).comp_hasDerivAt θ
        (hasDerivAt_horizontalRotation θ x)
    have hparam : Continuous (fun θ : ℝ => (θ, x)) := continuous_id.prodMk continuous_const
    have hrot : Continuous (fun θ => horizontalRotation θ x) :=
      continuous_horizontalRotation.comp hparam
    have hc : Continuous (deriv f) := by
      rw [funext (fun θ => (hd θ).deriv)]
      exact (hD.comp hrot).clm_apply (continuous_angularVector.comp hrot)
    calc
      _ = ∫ θ in 0..(2 * Real.pi), deriv f θ := by rw [funext hf]
      _ = f (2 * Real.pi) - f 0 :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun θ _ => (hd θ).deriv.symm ▸ hd θ) (hc.intervalIntegrable 0 (2 * Real.pi))
      _ = ψ x - ψ x := congrArg₂ (· - ·) (congrArg ψ (horizontalRotation_two_pi x))
        (congrArg ψ (horizontalRotation_zero x))
      _ = 0 := sub_self _
  rw [(azimuthalVorticity_gradient_pairing hw hs hb hq hψ).2]
  simp only [hcircle, mul_zero, integral_zero]

/-- Restriction by a measurable set of meridional coordinates preserves
weak divergence freedom and integrability of the gradient pairing. -/
theorem azimuthalVorticity_indicator_gradient_pairing {w : Space → Space} {q : ℝ → ℝ → ℝ}
    (hw : Measurable w) (hs : HasCompactSupport w) (hb : ∃ M : ℝ, ∀ x, ‖w x‖ ≤ M)
    (hq : ∀ x, 0 < cylindricalRadius x → w x = azimuthalVorticity q x)
    {S : Set (ℝ × ℝ)} (hS : MeasurableSet S) {ψ : Space → ℝ} (hψ : ContDiff ℝ 1 ψ) :
    let v := ((fun x : Space => (cylindricalRadius x, x 2)) ⁻¹' S).indicator w
    Integrable (fun x => fderiv ℝ ψ x (v x)) ∧ (∫ x, fderiv ℝ ψ x (v x)) = 0 := by
  let V := (fun x : Space => (cylindricalRadius x, x 2)) ⁻¹' S
  let a := fun r z => S.indicator (Function.uncurry q) (r, z)
  change Integrable (fun x => fderiv ℝ ψ x (V.indicator w x)) ∧
    (∫ x, fderiv ℝ ψ x (V.indicator w x)) = 0
  have hV : MeasurableSet V :=
    (cylindricalRadius_lipschitz.continuous.prodMk (PiLp.continuous_apply 2 _ (2 : Fin 3))).measurable hS
  apply azimuthalVorticity_gradient_pairing (q := a) (hw.indicator hV) ?_ ?_ ?_ hψ
  · refine HasCompactSupport.of_support_subset_isCompact hs ?_
    intro x hx
    apply subset_tsupport
    intro hz
    exact hx (by by_cases h : x ∈ V <;> simp [h, hz])
  · obtain ⟨M, hM⟩ := hb
    refine ⟨M, fun x => ?_⟩
    exact (norm_indicator_le_norm_self _ _).trans (hM x)
  · intro x hx
    by_cases h : (cylindricalRadius x, x 2) ∈ S
    · have h' : x ∈ V := h
      simp only [indicator_of_mem h', hq x hx, azimuthalVorticity, a, indicator_of_mem h,
        Function.uncurry_apply_pair]
    · have h' : x ∉ V := h
      simp only [azimuthalVorticity, a, indicator_of_notMem h', indicator_of_notMem h,
        zero_div, zero_smul]

private theorem norm_eq_cylindrical (x : Space) :
    ‖x‖ = Real.sqrt (cylindricalRadius x ^ 2 + x 2 ^ 2) := by
  have hr : cylindricalRadius x ^ 2 = x 0 ^ 2 + x 1 ^ 2 := Real.sq_sqrt (by positivity)
  rw [hr, ← Real.sqrt_sq (norm_nonneg x), EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]

/-- In particular, either side of a spherical cut preserves the gradient
pairing identity. Use `Iio ρ` for the interior and `Ici ρ` for the exterior. -/
theorem azimuthalVorticity_norm_indicator_gradient_pairing {w : Space → Space} {q : ℝ → ℝ → ℝ}
    (hw : Measurable w) (hs : HasCompactSupport w) (hb : ∃ M : ℝ, ∀ x, ‖w x‖ ≤ M)
    (hq : ∀ x, 0 < cylindricalRadius x → w x = azimuthalVorticity q x)
    {U : Set ℝ} (hU : MeasurableSet U) {ψ : Space → ℝ} (hψ : ContDiff ℝ 1 ψ) :
    let v := {x : Space | ‖x‖ ∈ U}.indicator w
    Integrable (fun x => fderiv ℝ ψ x (v x)) ∧ (∫ x, fderiv ℝ ψ x (v x)) = 0 := by
  let S := (fun p : ℝ × ℝ => Real.sqrt (p.1 ^ 2 + p.2 ^ 2)) ⁻¹' U
  have hS : MeasurableSet S :=
    ((continuous_fst.pow 2).add (continuous_snd.pow 2)).sqrt.measurable hU
  have hpreimage : (fun x : Space => (cylindricalRadius x, x 2)) ⁻¹' S = {x : Space | ‖x‖ ∈ U} := by
    ext x
    change Real.sqrt (cylindricalRadius x ^ 2 + x 2 ^ 2) ∈ U ↔ ‖x‖ ∈ U
    rw [← norm_eq_cylindrical]
  simpa only [hpreimage] using azimuthalVorticity_indicator_gradient_pairing hw hs hb hq hS hψ

private theorem cartesianInitialVorticity_gradient_pairing {α : ℝ} (χ : RingCutoff)
    (hα₀ : 0 < α) (hα : α < 1/3) {ψ : Space → ℝ} (hψ : ContDiff ℝ 1 ψ) :
    Integrable (fun x => fderiv ℝ ψ x (cartesianInitialVorticity α χ x)) ∧
      (∫ x, fderiv ℝ ψ x (cartesianInitialVorticity α χ x)) = 0 := by
  have hc := cartesianInitialVorticity_continuous χ hα₀ hα
  have hs := cartesianInitialVorticity_hasCompactSupport χ hα₀ hα
  exact azimuthalVorticity_gradient_pairing (q := initialVorticity α χ)
    hc.measurable hs (hs.exists_bound_of_continuous hc) (fun _ _ => rfl) hψ

/-- The pairing of the initial vorticity with a continuous gradient is integrable. -/
theorem cartesianInitialVorticity_gradient_integrable {α : ℝ} (χ : RingCutoff)
    (hα₀ : 0 < α) (hα : α < 1/3) {ψ : Space → ℝ} (hψ : ContDiff ℝ 1 ψ) :
    Integrable (fun x => fderiv ℝ ψ x (cartesianInitialVorticity α χ x)) :=
  (cartesianInitialVorticity_gradient_pairing χ hα₀ hα hψ).1

/-- The initial Cartesian vorticity is weakly divergence free. -/
theorem cartesianInitialVorticity_weakly_divergence_free {α : ℝ} (χ : RingCutoff)
    (hα₀ : 0 < α) (hα : α < 1/3) {ψ : Space → ℝ} (hψ : ContDiff ℝ 1 ψ) :
    (∫ x, fderiv ℝ ψ x (cartesianInitialVorticity α χ x)) = 0 :=
  (cartesianInitialVorticity_gradient_pairing χ hα₀ hα hψ).2

end

end EulerBlowup
