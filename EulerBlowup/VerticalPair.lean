import EulerBlowup.VerticalPairIntegrability
import EulerBlowup.RingMeasure
import EulerBlowup.InitialSupport

/-! The vertical self-interaction identity for a transported upper ring and
its reflected lower ring. -/

namespace EulerBlowup

open MeasureTheory MeasureTheory.Measure Filter Set
open scoped ENNReal NNReal

noncomputable section

local notation "Plane" => ℝ × ℝ

/-- A compact positive ring with bounded planar label density has a strictly
negative averaged vertical self-velocity. The pair integrals and
the average are absolutely integrable. -/
theorem verticalPair_symmetrized {μ : Measure Plane} [IsFiniteMeasure μ] {C : ℝ≥0}
    (hμ : μ ≤ (C : ℝ≥0∞) • volume) (hμ₀ : 0 < μ univ) {s : Set Plane}
    (hs : ∀ᵐ x ∂μ, x ∈ s) (hcpt : IsCompact s) {φ : Plane → Plane} (hφ : Continuous φ)
    (hpos : ∀ x ∈ s, 0 < (φ x).1 ∧ 0 < (φ x).2) {c : ℝ} (hc : 0 < c)
    (hsep : ∀ x ∈ s, ∀ y ∈ s, c*‖x-y‖ ≤ ‖φ x-φ y‖) :
    Integrable (verticalPairVelocity μ φ) μ ∧
    (∀ b : Bool, Integrable (fun p : (Plane × Plane) × ℝ =>
      verticalPairSymmetricKernel b (φ p.1.1) (φ p.1.2) p.2) ((μ.prod μ).prod verticalPairAngleMeasure)) ∧
    (∫ x, verticalPairVelocity μ φ x ∂μ) =
      -(8*Real.pi)⁻¹ * (∫ x, ∫ y, ∫ θ, verticalPairSymmetricKernel false (φ x) (φ y) θ
        ∂verticalPairAngleMeasure ∂μ ∂μ) +
      (8*Real.pi)⁻¹ * (∫ x, ∫ y, ∫ θ, verticalPairSymmetricKernel true (φ x) (φ y) θ
        ∂verticalPairAngleMeasure ∂μ ∂μ) ∧
    (∫ x, verticalPairVelocity μ φ x ∂μ) < 0 := by
  have hne : s.Nonempty := by
    by_contra hn
    have hsu : s =ᵐ[μ] (univ : Set Plane) := by
      filter_upwards [hs] with x hx
      change (x ∈ s) = True
      exact eq_true hx
    have h := measure_congr hsu
    rw [not_nonempty_iff_eq_empty.mp hn, measure_empty] at h
    exact hμ₀.ne' h.symm
  have hcont : ContinuousOn (fun x => (φ x).1) s := (continuous_fst.comp hφ).continuousOn
  obtain ⟨x₀, hx₀, hmin⟩ := hcpt.exists_isMinOn hne hcont
  obtain ⟨x₁, hx₁, hmax⟩ := hcpt.exists_isMaxOn hne hcont
  exact verticalPair_symmetrized_of_integrable hμ₀ (hs.mono hpos)
    (verticalPair_kernel_integrable hμ hs hφ.measurable (hpos x₀ hx₀).1 hc
      (fun _ hx => hmin hx) (fun _ hx => hmax hx) (fun x hx => (hpos x hx).2.le) hsep)

/-- Each upper ring of the prescribed datum is a compact set of meridional labels. -/
theorem isCompact_upperRing {α : ℝ} (χ : RingCutoff) (n : ℕ)
    (hα₀ : 0 < α) (hα : α < 1/3) : IsCompact (upperRing α χ n) := by
  have hclosed : IsClosed (upperRing α χ n) := by
    have heq : upperRing α χ n =
        (fun p : Plane => p.1 / initialR α n) ⁻¹' tsupport χ.toFun ∩
        (fun p : Plane => p.2 / initialZ α n) ⁻¹' tsupport χ.toFun := by
      ext p
      constructor
      · exact fun hp => hp.2.2
      · rintro ⟨hr, hz⟩
        have ha := initialR_pos α hα₀ hα n
        have hb := initialZ_pos α n
        have hr' := (lt_div_iff₀ ha).mp (χ.tsupport_subset hr).1
        have hz' := (lt_div_iff₀ hb).mp (χ.tsupport_subset hz).1
        exact ⟨by linarith, by linarith, hr, hz⟩
    rw [heq]
    exact ((isClosed_tsupport _).preimage (continuous_fst.div_const _)).inter
      ((isClosed_tsupport _).preimage (continuous_snd.div_const _))
  refine (isCompact_Icc.prod isCompact_Icc : IsCompact
    (Icc (initialR α n) (2*initialR α n) ×ˢ Icc (initialZ α n) (2*initialZ α n))).of_isClosed_subset
    hclosed ?_
  intro x hx
  obtain ⟨hr, hr'⟩ := upperRing_radial_bounds hα₀ hα hx
  obtain ⟨hz, hz'⟩ := upperRing_axial_bounds hx
  exact ⟨⟨hr.le, hr'.le⟩, hz.le, hz'.le⟩

/-- The initial ring measure has bounded density with respect to planar volume. -/
theorem ringMeasure_le_smul_volume {α : ℝ} (χ : RingCutoff) (n : ℕ)
    (hα₀ : 0 < α) (hα : α < 1/3) :
    ∃ C : ℝ≥0, ringMeasure α χ n ≤ (C : ℝ≥0∞) • volume := by
  let C : ℝ≥0 := ⟨(2*initialR α n)^α,
    Real.rpow_nonneg (by positivity [initialR_pos α hα₀ hα n]) _⟩
  have hρ : ∀ᵐ x ∂(volume : Measure Plane).restrict (upperRing α χ n),
      ENNReal.ofReal (ringSourceDensity α χ n x) ≤ (C : ℝ≥0∞) := by
    filter_upwards [ae_restrict_mem (measurableSet_upperRing α χ n)] with x hx
    rw [ENNReal.coe_nnreal_eq]
    apply ENNReal.ofReal_le_ofReal
    have hχ := mul_le_one₀ (χ.le_one (x.1 / initialR α n)) (χ.nonneg (x.2 / initialZ α n))
      (χ.le_one (x.2 / initialZ α n))
    have hr : 0 < x.1 := hx.1
    exact (mul_le_of_le_one_right (Real.rpow_nonneg hr.le _) hχ).trans
      (Real.rpow_le_rpow hr.le (upperRing_radial_bounds hα₀ hα hx).2.le hα₀.le)
  refine ⟨C, ?_⟩
  unfold ringMeasure
  calc
    _ ≤ ((volume : Measure Plane).restrict (upperRing α χ n)).withDensity (fun _ => (C : ℝ≥0∞)) :=
      withDensity_mono hρ
    _ = (C : ℝ≥0∞) • (volume : Measure Plane).restrict (upperRing α χ n) := withDensity_const _
    _ ≤ _ := by
      intro t
      simp only [Measure.smul_apply, smul_eq_mul]
      exact mul_le_mul_right (Measure.restrict_le_self t) _

private theorem ringMeasure_pos_univ {α : ℝ} (χ : RingCutoff) (n : ℕ) (hα₀ : 0 < α) (hα : α < 1/3) :
    0 < ringMeasure α χ n univ := by
  have hl := ringMeasure_mass_lower_quarter α χ n hα₀ hα
  have hR := initialR_pos α hα₀ hα n
  have hZ := initialZ_pos α n
  exact (ENNReal.toReal_pos_iff.mp ((by positivity : 0 < initialR α n ^ (1+α) * initialZ α n / 4).trans_le hl)).1

/-- The signed vertical mean for the prescribed label measure on a single
ring at a fixed time. The transport is continuous, preserves positivity of
the meridional coordinates on the ring, and has a Lipschitz inverse there. -/
theorem verticalPair_symmetrized_ring {α : ℝ} (χ : RingCutoff) (n : ℕ)
    (hα₀ : 0 < α) (hα : α < 1/3) {φ : Plane → Plane} (hφ : Continuous φ)
    (hpos : ∀ x ∈ upperRing α χ n, 0 < (φ x).1 ∧ 0 < (φ x).2) {c : ℝ} (hc : 0 < c)
    (hsep : ∀ x ∈ upperRing α χ n, ∀ y ∈ upperRing α χ n, c*‖x-y‖ ≤ ‖φ x-φ y‖) :
    let μ := ringMeasure α χ n
    Integrable (verticalPairVelocity μ φ) μ ∧
    (∀ b : Bool, Integrable (fun p : (Plane × Plane) × ℝ =>
      verticalPairSymmetricKernel b (φ p.1.1) (φ p.1.2) p.2) ((μ.prod μ).prod verticalPairAngleMeasure)) ∧
    (∫ x, verticalPairVelocity μ φ x ∂μ) =
      -(8*Real.pi)⁻¹ * (∫ x, ∫ y, ∫ θ, verticalPairSymmetricKernel false (φ x) (φ y) θ
        ∂verticalPairAngleMeasure ∂μ ∂μ) +
      (8*Real.pi)⁻¹ * (∫ x, ∫ y, ∫ θ, verticalPairSymmetricKernel true (φ x) (φ y) θ
        ∂verticalPairAngleMeasure ∂μ ∂μ) ∧
    (∫ x, verticalPairVelocity μ φ x ∂μ) < 0 := by
  letI := ringMeasure_isFiniteMeasure α χ n hα₀ hα
  obtain ⟨C, hC⟩ := ringMeasure_le_smul_volume χ n hα₀ hα
  exact verticalPair_symmetrized hC (ringMeasure_pos_univ χ n hα₀ hα)
    (ringMeasure_ae_mem_upperRing α χ n) (isCompact_upperRing χ n hα₀ hα) hφ hpos hc hsep

end

end EulerBlowup
