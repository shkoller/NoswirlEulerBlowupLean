import EulerBlowup.VerticalPairSymmetry
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Group.Integral

/-! An integrable angular bound for the direct vertical pair denominator. -/

namespace EulerBlowup

open MeasureTheory Set Filter

noncomputable section

local notation "Plane" => ℝ × ℝ

private def quadraticInverse (a b θ : ℝ) : ℝ := (a^2 + b^2*θ^2)⁻¹

private theorem quadraticInverse_nonneg (a b θ : ℝ) : 0 ≤ quadraticInverse a b θ := by
  unfold quadraticInverse
  positivity

private theorem quadraticInverse_scale {a b : ℝ} (ha : 0 < a) (θ : ℝ) :
    quadraticInverse a b θ = (a^2)⁻¹ * (1+((b/a)*θ)^2)⁻¹ := by
  have he : a^2 + b^2*θ^2 = a^2 * (1+((b/a)*θ)^2) := by
    field_simp [ha.ne']
  rw [quadraticInverse, he, mul_inv]

private theorem quadraticInverse_integrable {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Integrable (quadraticInverse a b) := by
  rw [funext (quadraticInverse_scale (b := b) ha)]
  exact (integrable_inv_one_add_sq.comp_mul_left' (div_ne_zero hb.ne' ha.ne')).const_mul _

private theorem integral_quadraticInverse {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∫ θ, quadraticInverse a b θ) = Real.pi / (a*b) := by
  simp_rw [quadraticInverse_scale ha]
  rw [integral_const_mul, Measure.integral_comp_mul_left (fun x : ℝ => (1+x^2)⁻¹) (b/a),
    integral_univ_inv_one_add_sq,
    abs_of_nonneg (inv_nonneg.mpr (div_nonneg hb.le ha.le)), smul_eq_mul]
  field_simp

private theorem angular_quadratic_lower {x y : Plane} {a e : ℝ}
    (he : 0 < e) (hx : e ≤ x.1) (hy : e ≤ y.1)
    (ha : a^2 ≤ (x.1-y.1)^2+(x.2-y.2)^2) {θ : ℝ} (hθ : |θ| ≤ Real.pi) :
    a^2 + (2*e/Real.pi)^2*θ^2 ≤ verticalPairDenominator false x y θ := by
  have hcos : 2 / Real.pi ^ 2 * θ ^ 2 ≤ 1-Real.cos θ := by
    linarith [Real.cos_le_one_sub_mul_cos_sq hθ]
  have hrad : e^2 ≤ x.1*y.1 := by
    exact (pow_two e).le.trans (mul_le_mul hx hy he.le (he.le.trans hx))
  have hweight : (2*e/Real.pi)^2*θ^2 ≤ 2*x.1*y.1*(1-Real.cos θ) := by
    calc
      _ = 2*e^2 * (2/Real.pi^2*θ^2) := by ring
      _ ≤ (2*(x.1*y.1)) * (2/Real.pi^2*θ^2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrad (by norm_num)) (by positivity)
      _ ≤ (2*(x.1*y.1)) * (1-Real.cos θ) :=
        mul_le_mul_of_nonneg_left hcos (by positivity [he.le.trans hx, he.le.trans hy])
      _ = _ := by ring
  change _ ≤ (x.1-y.1)^2 + 2*x.1*y.1*(1-Real.cos θ) + (x.2-y.2)^2
  linarith only [ha, hweight]

private theorem inverse_denominator_angular_majorant {x y : Plane} {a e : ℝ}
    (ha₀ : 0 < a) (he : 0 < e) (hx : e ≤ x.1) (hy : e ≤ y.1)
    (ha : a^2 ≤ (x.1-y.1)^2+(x.2-y.2)^2)
    {θ : ℝ} (hθ : θ ∈ Ioc 0 (2*Real.pi)) :
    (verticalPairDenominator false x y θ)⁻¹ ≤
      quadraticInverse a (2*e/Real.pi) θ + quadraticInverse a (2*e/Real.pi) (2*Real.pi-θ) := by
  by_cases hp : θ ≤ Real.pi
  · have hlow := angular_quadratic_lower he hx hy ha (by rwa [abs_of_pos hθ.1] : |θ| ≤ Real.pi)
    exact (inv_anti₀ (by positivity : 0 < a^2 + (2*e/Real.pi)^2*θ^2) hlow).trans
      (le_add_of_nonneg_right (quadraticInverse_nonneg _ _ _))
  · have hlow := angular_quadratic_lower he hx hy ha (θ := 2*Real.pi-θ) (by
      rw [abs_of_nonneg (sub_nonneg.mpr hθ.2)]
      linarith [lt_of_not_ge hp])
    have heq : verticalPairDenominator false x y (2*Real.pi-θ) =
        verticalPairDenominator false x y θ := by
      simp only [verticalPairDenominator, verticalPairHorizontal, Real.cos_two_pi_sub]
    rw [heq] at hlow
    exact (inv_anti₀ (by positivity : 0 < a^2 + (2*e/Real.pi)^2*(2*Real.pi-θ)^2) hlow).trans
      (le_add_of_nonneg_left (quadraticInverse_nonneg _ _ _))

/-- If the squared meridional separation is at least `a²` and both radii
are at least `e`, the angular integral of the inverse squared distance is
at most `2π/(a(2e/π))`. -/
theorem verticalPair_inverseDenominator_angle_bound {x y : Plane} {a e : ℝ}
    (ha₀ : 0 < a) (he : 0 < e) (hx : e ≤ x.1) (hy : e ≤ y.1)
    (ha : a^2 ≤ (x.1-y.1)^2+(x.2-y.2)^2) :
    Integrable (fun θ => (verticalPairDenominator false x y θ)⁻¹) verticalPairAngleMeasure ∧
    (∫ θ, ‖(verticalPairDenominator false x y θ)⁻¹‖ ∂verticalPairAngleMeasure) ≤
      (2*Real.pi)/(a*(2*e/Real.pi)) := by
  let b := 2*e/Real.pi
  let g := fun θ => (verticalPairDenominator false x y θ)⁻¹
  let f := quadraticInverse a b
  let M := fun θ => f θ + f (2*Real.pi-θ)
  have hb : 0 < b := by dsimp only [b]; positivity [Real.pi_pos]
  have hf : Integrable f := quadraticInverse_integrable ha₀ hb
  have hfr : Integrable (fun θ => f (2*Real.pi-θ)) := (integrable_comp_sub_left f _).2 hf
  have hM : Integrable M := hf.add hfr
  have hnn (θ : ℝ) : 0 ≤ g θ := inv_nonneg.mpr
    (verticalPairDenominator_nonneg false (he.le.trans hx) (he.le.trans hy) θ)
  have hmeas : Measurable g := by
    unfold g verticalPairDenominator verticalPairHorizontal
    fun_prop
  have hle : ∀ᵐ θ ∂verticalPairAngleMeasure, ‖g θ‖ ≤ M θ := by
    have hmem := ae_restrict_mem (μ := volume) (s := Ioc (0 : ℝ) (2*Real.pi)) measurableSet_Ioc
    filter_upwards [hmem] with θ hθ
    rw [Real.norm_of_nonneg (hnn θ)]
    exact inverse_denominator_angular_majorant ha₀ he hx hy ha hθ
  have hInt : Integrable g verticalPairAngleMeasure := hM.integrableOn.mono' hmeas.aestronglyMeasurable hle
  refine ⟨hInt, ?_⟩
  calc
    _ ≤ ∫ θ, M θ ∂verticalPairAngleMeasure := integral_mono_ae hInt.norm hM.integrableOn hle
    _ ≤ ∫ θ, M θ := integral_mono_measure Measure.restrict_le_self
      (.of_forall fun θ => add_nonneg (quadraticInverse_nonneg _ _ _) (quadraticInverse_nonneg _ _ _)) hM
    _ = _ := by
      rw [show M = _ from rfl, integral_add hf hfr, integral_sub_left_eq_self f volume, integral_quadraticInverse ha₀ hb]
      change _ = (2*Real.pi)/(a*b)
      ring

end

end EulerBlowup
