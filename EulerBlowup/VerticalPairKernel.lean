import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! The direct and reflected kernels in the vertical velocity of a vortex ring. -/

namespace EulerBlowup

open MeasureTheory Filter Set

noncomputable section

local notation "Plane" => ℝ × ℝ

/-- The squared horizontal separation between the observation point and the
inducing point at angle `θ`. -/
def verticalPairHorizontal (x y : Plane) (θ : ℝ) : ℝ :=
  (x.1-y.1)^2 + 2*x.1*y.1*(1-Real.cos θ)

/-- The squared distance to the inducing point or its axial reflection. -/
def verticalPairDenominator (reflected : Bool) (x y : Plane) (θ : ℝ) : ℝ :=
  verticalPairHorizontal x y θ + (x.2-(if reflected then -y.2 else y.2))^2

/-- The vertical numerator before pairing the two orderings of the labels. -/
def verticalPairNumerator (x y : Plane) (θ : ℝ) : ℝ := y.1*(x.1*Real.cos θ-y.1)

/-- The unnormalized ordered vertical kernel. The inverse sets the value
at zero distance to zero. -/
def verticalPairKernel (reflected : Bool) (x y : Plane) (θ : ℝ) : ℝ :=
  let D := verticalPairDenominator reflected x y θ
  verticalPairNumerator x y θ * (D * Real.sqrt D)⁻¹

/-- The numerator obtained by exchanging the observing and inducing labels. -/
def verticalPairSymmetricKernel (reflected : Bool) (x y : Plane) (θ : ℝ) : ℝ :=
  let D := verticalPairDenominator reflected x y θ
  verticalPairHorizontal x y θ * (D * Real.sqrt D)⁻¹

theorem verticalPair_weight_eq_rpow {d : ℝ} (hd : 0 ≤ d) :
    (d * Real.sqrt d)⁻¹ = d^(-(3/2 : ℝ)) := by
  rcases eq_or_lt_of_le hd with rfl | h
  · simp [Real.zero_rpow (by norm_num : -(3/2 : ℝ) ≠ 0)]
  · rw [Real.rpow_neg hd, Real.sqrt_eq_rpow]
    nth_rw 1 [← Real.rpow_one d]
    rw [← Real.rpow_add h]
    norm_num

theorem verticalPairDenominator_comm (b : Bool) (x y : Plane) (θ : ℝ) :
    verticalPairDenominator b x y θ = verticalPairDenominator b y x θ := by
  cases b <;> simp [verticalPairDenominator, verticalPairHorizontal] <;> ring

theorem verticalPairDenominator_reflected (x y : Plane) (θ : ℝ) :
    verticalPairDenominator true x y θ = verticalPairDenominator false x y θ + 4*x.2*y.2 := by
  simp [verticalPairDenominator]
  ring

theorem verticalPairNumerator_add_swap (x y : Plane) (θ : ℝ) :
    verticalPairNumerator x y θ + verticalPairNumerator y x θ = -verticalPairHorizontal x y θ := by
  unfold verticalPairNumerator verticalPairHorizontal
  ring

theorem verticalPairKernel_add_swap (b : Bool) (x y : Plane) (θ : ℝ) :
    verticalPairKernel b x y θ + verticalPairKernel b y x θ = -verticalPairSymmetricKernel b x y θ := by
  unfold verticalPairKernel verticalPairSymmetricKernel
  rw [← verticalPairDenominator_comm b x y θ, ← add_mul, verticalPairNumerator_add_swap, neg_mul]

theorem verticalPairHorizontal_nonneg {x y : Plane} (hx : 0 ≤ x.1) (hy : 0 ≤ y.1) (θ : ℝ) :
    0 ≤ verticalPairHorizontal x y θ :=
  add_nonneg (sq_nonneg _) (mul_nonneg (by positivity) (sub_nonneg.mpr (Real.cos_le_one θ)))

theorem verticalPairDenominator_nonneg (b : Bool) {x y : Plane}
    (hx : 0 ≤ x.1) (hy : 0 ≤ y.1) (θ : ℝ) : 0 ≤ verticalPairDenominator b x y θ :=
  add_nonneg (verticalPairHorizontal_nonneg hx hy θ) (sq_nonneg _)

theorem verticalPairSymmetricKernel_eq_rpow (b : Bool) {x y : Plane} (hx : 0 ≤ x.1) (hy : 0 ≤ y.1)
    (θ : ℝ) : verticalPairSymmetricKernel b x y θ =
      verticalPairHorizontal x y θ * verticalPairDenominator b x y θ ^ (-(3/2 : ℝ)) := by
  rw [verticalPairSymmetricKernel, verticalPair_weight_eq_rpow (verticalPairDenominator_nonneg b hx hy θ)]

theorem verticalPairHorizontal_pos {x y : Plane} (hx : 0 < x.1) (hy : 0 < y.1)
    {θ : ℝ} (hθ : θ ∈ Ioo 0 (2*Real.pi)) : 0 < verticalPairHorizontal x y θ := by
  have hcos : Real.cos θ < 1 := by
    refine lt_of_le_of_ne (Real.cos_le_one _) fun h => ?_
    exact hθ.1.ne' ((Real.cos_eq_one_iff_of_lt_of_lt (by linarith [hθ.1,Real.pi_pos]) hθ.2).mp h)
  exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos (by positivity) (sub_pos.mpr hcos))

theorem verticalPairSymmetricKernel_reflected_lt {x y : Plane}
    (hxr : 0 < x.1) (hyr : 0 < y.1) (hxz : 0 < x.2) (hyz : 0 < y.2)
    {θ : ℝ} (hθ : θ ∈ Ioo 0 (2*Real.pi)) :
    verticalPairSymmetricKernel true x y θ < verticalPairSymmetricKernel false x y θ := by
  have ha := verticalPairHorizontal_pos hxr hyr hθ
  have hd : 0 < verticalPairDenominator false x y θ := add_pos_of_pos_of_nonneg ha (sq_nonneg _)
  have hh : verticalPairDenominator false x y θ < verticalPairDenominator true x y θ := by
    rw [verticalPairDenominator_reflected]
    exact lt_add_of_pos_right _ (by positivity)
  have hi : 0 < verticalPairDenominator false x y θ * Real.sqrt (verticalPairDenominator false x y θ) :=
    mul_pos hd (Real.sqrt_pos.mpr hd)
  have hprod : verticalPairDenominator false x y θ * Real.sqrt (verticalPairDenominator false x y θ) <
      verticalPairDenominator true x y θ * Real.sqrt (verticalPairDenominator true x y θ) :=
    (mul_lt_mul_of_pos_right hh (Real.sqrt_pos.mpr hd)).trans_le
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hh.le) (hd.trans hh).le)
  exact mul_lt_mul_of_pos_left (inv_strictAnti₀ hi hprod) ha

theorem norm_verticalPairKernel_le (b : Bool) {x y : Plane} (hy : 0 ≤ y.1)
    (hzx : 0 ≤ x.2) (hzy : 0 ≤ y.2) (θ : ℝ)
    (hd : 0 < verticalPairDenominator false x y θ) :
    ‖verticalPairKernel b x y θ‖ ≤ y.1 * (verticalPairDenominator false x y θ)⁻¹ := by
  let D := verticalPairDenominator b x y θ
  let d := verticalPairDenominator false x y θ
  have hle : d ≤ D := by
    cases b
    · exact le_rfl
    · change d ≤ verticalPairDenominator true x y θ
      rw [verticalPairDenominator_reflected]
      exact le_add_of_nonneg_right (by positivity)
  have hD : 0 < D := hd.trans_le hle
  have hsq : (x.1 * Real.cos θ-y.1)^2 ≤ verticalPairHorizontal x y θ := by
    have hcos := Real.sin_sq_add_cos_sq θ
    have he : verticalPairHorizontal x y θ - (x.1 * Real.cos θ-y.1)^2 = x.1^2*(Real.sin θ)^2 := by
      unfold verticalPairHorizontal
      linear_combination - x.1^2 * hcos
    exact sub_nonneg.mp (he ▸ (by positivity : 0 ≤ x.1^2*(Real.sin θ)^2))
  have hroot : |x.1*Real.cos θ-y.1| ≤ Real.sqrt D := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (hsq.trans (le_add_of_nonneg_right (sq_nonneg _)))
  change ‖verticalPairNumerator x y θ * (D * Real.sqrt D)⁻¹‖ ≤ y.1 * d⁻¹
  have hDinv : 0 ≤ (D * Real.sqrt D)⁻¹ := by positivity
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hDinv,
    verticalPairNumerator, abs_mul, abs_of_nonneg hy]
  calc
    _ ≤ (y.1 * Real.sqrt D) * (D * Real.sqrt D)⁻¹ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hroot hy) (by positivity)
    _ = y.1 * D⁻¹ := by field_simp [hD.ne', (Real.sqrt_pos.mpr hD).ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left (inv_anti₀ hd hle) hy

end

end EulerBlowup
