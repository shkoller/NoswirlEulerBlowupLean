import EulerBlowup.RingProfile
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! Uniform Hölder control of a single Cartesian vortex ring. -/

namespace EulerBlowup

open Set Filter
open scoped Topology

noncomputable section

private theorem cutoff_mem_interval {χ : RingCutoff} {s : ℝ} (hs : χ.toFun s ≠ 0) :
    s ∈ Ioo (1 : ℝ) 2 :=
  χ.tsupport_subset (subset_closure (show s ∈ Function.support χ.toFun from hs))

private theorem radius_sq (x : Space) : cylindricalRadius x ^ 2 = x 0 ^ 2 + x 1 ^ 2 :=
  Real.sq_sqrt (by positivity)

private theorem norm_sq (x : Space) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]

private theorem unitRing_contDiff (α : ℝ) (χ : RingCutoff) :
    ContDiff ℝ 1 (singleRingVorticity α χ 1 1) := by
  have hcoord (i : Fin 3) : ContDiff ℝ 1 (fun x : Space => x i) := contDiff_piLp_apply 2
  have hs : ContDiff ℝ 1 (fun x : Space => x 0 ^ 2 + x 1 ^ 2) :=
    ((hcoord 0).pow 2).add ((hcoord 1).pow 2)
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hr : cylindricalRadius x = 0
  · have hcont : Continuous cylindricalRadius := hs.continuous.sqrt
    have hnear : ∀ᶠ y in 𝓝 x, cylindricalRadius y < 1 :=
      hcont.continuousAt.eventually_lt (continuousAt_const : ContinuousAt (fun _ : Space => (1 : ℝ)) x)
        (by simp [hr])
    apply contDiffAt_const (c := (0 : Space)) |>.congr_of_eventuallyEq
    filter_upwards [hnear] with y hy
    have hzero : χ.toFun (cylindricalRadius y) = 0 := by
      by_contra h
      exact (not_lt_of_ge (cutoff_mem_interval h).1.le) hy
    simp [singleRingVorticity, hzero]
  · have hs' : x 0 ^ 2 + x 1 ^ 2 ≠ 0 := by
      intro hz
      exact hr (by simp [cylindricalRadius, hz])
    have hrad : ContDiffAt ℝ 1 cylindricalRadius x := hs.contDiffAt.sqrt hs'
    have hχ : ContDiff ℝ 1 χ.toFun := χ.smooth.of_le (by simp)
    have hradial := hχ.contDiffAt.comp x hrad
    have haxial := hχ.contDiffAt.comp x (hcoord 2).contDiffAt
    have hangle : ContDiff ℝ 1 (fun y : Space => (WithLp.toLp 2 ![-y 1, y 0, 0] : Space)) := by
      apply contDiff_piLp' 2
      intro i
      fin_cases i
      · exact (hcoord 1).neg
      · exact hcoord 0
      · exact contDiff_const
    unfold singleRingVorticity
    simpa only [div_one, Function.comp_apply, Pi.smul_apply'] using
      (((hrad.rpow_const_of_ne (p := α) hr).mul (hradial.mul haxial)).div hrad hr).smul
        hangle.contDiffAt

private theorem unitRing_hasCompactSupport (α : ℝ) (χ : RingCutoff) :
    HasCompactSupport (singleRingVorticity α χ 1 1) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Space) 3)
  intro x hx
  have hr : cylindricalRadius x ∈ Ioo (1 : ℝ) 2 := by
    apply cutoff_mem_interval (χ := χ)
    intro h
    exact hx (by simp [singleRingVorticity, h])
  have hz : x 2 ∈ Ioo (1 : ℝ) 2 := by
    apply cutoff_mem_interval (χ := χ)
    intro h
    exact hx (by simp [singleRingVorticity, h])
  rw [Metric.mem_closedBall, dist_zero_right]
  apply (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp
  have hr2 : cylindricalRadius x ^ 2 ≤ 2 ^ 2 :=
    (sq_le_sq₀ (Real.sqrt_nonneg _) (by norm_num)).mpr hr.2.le
  have hz2 := (sq_le_sq₀ (zero_le_one.trans hz.1.le) (by norm_num)).mpr hz.2.le
  nlinarith only [norm_sq x, radius_sq x, hr2, hz2]

private theorem unitRing_holder (α : ℝ) (χ : RingCutoff) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y : Space,
      ‖singleRingVorticity α χ 1 1 x - singleRingVorticity α χ 1 1 y‖ ≤ C * ‖x - y‖ ^ α := by
  let f := singleRingVorticity α χ 1 1
  have hs : ContDiff ℝ 1 f := unitRing_contDiff α χ
  have hc : HasCompactSupport f := unitRing_hasCompactSupport α χ
  obtain ⟨L, hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hc hs one_ne_zero
  obtain ⟨M, hM⟩ := hc.exists_bound_of_continuous hs.continuous
  let C := max (L : ℝ) (M + M)
  have hC : 0 ≤ C := L.coe_nonneg.trans (le_max_left _ _)
  refine ⟨C, hC, fun x y => ?_⟩
  change ‖f x - f y‖ ≤ C * ‖x - y‖ ^ α
  by_cases hd : ‖x - y‖ ≤ 1
  · have hdist : ‖f x - f y‖ ≤ (L : ℝ) * ‖x - y‖ := by
      simpa only [dist_eq_norm] using hL.dist_le_mul x y
    calc
      ‖f x - f y‖ ≤ (L : ℝ) * ‖x - y‖ := hdist
      _ ≤ C * ‖x - y‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
      _ ≤ C * ‖x - y‖ ^ α := mul_le_mul_of_nonneg_left
        (Real.self_le_rpow_of_le_one (norm_nonneg _) hd hα₁) hC
  · have hd' : 1 ≤ ‖x - y‖ := le_of_not_ge hd
    calc
      ‖f x - f y‖ ≤ ‖f x‖ + ‖f y‖ := norm_sub_le _ _
      _ ≤ M + M := add_le_add (hM x) (hM y)
      _ ≤ C := le_max_right _ _
      _ ≤ C * ‖x - y‖ ^ α := le_mul_of_one_le_right hC (Real.one_le_rpow hd' hα₀)

private def normalizeRingPoint (a b : ℝ) (x : Space) : Space :=
  WithLp.toLp 2 ![x 0 / a, x 1 / a, x 2 / b]

@[simp] private theorem normalizeRingPoint_zero (a b : ℝ) (x : Space) :
    normalizeRingPoint a b x 0 = x 0 / a := rfl

@[simp] private theorem normalizeRingPoint_one (a b : ℝ) (x : Space) :
    normalizeRingPoint a b x 1 = x 1 / a := rfl

@[simp] private theorem normalizeRingPoint_two (a b : ℝ) (x : Space) :
    normalizeRingPoint a b x 2 = x 2 / b := rfl

private theorem radius_normalizeRingPoint {a b : ℝ} (ha : 0 < a) (x : Space) :
    cylindricalRadius (normalizeRingPoint a b x) = cylindricalRadius x / a := by
  apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (div_nonneg (Real.sqrt_nonneg _) ha.le)).mp
  change cylindricalRadius (normalizeRingPoint a b x) ^ 2 = (cylindricalRadius x / a) ^ 2
  rw [radius_sq, div_pow, radius_sq]
  simp only [normalizeRingPoint_zero, normalizeRingPoint_one, div_pow, ← add_div]

private theorem norm_normalizeRingPoint_sub {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (x y : Space) :
    ‖normalizeRingPoint a b x - normalizeRingPoint a b y‖ ≤ ‖x - y‖ / a := by
  have hb := ha.trans_le hab
  apply (sq_le_sq₀ (norm_nonneg _) (div_nonneg (norm_nonneg _) ha.le)).mp
  rw [norm_sq, div_pow, norm_sq]
  change (x 0 / a - y 0 / a) ^ 2 + (x 1 / a - y 1 / a) ^ 2 +
    (x 2 / b - y 2 / b) ^ 2 ≤ ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 + (x 2 - y 2) ^ 2) / a ^ 2
  simp only [← sub_div, div_pow, add_div]
  gcongr

private theorem singleRingVorticity_eq_normalized (α : ℝ) (χ : RingCutoff) {a b : ℝ}
    (ha : 0 < a) (x : Space) :
    singleRingVorticity α χ a b x = a ^ α • singleRingVorticity α χ 1 1 (normalizeRingPoint a b x) := by
  have hv : (WithLp.toLp 2 ![-(normalizeRingPoint a b x) 1, (normalizeRingPoint a b x) 0, 0] : Space) =
      a⁻¹ • (WithLp.toLp 2 ![-x 1, x 0, 0] : Space) := by
    ext i
    fin_cases i
    · change -(x 1 / a) = a⁻¹ * (-x 1)
      ring
    · change x 0 / a = a⁻¹ * x 0
      ring
    · change (0 : ℝ) = a⁻¹ * 0
      simp
  simp only [singleRingVorticity, radius_normalizeRingPoint ha, div_one, normalizeRingPoint_two, hv,
    smul_smul]
  set r := cylindricalRadius x
  by_cases hr : r = 0
  · simp [hr]
  have hra : 0 ≤ r / a := div_nonneg (Real.sqrt_nonneg _) ha.le
  have hpow : r ^ α = a ^ α * (r / a) ^ α := by
    rw [← Real.mul_rpow ha.le hra, mul_div_cancel₀ _ ha.ne']
  conv_lhs => rw [hpow]
  congr 1
  field_simp

/-- Varying the radial and axial scales with `0 < a ≤ b` leaves the single-ring
Hölder constant uniform. The estimate includes points on the axis. -/
theorem singleRingVorticity_holder (α : ℝ) (χ : RingCutoff) (hα : 0 < α) (hα₁ : α < 1 / 3) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a b : ℝ, 0 < a → a ≤ b → ∀ x y : Space,
      ‖singleRingVorticity α χ a b x - singleRingVorticity α χ a b y‖ ≤ C * ‖x - y‖ ^ α := by
  obtain ⟨C, hC, h⟩ := unitRing_holder α χ hα.le (by linarith)
  refine ⟨C, hC, fun a b ha hab x y => ?_⟩
  have hpow := Real.rpow_le_rpow (norm_nonneg _) (norm_normalizeRingPoint_sub ha hab x y) hα.le
  rw [singleRingVorticity_eq_normalized α χ ha x, singleRingVorticity_eq_normalized α χ ha y,
    ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg ha.le _)]
  calc
    _ ≤ a ^ α * (C * ‖normalizeRingPoint a b x - normalizeRingPoint a b y‖ ^ α) :=
      mul_le_mul_of_nonneg_left (h _ _) (Real.rpow_nonneg ha.le _)
    _ ≤ a ^ α * (C * (‖x - y‖ / a) ^ α) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow hC) (Real.rpow_nonneg ha.le _)
    _ = C * ‖x - y‖ ^ α := by
      rw [Real.div_rpow (norm_nonneg _) ha.le]
      field_simp

end

end EulerBlowup
