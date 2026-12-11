import EulerBlowup.LocalDatum
import EulerBlowup.DatumDerivatives
import Mathlib.Analysis.Normed.Operator.Bilinear

/-! The Cartesian derivative bound for the initial vorticity away from the axis. -/

namespace EulerBlowup

open Set Filter
open scoped Topology

noncomputable section

private def spaceCoord (i : Fin 3) : Space →L[ℝ] ℝ :=
  PiLp.proj 2 (fun _ : Fin 3 => ℝ) i

/-- The linear azimuthal direction field of length equal to cylindrical radius. -/
def azimuthalMap : Space →L[ℝ] Space :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi ![-spaceCoord 1, spaceCoord 0, 0])

theorem azimuthalMap_apply (x : Space) :
    azimuthalMap x = WithLp.toLp 2 ![-x 1, x 0, 0] := by
  ext i
  fin_cases i <;> rfl

theorem norm_azimuthalMap_apply (x : Space) : ‖azimuthalMap x‖ = cylindricalRadius x := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  change √(‖-x 1‖ ^ 2 + ‖x 0‖ ^ 2 + ‖(0 : ℝ)‖ ^ 2) = √(x 0 ^ 2 + x 1 ^ 2)
  simp only [norm_neg, Real.norm_eq_abs, sq_abs, abs_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0),
    add_zero]
  rw [add_comm (x 1 ^ 2)]

theorem norm_azimuthalMap_le : ‖azimuthalMap‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul, norm_azimuthalMap_apply]
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) (norm_nonneg _)).mp
  change Real.sqrt (x 0 ^ 2 + x 1 ^ 2) ^ 2 ≤ ‖x‖ ^ 2
  rw [Real.sq_sqrt (by positivity), EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  exact le_add_of_nonneg_right (sq_nonneg (x 2))

/-- The cylindrical radius is a one-Lipschitz function on Cartesian space. -/
theorem cylindricalRadius_lipschitz : LipschitzWith 1 cylindricalRadius := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [NNReal.coe_one, one_mul, dist_eq_norm, Real.norm_eq_abs, ← norm_azimuthalMap_apply x,
    ← norm_azimuthalMap_apply y]
  calc
    |‖azimuthalMap x‖ - ‖azimuthalMap y‖| ≤ ‖azimuthalMap x - azimuthalMap y‖ :=
      abs_norm_sub_norm_le _ _
    _ = ‖azimuthalMap (x - y)‖ := by rw [map_sub]
    _ ≤ ‖azimuthalMap‖ * ‖x - y‖ := azimuthalMap.le_opNorm _
    _ ≤ 1 * ‖x - y‖ := mul_le_mul_of_nonneg_right norm_azimuthalMap_le (norm_nonneg (x - y))
    _ = dist x y := by rw [dist_eq_norm, one_mul]

theorem cylindricalRadius_sub_le (x y : Space) : cylindricalRadius x - cylindricalRadius y ≤ ‖x-y‖ :=
  (le_abs_self (cylindricalRadius x - cylindricalRadius y)).trans (by
    have h := cylindricalRadius_lipschitz.dist_le_mul x y
    rw [NNReal.coe_one, one_mul, dist_eq_norm, Real.norm_eq_abs, dist_eq_norm] at h
    exact h)

theorem differentiableAt_cylindricalRadius {x : Space} (hr : 0 < cylindricalRadius x) :
    DifferentiableAt ℝ cylindricalRadius x := by
  have h₁ : DifferentiableAt ℝ (fun y : Space => y 0) x := (spaceCoord 0).differentiableAt
  have h₂ : DifferentiableAt ℝ (fun y : Space => y 1) x := (spaceCoord 1).differentiableAt
  have hsq : x 0 ^ 2 + x 1 ^ 2 ≠ 0 := by
    intro hz
    simp [cylindricalRadius, hz] at hr
  exact ((h₁.pow 2).add (h₂.pow 2)).sqrt hsq

private def radialFactor (β : ℝ) (χ : RingCutoff) (a r : ℝ) : ℝ :=
  r ^ β * χ.toFun (r / a)

private def axialFactor (χ : RingCutoff) (b z : ℝ) : ℝ :=
  χ.toFun (-z / b) - χ.toFun (z / b)

private theorem radialFactor_hasDerivAt (β : ℝ) (χ : RingCutoff) (a : ℝ) {r : ℝ}
    (hr : 0 < r) : HasDerivAt (radialFactor β χ a)
    (β * r ^ (β - 1) * χ.toFun (r / a) + r ^ β * (deriv χ.toFun (r / a) / a)) r := by
  have hχ := (χ.smooth.differentiable (by simp) (r / a)).hasDerivAt
  have hc := hχ.comp r ((hasDerivAt_id r).div_const a)
  have hp := Real.hasDerivAt_rpow_const (p := β) (Or.inl hr.ne')
  unfold radialFactor
  simpa only [Function.comp_apply, id_eq, div_eq_mul_inv, one_mul] using hp.mul hc

private theorem axialFactor_hasDerivAt (χ : RingCutoff) (b z : ℝ) :
    HasDerivAt (axialFactor χ b) (-(deriv χ.toFun (-z / b) + deriv χ.toFun (z / b)) / b) z := by
  have hpos := (χ.smooth.differentiable (by simp) (z / b)).hasDerivAt
  have hneg := (χ.smooth.differentiable (by simp) (-z / b)).hasDerivAt
  have hupper := hpos.comp z ((hasDerivAt_id z).div_const b)
  have hlower := hneg.comp z ((hasDerivAt_id z).neg.div_const b)
  convert hlower.sub hupper using 1
  simp only [div_eq_mul_inv, one_mul, neg_mul]
  ring

private theorem abs_axialFactor_le (χ : RingCutoff) (b z : ℝ) : |axialFactor χ b z| ≤ 1 := by
  change |χ.toFun (-z / b) - χ.toFun (z / b)| ≤ 1
  exact abs_le.mpr ⟨by linarith [χ.nonneg (-z / b), χ.le_one (z / b)],
    by linarith [χ.nonneg (z / b), χ.le_one (-z / b)]⟩

private theorem abs_mul_deriv_cutoff_le (χ : RingCutoff) (t : ℝ) :
    |t * deriv χ.toFun t| ≤ 2 * χ.derivSup := by
  by_cases ht : t ∈ tsupport χ.toFun
  · obtain ⟨ht₁, ht₂⟩ := χ.tsupport_subset ht
    rw [abs_mul, abs_of_nonneg (zero_le_one.trans ht₁.le)]
    exact mul_le_mul ht₂.le (χ.abs_deriv_le_derivSup t) (abs_nonneg _) (by norm_num)
  · simp [deriv_of_notMem_tsupport ht, χ.derivSup_nonneg]

private theorem abs_radialFactor_deriv_le (β : ℝ) (χ : RingCutoff) (a : ℝ) {r : ℝ}
    (hr : 0 < r) (hβ : β ≤ 0) :
    r * |deriv (radialFactor β χ a) r| ≤ (-β + 2 * χ.derivSup) * r ^ β := by
  have hweight (d : ℝ) : r * |d| = |r * d| := by rw [abs_mul, abs_of_pos hr]
  rw [hweight, (radialFactor_hasDerivAt β χ a hr).deriv]
  have hmul : r * (β * r ^ (β - 1) * χ.toFun (r / a) + r ^ β * (deriv χ.toFun (r / a) / a)) =
      r ^ β * (β * χ.toFun (r / a) + (r / a) * deriv χ.toFun (r / a)) := by
    rw [Real.rpow_sub_one hr.ne']
    simp only [div_eq_mul_inv]
    field_simp
  rw [hmul, abs_mul, abs_of_nonneg (Real.rpow_nonneg hr.le β), mul_comm (-β + 2 * χ.derivSup)]
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hr.le β)
  apply (abs_add_le _ _).trans
  apply add_le_add _ (abs_mul_deriv_cutoff_le χ (r / a))
  rw [abs_mul, abs_of_nonneg (χ.nonneg _), abs_of_nonpos hβ]
  exact mul_le_of_le_one_right (neg_nonneg.mpr hβ) (χ.le_one _)

private theorem abs_axialFactor_deriv_le (χ : RingCutoff) {b : ℝ} (hb : 0 < b) (z : ℝ) :
    |deriv (axialFactor χ b) z| ≤ χ.derivSup / b := by
  rw [(axialFactor_hasDerivAt χ b z).deriv, abs_div, abs_of_pos hb, abs_neg]
  apply div_le_div_of_nonneg_right _ hb.le
  have hz {t : ℝ} (ht : t ≤ 0) : deriv χ.toFun t = 0 := by
    apply deriv_of_notMem_tsupport
    intro hs
    exact (not_lt_of_ge (ht.trans zero_le_one)) (χ.tsupport_subset hs).1
  by_cases hz₀ : 0 ≤ z
  · rw [hz (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hz₀) hb.le), zero_add]
    exact χ.abs_deriv_le_derivSup (z / b)
  · rw [hz (div_nonpos_of_nonpos_of_nonneg (le_of_not_ge hz₀) hb.le), add_zero]
    exact χ.abs_deriv_le_derivSup (-z / b)

private def signedCartesianRing (α : ℝ) (χ : RingCutoff) (a b : ℝ) (x : Space) : Space :=
  (radialFactor (α - 1) χ a (cylindricalRadius x) * axialFactor χ b (x 2)) • azimuthalMap x

private theorem norm_fderiv_signedCartesianRing_le (α : ℝ) (χ : RingCutoff) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hα : 0 ≤ α) (hα₁ : α ≤ 1) {x : Space}
    (hr : 0 < cylindricalRadius x) :
    ‖fderiv ℝ (signedCartesianRing α χ a b) x‖ ≤
      (2 + 4 * χ.derivSup) * cylindricalRadius x ^ (α - 1) := by
  let r := cylindricalRadius x
  let z := x 2
  let β := α - 1
  let p := radialFactor β χ a
  let q := axialFactor χ b
  let Dp := deriv p r • fderiv ℝ cylindricalRadius x
  let Dq := deriv q z • spaceCoord 2
  have hb := ha.trans_le hab
  have hβ : β ≤ 0 := sub_nonpos.mpr hα₁
  have hχ := χ.derivSup_nonneg
  have hrpow : 0 ≤ r ^ β := Real.rpow_nonneg hr.le _
  have hR := (differentiableAt_cylindricalRadius hr).hasFDerivAt
  have hp : HasFDerivAt (p ∘ cylindricalRadius) Dp x :=
    (radialFactor_hasDerivAt β χ a hr).differentiableAt.hasDerivAt.comp_hasFDerivAt x hR
  have hq : HasFDerivAt (q ∘ spaceCoord 2) Dq x :=
    (axialFactor_hasDerivAt χ b z).differentiableAt.hasDerivAt.comp_hasFDerivAt x
      (spaceCoord 2).hasFDerivAt
  have hv := (hp.mul hq).smul azimuthalMap.hasFDerivAt
  change ‖fderiv ℝ (((p ∘ cylindricalRadius) * (q ∘ spaceCoord 2)) • ⇑azimuthalMap) x‖ ≤ _
  rw [hv.fderiv]
  change ‖(p r * q z) • azimuthalMap + (p r • Dq + q z • Dp).smulRight (azimuthalMap x)‖ ≤
    (2 + 4 * χ.derivSup) * r ^ β
  have hRnorm : ‖fderiv ℝ cylindricalRadius x‖ ≤ 1 := by
    simpa only [NNReal.coe_one] using norm_fderiv_le_of_lipschitz ℝ cylindricalRadius_lipschitz
  have hZnorm : ‖spaceCoord 2‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro y
    simpa only [spaceCoord, PiLp.proj_apply, one_mul] using PiLp.norm_apply_le y (2 : Fin 3)
  have hpD : r * ‖Dp‖ ≤ (-β + 2 * χ.derivSup) * r ^ β := by
    have hDp : ‖Dp‖ ≤ |deriv p r| := by
      dsimp only [Dp]
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (abs_nonneg _) hRnorm
    exact (mul_le_mul_of_nonneg_left hDp hr.le).trans (abs_radialFactor_deriv_le β χ a hr hβ)
  have hqD : ‖Dq‖ ≤ χ.derivSup / b := by
    dsimp only [Dq]
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _) hZnorm).trans (abs_axialFactor_deriv_le χ hb z)
  have hpval : |p r| ≤ r ^ β := by
    change |r ^ β * χ.toFun (r / a)| ≤ _
    rw [abs_of_nonneg (mul_nonneg hrpow (χ.nonneg _))]
    exact mul_le_of_le_one_right hrpow (χ.le_one _)
  have hqval : |q z| ≤ 1 := abs_axialFactor_le χ b z
  have hrad : |q z| * (r * ‖Dp‖) ≤ (-β + 2 * χ.derivSup) * r ^ β :=
    (mul_le_of_le_one_left (mul_nonneg hr.le (norm_nonneg _)) hqval).trans hpD
  have hax : r * |p r| * ‖Dq‖ ≤ (2 * χ.derivSup) * r ^ β := by
    by_cases hzχ : χ.toFun (r / a) = 0
    · have hp0 : p r = 0 := by simp [p, radialFactor, hzχ]
      simp [hp0, mul_nonneg (mul_nonneg zero_le_two hχ) hrpow]
    · have hin := χ.tsupport_subset (subset_tsupport _ hzχ)
      have hrb : r / b ≤ 2 := (div_le_iff₀ hb).mpr
        (((div_lt_iff₀ ha).mp hin.2).le.trans (mul_le_mul_of_nonneg_left hab zero_le_two))
      calc
        r * |p r| * ‖Dq‖ ≤ r * r ^ β * (χ.derivSup / b) := by gcongr
        _ = (r / b) * χ.derivSup * r ^ β := by ring
        _ ≤ (2 * χ.derivSup) * r ^ β := by gcongr
  have hval : |p r| * |q z| * ‖azimuthalMap‖ ≤ r ^ β :=
    ((mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (abs_nonneg _)) norm_azimuthalMap_le).trans
      (mul_le_of_le_one_right (abs_nonneg _) hqval)).trans hpval
  calc
    _ ≤ ‖(p r * q z) • azimuthalMap‖ + ‖(p r • Dq + q z • Dp).smulRight (azimuthalMap x)‖ :=
      norm_add_le _ _
    _ = |p r| * |q z| * ‖azimuthalMap‖ + ‖p r • Dq + q z • Dp‖ * r := by
      rw [ContinuousLinearMap.norm_smulRight_apply, norm_azimuthalMap_apply, norm_smul,
        Real.norm_eq_abs, abs_mul]
    _ ≤ |p r| * |q z| * ‖azimuthalMap‖ + (|p r| * ‖Dq‖ + |q z| * ‖Dp‖) * r := by
      apply add_le_add_right (mul_le_mul_of_nonneg_right _ hr.le)
      simpa only [norm_smul, Real.norm_eq_abs] using norm_add_le (p r • Dq) (q z • Dp)
    _ = |p r| * |q z| * ‖azimuthalMap‖ + (r * |p r| * ‖Dq‖ + |q z| * (r * ‖Dp‖)) := by ring
    _ ≤ r ^ β + ((2 * χ.derivSup) * r ^ β + (-β + 2 * χ.derivSup) * r ^ β) :=
      add_le_add hval (add_le_add hax hrad)
    _ = (1 - β + 4 * χ.derivSup) * r ^ β := by ring
    _ ≤ (2 + 4 * χ.derivSup) * r ^ β := by
      apply mul_le_mul_of_nonneg_right _ hrpow
      dsimp [β]
      linarith

/-- The Cartesian vorticity gradient has a pointwise bound at
every point of positive cylindrical radius. -/
theorem norm_fderiv_cartesianInitialVorticity_le (α : ℝ) (χ : RingCutoff)
    (hα : 0 < α) (hα₁ : α < 1 / 3) {x : Space} (hr : 0 < cylindricalRadius x) :
    ‖fderiv ℝ (cartesianInitialVorticity α χ) x‖ ≤
      (2 + 4 * χ.derivSup) * cylindricalRadius x ^ (α - 1) := by
  obtain ⟨n, hlocal⟩ := initialVorticity_locally_one_profile (Z := x 2) χ hα hα₁ hr
  have hcoord : Continuous (fun y : Space => (cylindricalRadius y, y 2)) :=
    cylindricalRadius_lipschitz.continuous.prodMk (spaceCoord 2).continuous
  have hlocal' := hlocal.comp_tendsto (hcoord.continuousAt (x := x))
  have hnear : ∀ᶠ y in 𝓝 x, 0 < cylindricalRadius y :=
    cylindricalRadius_lipschitz.continuous.continuousAt.eventually_const_lt hr
  have heq : cartesianInitialVorticity α χ =ᶠ[𝓝 x]
      signedCartesianRing α χ (initialR α n) (initialZ α n) := by
    filter_upwards [hlocal', hnear] with y hy hry
    rw [cartesianInitialVorticity, signedCartesianRing, azimuthalMap_apply, radialFactor,
      axialFactor, Real.rpow_sub_one hry.ne']
    change initialVorticity α χ (cylindricalRadius y) (y 2) =
      cylindricalRadius y ^ α * χ.toFun (cylindricalRadius y / initialR α n) *
        (χ.toFun (-y 2 / initialZ α n) - χ.toFun (y 2 / initialZ α n)) at hy
    rw [hy]
    congr 1
    ring
  rw [heq.fderiv_eq]
  exact norm_fderiv_signedCartesianRing_le α χ (initialR_pos α hα hα₁ n)
    (initialR_le_initialZ α hα hα₁ n) hα.le (by linarith) hr

end

end EulerBlowup
