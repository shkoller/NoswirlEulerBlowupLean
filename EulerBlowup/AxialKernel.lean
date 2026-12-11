import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith

/-! # The axial Biot–Savart kernel on the active set of labels

In the integral estimate the measure is the initial nonnegative vorticity
measure of one upper vortex ring. Its support can equivalently be the carrier.
-/

namespace EulerBlowup

open Set MeasureTheory

noncomputable def axialKernel (r z : ℝ) : ℝ :=
  3 * r ^ 2 * z / (r ^ 2 + z ^ 2) ^ (5 / 2 : ℝ)

/-- Differentiating the two reflected denominators in equation `uz` at zero
produces the positive kernel in `eq:restricted-strain`, including its factor. -/
theorem reflected_kernel_hasDerivAt (r z : ℝ) (hr : 0 < r) :
    HasDerivAt
      (fun y : ℝ => r^2 / 2 *
        ((r^2 + (y-z)^2) ^ (-3 / 2 : ℝ) - (r^2 + (y+z)^2) ^ (-3 / 2 : ℝ)))
      (axialKernel r z) 0 := by
  have hminus := (((hasDerivAt_id (0 : ℝ)).sub_const z).pow 2).const_add (r^2)
  have hplus := (((hasDerivAt_id (0 : ℝ)).add_const z).pow 2).const_add (r^2)
  have hm := hminus.rpow_const (p := -3/2) (Or.inl (by simp; positivity))
  have hp := hplus.rpow_const (p := -3/2) (Or.inl (by simp; positivity))
  convert (hm.sub hp).const_mul (r^2 / 2) using 1
  norm_num only [Pi.pow_apply, id_eq, zero_sub, zero_add, neg_sq, Nat.reduceSub,
    pow_one, Nat.cast_ofNat, mul_one]
  rw [Real.rpow_neg (by positivity : 0 ≤ r^2+z^2)]
  unfold axialKernel
  ring

theorem axialKernel_sector {r z : ℝ} (hr : 0 ≤ r) (hz : 0 < z) (hsector : r ≤ 4*z) :
    3*r^2 / ((17 : ℝ) ^ (5/2 : ℝ) * z^4) ≤ axialKernel r z := by
  have hsq : r^2 + z^2 ≤ 17*z^2 := by nlinarith [mul_self_le_mul_self hr hsector]
  have hd := Real.rpow_le_rpow (by positivity : 0 ≤ r^2 + z^2) hsq
    (by norm_num : (0:ℝ) ≤ 5/2)
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 17) (sq_nonneg _),
    ← Real.rpow_natCast_mul hz.le 2,
    show ((2:ℕ):ℝ) * (5/2) = (5:ℕ) by norm_num, Real.rpow_natCast] at hd
  unfold axialKernel
  calc
    _ = 3*r^2*z / ((17:ℝ)^(5/2:ℝ)*z^5) := by
      field_simp
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity) hd

/-- Pointwise part of Step 6a, including the ten powers of the clock. -/
theorem axialKernel_active {r z R Z J : ℝ} (hR : 0 < R) (hZ : 0 < Z) (hJ : 0 < J)
    (hz : 0 < z) (hr : R/(32*J) ≤ r) (hs : r ≤ 4*z) (hh : z ≤ 24*Z*J^2) :
    3*R^2 / ((17:ℝ)^(5/2:ℝ) * 32^2 * 24^4 * Z^4 * J^10) ≤ axialKernel r z := by
  have hp : 0 < R/(32*J) := by positivity
  apply le_trans _ (axialKernel_sector (hp.le.trans hr) hz hs)
  calc
    _ = 3*(R/(32*J))^2 / ((17:ℝ)^(5/2:ℝ) * (24*Z*J^2)^4) := by
      field_simp
    _ ≤ _ := by gcongr

/-- The good labels give the first inequality in `eq:annulus-clock-strain`.
The input on their measure is Step 6a's bound obtained from BA1, the sector
estimate, and cylindrical volume preservation. -/
theorem axial_strain_lower_of_good_labels {Y : Type*} [MeasurableSpace Y]
    (μ : Measure Y) [IsFiniteMeasure μ] (r z : Y → ℝ) {good : Set Y}
    (hg : MeasurableSet good) {R Z J α : ℝ} (hR : 0 < R) (hZ : 0 < Z) (hJ : 0 < J)
    (hz : ∀ᵐ y ∂μ, 0 ≤ z y)
    (hint : Integrable (fun y => axialKernel (r y) (z y)) μ)
    (hgeom : ∀ y ∈ good, 0 < z y ∧ R/(32*J) ≤ r y ∧ r y ≤ 4*z y ∧ z y ≤ 24*Z*J^2)
    (hmass : R ^ (1+α) * Z / 64 ≤ μ.real good) :
    (10:ℝ)^(-14:ℤ) * R^(3+α) / (Z^3 * J^10) ≤ ∫ y, axialKernel (r y) (z y) ∂μ := by
  let b := 3*R^2 / ((17:ℝ)^(5/2:ℝ) * 32^2 * 24^4 * Z^4 * J^10)
  have hpoint (y) (hy : y ∈ good) : b ≤ axialKernel (r y) (z y) := by
    obtain ⟨hz', hr', hs', hh'⟩ := hgeom y hy
    exact axialKernel_active hR hZ hJ hz' hr' hs' hh'
  have hb : 0 < b := by dsimp [b]; positivity
  have hpos : ∀ᵐ y ∂μ, 0 ≤ axialKernel (r y) (z y) := by
    filter_upwards [hz] with y hy
    unfold axialKernel
    positivity
  have hgint := setIntegral_mono_on (μ := μ) (f := fun _ => b)
    (integrable_const b).integrableOn hint.integrableOn hg hpoint
  rw [setIntegral_const, smul_eq_mul] at hgint
  have hwhole := setIntegral_le_integral (s := good) hint hpos
  apply le_trans _ ((mul_le_mul_of_nonneg_right hmass hb.le).trans (hgint.trans hwhole))
  have h17 : (17:ℝ)^(5/2:ℝ) ≤ 4913 := by
    calc
      _ ≤ (17:ℝ)^(3:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = _ := by norm_num
  have hconst : (10:ℝ)^(-14:ℤ) ≤ 3 / ((17:ℝ)^(5/2:ℝ)*32^2*24^4*64) := by
    apply (le_div_iff₀ (by positivity)).2
    norm_num at *
    linarith
  have hp : R^(3+α) = R^(1+α) * R^2 := by
    rw [show 3+α = (1+α)+(2:ℕ) by push_cast; ring, Real.rpow_add hR, Real.rpow_natCast]
  calc
    _ ≤ (3 / ((17:ℝ)^(5/2:ℝ)*32^2*24^4*64)) * R^(3+α) / (Z^3*J^10) := by gcongr
    _ = _ := by
      rw [hp]
      dsimp only [b]
      field_simp

end EulerBlowup
