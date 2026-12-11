import EulerBlowup.Cartesian
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Summation of the Hölder differences in the dyadic annuli of the Biot–Savart kernel. -/

namespace EulerBlowup
open Finset Filter
open scoped Topology
noncomputable section

/-- The coefficient of the Hölder bound obtained by summing the coarse and fine scales. -/
def dyadicHolderFactor (α : ℝ) : ℝ :=
  let q := (2 : ℝ)^(-α)
  let p := (2 : ℝ)^(1-α)
  p / (q*(p-1)) + 2 / (1-q)

theorem dyadicHolderFactor_nonneg {α : ℝ} (hα₀ : 0 < α) (hα : α < 1) :
    0 ≤ dyadicHolderFactor α := by
  have hq : (2 : ℝ)^(-α) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr hα₀)
  have hp : 1 < (2 : ℝ)^(1-α) := Real.one_lt_rpow (by norm_num) (sub_pos.mpr hα)
  dsimp [dyadicHolderFactor]
  exact add_nonneg (div_nonneg (by positivity) (mul_nonneg (by positivity) (sub_nonneg.mpr hp.le)))
    (div_nonneg (by norm_num) (sub_nonneg.mpr hq.le))

/-- Uniform size and Lipschitz estimates at consecutive dyadic scales imply a
global Hölder bound with the original exponent and a linear coefficient. -/
theorem holder_dyadic_sum_bound {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {α A : ℝ} (hα₀ : 0 < α) (hα : α < 1) (hA : 0 ≤ A) {f : ℕ → Space → E}
    (hsize : ∀ n x, ‖f n x‖ ≤ A * ((2:ℝ)^(-α))^n)
    (hlip : ∀ n x y, ‖f n x - f n y‖ ≤
      A * ‖x-y‖ * ((2:ℝ)^(1-α))^n) :
    ∀ x y, ‖(∑' n, f n x) - ∑' n, f n y‖ ≤ (A * dyadicHolderFactor α) * ‖x-y‖^α := by
  let q : ℝ := 2^(-α)
  let p : ℝ := 2^(1-α)
  have hq₀ : 0 < q := Real.rpow_pos_of_pos (by norm_num) _
  have hq : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr hα₀)
  have hp : 1 < p := Real.one_lt_rpow (by norm_num) (sub_pos.mpr hα)
  have hpq : p = 2*q := by
    dsimp [p,q]
    rw [sub_eq_add_neg, Real.rpow_add (by norm_num : (0:ℝ)<2), Real.rpow_one]
  have hqpow (k : ℕ) : q^k = ((1/2:ℝ)^k)^α := by
    dsimp [q]
    rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), inv_pow]
    rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 1/2)]
    rw [mul_comm (k:ℝ) α, Real.rpow_mul (by norm_num : (0:ℝ) ≤ 1/2), Real.rpow_natCast,
      one_div, Real.inv_rpow (by norm_num : (0:ℝ)≤2), inv_pow]
  have hp₁ : 0 < p-1 := sub_pos.mpr hp
  have hp₀ : 0 < p := zero_lt_one.trans hp
  have hq₁ : 0 < 1-q := sub_pos.mpr hq
  let C₁ := A * p / (q*(p-1))
  let C₂ := 2*A / (1-q)
  have hC₁ : 0 ≤ C₁ := by dsimp [C₁]; positivity
  have hC₂ : 0 ≤ C₂ := by dsimp [C₂]; positivity
  have hC : A * dyadicHolderFactor α = C₁+C₂ := by
    change A * (p / (q*(p-1)) + 2 / (1-q)) = _
    dsimp only [C₁, C₂]
    ring
  rw [hC]
  intro x y
  let d := ‖x-y‖
  have hsum (x : Space) : Summable (fun n => f n x) :=
    ((summable_geometric_of_lt_one hq₀.le hq).mul_left A).of_norm_bounded (hsize · x)
  let a := fun n => f n x - f n y
  have ha : Summable a := (hsum x).sub (hsum y)
  have hab (n) : ‖a n‖ ≤ 2*A*q^n := by
    calc
      _ ≤ ‖f n x‖+‖f n y‖ := norm_sub_le ..
      _ ≤ _ := by linarith [hsize n x, hsize n y]
  have htail (k : ℕ) : ‖∑' n : ℕ, a (n+k)‖ ≤ C₂ * q^k := by
    have h := (hasSum_geometric_of_lt_one hq₀.le hq).mul_left (2*A*q^k)
    apply le_trans (tsum_of_norm_bounded h (fun n => (hab (n+k)).trans_eq (by rw [pow_add]; ring)))
    dsimp [C₂]
    rw [div_eq_mul_inv]
    ring_nf
    rfl
  rw [← (hsum x).tsum_sub (hsum y)]
  change ‖∑' n, a n‖ ≤ (C₁+C₂)*d^α
  have hd₀ : 0 ≤ d := norm_nonneg _
  by_cases he : x = y
  · subst y
    simp [a,d,Real.zero_rpow hα₀.ne']
  have hd : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr he)
  by_cases hsmall : d ≤ 1
  · obtain ⟨n, hlow, hhigh⟩ :=
      exists_nat_pow_near_of_lt_one hd hsmall (by norm_num : (0:ℝ)<1/2) (by norm_num : (1/2:ℝ)<1)
    have hscale : q^(n+1) ≤ d^α := (hqpow _).le.trans (Real.rpow_le_rpow (by positivity) hlow.le hα₀.le)
    have hprod : d * p^(n+1) ≤ (p/q)* q^(n+1) := by
      calc
        _ ≤ (1/2:ℝ)^n * p^(n+1) := mul_le_mul_of_nonneg_right hhigh (pow_nonneg (by linarith) _)
        _ = (p/q)*q^(n+1) := by
          rw [pow_succ, pow_succ, ← mul_assoc, ← mul_pow,
            show (1/2:ℝ)*p = q by linarith]
          field_simp
    have hhead : ‖∑ m ∈ range (n+1), a m‖ ≤ C₁*q^(n+1) := by
      calc
        _ ≤ ∑ m ∈ range (n+1), A*d*p^m :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hlip i x y)
        _ = A*d*((p^(n+1)-1)/(p-1)) := by rw [← Finset.mul_sum, geom_sum_eq hp.ne']
        _ ≤ A*d*(p^(n+1)/(p-1)) := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (sub_le_self _ zero_le_one) hp₁.le) (mul_nonneg hA hd₀)
        _ = A/(p-1) * (d*p^(n+1)) := by ring
        _ ≤ A/(p-1) * ((p/q)*q^(n+1)) := mul_le_mul_of_nonneg_left hprod (div_nonneg hA hp₁.le)
        _ = C₁*q^(n+1) := by dsimp [C₁]; rw [mul_comm q, div_mul_eq_div_div]; ring
    rw [← ha.sum_add_tsum_nat_add (n+1)]
    calc
      _ ≤ _ := norm_add_le ..
      _ ≤ C₁*q^(n+1)+C₂*q^(n+1) := add_le_add hhead (htail _)
      _ ≤ _ := by rw [← add_mul]; exact mul_le_mul_of_nonneg_left hscale (add_nonneg hC₁ hC₂)
  · have hall : ‖∑' n, a n‖ ≤ C₂ := by simpa using htail 0
    have hdα := Real.one_le_rpow (le_of_not_ge hsmall) hα₀.le
    exact hall.trans ((le_add_of_nonneg_left hC₁).trans (le_mul_of_one_le_right
      (add_nonneg hC₁ hC₂) hdα))

/-- A global Hölder bound for a series of dyadic annuli. -/
theorem holder_dyadic_sum {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {α A : ℝ} (hα₀ : 0 < α) (hα : α < 1) (hA : 0 ≤ A) {f : ℕ → Space → E}
    (hsize : ∀ n x, ‖f n x‖ ≤ A * ((2:ℝ)^(-α))^n)
    (hlip : ∀ n x y, ‖f n x - f n y‖ ≤
      A * ‖x-y‖ * ((2:ℝ)^(1-α))^n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y, ‖(∑' n, f n x) - ∑' n, f n y‖ ≤ C * ‖x-y‖^α :=
  ⟨A * dyadicHolderFactor α, mul_nonneg hA (dyadicHolderFactor_nonneg hα₀ hα),
    holder_dyadic_sum_bound hα₀ hα hA hsize hlip⟩

end
end EulerBlowup
