import EulerBlowup.SchauderExpansion

/-! Recovery of the spatial Hölder norm from the estimates on each annular convolution. -/
namespace EulerBlowup
open Filter
open scoped Topology
noncomputable section

/-- Differentiation of the annular series with its global derivative norm bounds. -/
theorem holderDerivative_of_annular_bounds {α A M : ℝ} (hp : 0 < α) (hα : α < 1)
    (hA : 0 ≤ A) (hM : 0 ≤ M) {u F : Space → Space} {v : ℕ → Space → Space}
    (heq : ∀ x, u x = F x + ∑' n, v n x)
    (hF : ContDiff ℝ 1 F) (hDF : ∀ x, ‖fderiv ℝ F x‖ ≤ M)
    (hFL : ∀ x y, ‖fderiv ℝ F x - fderiv ℝ F y‖ ≤ M*‖x-y‖)
    (hv : ∀ n, ContDiff ℝ 1 (v n)) (hs : Summable (fun n => v n 0))
    (hD : ∀ n x, ‖fderiv ℝ (v n) x‖ ≤ A*((2:ℝ)^(-α))^n)
    (hL : ∀ n x y, ‖fderiv ℝ (v n) x-fderiv ℝ (v n) y‖ ≤ A*‖x-y‖*((2:ℝ)^(1-α))^n) :
    ContDiff ℝ 1 u ∧
      (∀ x, ‖fderiv ℝ u x‖ ≤ M+A*(1-(2:ℝ)^(-α))⁻¹) ∧
      ∀ x y, ‖fderiv ℝ u x-fderiv ℝ u y‖ ≤ (2*M+A*dyadicHolderFactor α)*‖x-y‖^α := by
  let q := (2:ℝ)^(-α)
  have hq₀ : 0 < q := Real.rpow_pos_of_pos (by norm_num) _
  have hq : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr hp)
  let S := fun x : Space => ∑' n, fderiv ℝ (v n) x
  let K := A * dyadicHolderFactor α
  have hSK := holder_dyadic_sum_bound hp hα hA hD hL
  have hsum := (hasSum_geometric_of_lt_one hq₀.le hq).mul_left A
  have hS (x : Space) : ‖S x‖ ≤ A*(1-q)⁻¹ := tsum_of_norm_bounded hsum (fun n => hD n x)
  have hder (x : Space) : HasFDerivAt u (fderiv ℝ F x + S x) x := by
    rw [funext heq]
    exact (hF.differentiable one_ne_zero x).hasFDerivAt.add
      (hasFDerivAt_tsum hsum.summable (fun n y => ((hv n).differentiable one_ne_zero y).hasFDerivAt)
        hD hs x)
  have hFα (x y : Space) : ‖fderiv ℝ F x-fderiv ℝ F y‖ ≤ (2*M)*‖x-y‖^α := by
    by_cases hd : ‖x-y‖ ≤ 1
    · have hh := Real.rpow_le_rpow_of_exponent_ge' (norm_nonneg (x-y)) hd hp.le hα.le
      rw [Real.rpow_one] at hh
      exact (hFL x y).trans (mul_le_mul (by linarith) hh (norm_nonneg _) (by linarith))
    · have h := (norm_sub_le (fderiv ℝ F x) (fderiv ℝ F y)).trans (add_le_add (hDF x) (hDF y))
      rw [two_mul]
      exact h.trans (le_mul_of_one_le_right (add_nonneg hM hM)
        (Real.one_le_rpow (le_of_not_ge hd) hp.le))
  have hholder (x y : Space) : ‖fderiv ℝ u x-fderiv ℝ u y‖ ≤ (2*M+K)*‖x-y‖^α := by
    rw [(hder x).fderiv, (hder y).fderiv, add_sub_add_comm, add_mul]
    exact (norm_add_le _ _).trans (add_le_add (hFα x y) (hSK x y))
  have hcont : Continuous (fderiv ℝ u) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    apply squeeze_zero (fun _ => norm_nonneg _) (fun y => hholder y x)
    have hc : Continuous (fun y : Space => (2*M+K)*‖y-x‖^α) :=
      continuous_const.mul ((continuous_id.sub continuous_const).norm.rpow_const (fun _ => Or.inr hp.le))
    simpa [ContinuousAt, Real.zero_rpow hp.ne'] using hc.continuousAt (x := x)
  refine ⟨contDiff_one_iff_fderiv.mpr ⟨fun x => (hder x).differentiableAt,hcont⟩, ?_, hholder⟩
  intro x
  rw [(hder x).fderiv]
  exact (norm_add_le _ _).trans (add_le_add (hDF x) (hS x))

theorem holderVelocity_of_annular_bounds {α B A M : ℝ} (hp : 0 < α) (hα : α < 1)
    (hA : 0 ≤ A) (hM : 0 ≤ M) {u F : Space → Space} {v : ℕ → Space → Space}
    (hbound : ∀ x, ‖u x‖ ≤ B) (heq : ∀ x, u x = F x + ∑' n, v n x)
    (hF : ContDiff ℝ 1 F) (hDF : ∀ x, ‖fderiv ℝ F x‖ ≤ M)
    (hFL : ∀ x y, ‖fderiv ℝ F x - fderiv ℝ F y‖ ≤ M*‖x-y‖)
    (hv : ∀ n, ContDiff ℝ 1 (v n)) (hs : Summable (fun n => v n 0))
    (hD : ∀ n x, ‖fderiv ℝ (v n) x‖ ≤ A*((2:ℝ)^(-α))^n)
    (hL : ∀ n x y, ‖fderiv ℝ (v n) x-fderiv ℝ (v n) y‖ ≤ A*‖x-y‖*((2:ℝ)^(1-α))^n) :
    IsHolderVelocity α u := by
  obtain ⟨hc, hbd, hh⟩ := holderDerivative_of_annular_bounds hp hα hA hM heq hF hDF hFL hv hs hD hL
  let K := 2*M+A*dyadicHolderFactor α
  let B' := M+A*(1-(2:ℝ)^(-α))⁻¹
  let C := max B (max K B')
  have hK : 0 ≤ K := by
    dsimp [K]
    exact add_nonneg (mul_nonneg two_pos.le hM) (mul_nonneg hA (dyadicHolderFactor_nonneg hp hα))
  have hC : K ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  exact ⟨hc, C, hK.trans hC, fun x => ⟨(hbound x).trans (le_max_left _ _),
    (hbd x).trans ((le_max_right _ _).trans (le_max_right _ _))⟩,
    fun x y => (hh x y).trans (mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg (norm_nonneg _) _))⟩

end
end EulerBlowup
