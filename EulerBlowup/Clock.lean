import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Linarith

/-! # Summation of the vortex ring clock estimates

Step 1 of the finite-lifetime proposition. Time and the exponent
are real. Only interior times require derivatives. The final subdivision
point can be any observation time before the maximal existence time.
-/

namespace EulerBlowup

open Set

/-- Integration of the upper bound on the derivative of a powered clock.
The conclusion also holds when the two stopping times coincide. -/
theorem clock_interval_decrease {f : ℝ → ℝ} {s t c : ℝ} (hst : s ≤ t)
    (hc : ContinuousOn f (Icc s t))
    (hd : DifferentiableOn ℝ f (Ioo s t))
    (hslope : ∀ x ∈ Ioo s t, deriv f x ≤ -c) :
    f t + c * (t - s) ≤ f s := by
  rcases hst.eq_or_lt with heq | hlt
  · simp [heq]
  obtain ⟨x, hx, heq⟩ := exists_deriv_eq_slope f hlt hc hd
  have h := hslope x hx
  rw [heq, div_le_iff₀ (sub_pos.mpr hlt)] at h
  linarith

/-- On a finite subdivision, a change of clock may decrease its value at a
common endpoint. The interval slopes and endpoint inequalities add, including
when intervening intervals have zero length. Here `F i` is already powered. -/
theorem clock_sum_stages (F : ℕ → ℝ → ℝ) (cut : ℕ → ℝ) (n : ℕ) (c : ℝ)
    (htime : ∀ i ≤ n, cut i ≤ cut (i + 1))
    (hc : ∀ i ≤ n, ContinuousOn (F i) (Icc (cut i) (cut (i + 1))))
    (hd : ∀ i ≤ n, DifferentiableOn ℝ (F i) (Ioo (cut i) (cut (i + 1))))
    (hslope : ∀ i ≤ n, ∀ x ∈ Ioo (cut i) (cut (i + 1)), deriv (F i) x ≤ -c)
    (hjoin : ∀ i < n, F (i + 1) (cut (i + 1)) ≤ F i (cut (i + 1))) :
    F n (cut (n + 1)) + c * (cut (n + 1) - cut 0) ≤ F 0 (cut 0) := by
  have hstep (i : ℕ) (hi : i ≤ n) :=
    clock_interval_decrease (htime i hi) (hc i hi) (hd i hi) (hslope i hi)
  suffices ∀ k ≤ n, F k (cut (k + 1)) + c * (cut (k + 1) - cut 0) ≤ F 0 (cut 0) from
    this n le_rfl
  intro k
  induction k with
  | zero => exact hstep 0
  | succ k ih =>
    intro hk
    have hprev := ih (Nat.le_of_succ_le hk)
    have hnext := hstep (k + 1) hk
    have hj := hjoin k hk
    linarith

/-- A subdivision of `[s,t]` and the ring clocks on it. Index zero denotes
the first interval in this subdivision, which need not be the first one in
the evolution. The domination and endpoint comparisons use the raw clocks. -/
structure ClockSubdivision (J : ℝ → ℝ) (β₀ C s t : ℝ) where
  last : ℕ
  cut : ℕ → ℝ
  clock : ℕ → ℝ → ℝ
  start_eq : cut 0 = s
  end_eq : cut (last + 1) = t
  ordered : ∀ i ≤ last, cut i ≤ cut (i + 1)
  continuous : ∀ i ≤ last,
    ContinuousOn (fun x => clock i x ^ β₀) (Icc (cut i) (cut (i + 1)))
  differentiable : ∀ i ≤ last,
    DifferentiableOn ℝ (fun x => clock i x ^ β₀) (Ioo (cut i) (cut (i + 1)))
  slope : ∀ i ≤ last, ∀ x ∈ Ioo (cut i) (cut (i + 1)),
    deriv (fun y => clock i y ^ β₀) x ≤ -(β₀ * C / 2)
  next_nonneg : ∀ i < last, 0 ≤ clock (i + 1) (cut (i + 1))
  next_le : ∀ i < last, clock (i + 1) (cut (i + 1)) ≤ clock i (cut (i + 1))
  true_le : J t ≤ clock last t

/-- Both inequalities in `eq:clock-sum-stages`, for arbitrary `s ≤ t`
covered by a subdivision. -/
theorem ClockSubdivision.sum {J : ℝ → ℝ} {β₀ C s t : ℝ}
    (P : ClockSubdivision J β₀ C s t) (hβ : 0 ≤ β₀) (hJ : 0 ≤ J t) :
    J t ^ β₀ + β₀ * C / 2 * (t - s) ≤
      P.clock P.last t ^ β₀ + β₀ * C / 2 * (t - s) ∧
    P.clock P.last t ^ β₀ + β₀ * C / 2 * (t - s) ≤ P.clock 0 s ^ β₀ := by
  constructor
  · exact add_le_add (Real.rpow_le_rpow hJ P.true_le hβ) le_rfl
  · have h := clock_sum_stages (fun i x => P.clock i x ^ β₀) P.cut P.last
      (β₀ * C / 2) P.ordered P.continuous P.differentiable P.slope
      (fun i hi => Real.rpow_le_rpow (P.next_nonneg i hi) (P.next_le i hi) hβ)
    simpa only [P.start_eq, P.end_eq] using h

/-- Pointwise true-clock bound `eq:true-clock-lifetime`. -/
theorem ClockSubdivision.true_clock_bound {J : ℝ → ℝ} {β₀ C t : ℝ}
    (P : ClockSubdivision J β₀ C 0 t) (hβ : 0 ≤ β₀) (hJ : 0 < J t)
    (hinitial : P.clock 0 0 = 1) :
    0 < J t ^ β₀ ∧ J t ^ β₀ ≤ 1 - β₀ * C / 2 * t := by
  have h := (P.sum hβ hJ.le).1.trans (P.sum hβ hJ.le).2
  rw [hinitial, Real.one_rpow, sub_zero] at h
  exact ⟨Real.rpow_pos_of_pos hJ _, by linarith⟩

/-- The maximal time may initially be infinite. Evaluating the clock bound
at `2 / (β₀ * C)` excludes every larger endpoint, including infinity. -/
theorem lifetime_le_of_clock_bound {T : WithTop ℝ} {J : ℝ → ℝ} {β₀ C : ℝ}
    (hβ : 0 < β₀) (hC : 0 < C)
    (hbound : ∀ t : ℝ, 0 ≤ t → (t : WithTop ℝ) < T →
      0 < J t ^ β₀ ∧ J t ^ β₀ ≤ 1 - β₀ * C / 2 * t) :
    T ≤ ((2 / (β₀ * C) : ℝ) : WithTop ℝ) ∧ T ≠ ⊤ := by
  have hprod := mul_pos hβ hC
  have hle : T ≤ ((2 / (β₀ * C) : ℝ) : WithTop ℝ) := by
    by_contra! hlt
    obtain ⟨hpos, hupper⟩ := hbound _ (div_nonneg (by norm_num) hprod.le) hlt
    have hzero : β₀ * C / 2 * (2 / (β₀ * C)) = 1 := by
      field_simp [hprod.ne']
    linarith
  exact ⟨hle, ne_top_of_le_ne_top (WithTop.coe_ne_top) hle⟩

end EulerBlowup
