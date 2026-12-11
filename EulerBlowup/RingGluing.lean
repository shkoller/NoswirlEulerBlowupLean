import EulerBlowup.RingProfile

/-! In the Cartesian datum, the upper vortex ring has a minus sign and its
reflection has a plus sign. Disjointness allows at most two summands to
appear in any difference between values at two points. -/

namespace EulerBlowup

noncomputable section

private theorem singleRing_zero_off {α : ℝ} (χ : RingCutoff)
    (hα₀ : 0 < α) (hα : α < 1/3) (n : ℕ) (x : Space)
    (hx : (cylindricalRadius x, x 2) ∉ upperRing α χ n) :
    singleRingVorticity α χ (initialR α n) (initialZ α n) x = 0 := by
  by_cases hr : χ.toFun (cylindricalRadius x / initialR α n) = 0
  · simp [singleRingVorticity, hr]
  by_cases hz : χ.toFun (x 2 / initialZ α n) = 0
  · simp [singleRingVorticity, hz]
  have hr' := subset_tsupport _ hr
  have hz' := subset_tsupport _ hz
  have hr'' := (lt_div_iff₀ (initialR_pos α hα₀ hα n)).mp (χ.tsupport_subset hr').1
  have hz'' := (lt_div_iff₀ (initialZ_pos α n)).mp (χ.tsupport_subset hz').1
  exact (hx ⟨by linarith [initialR_pos α hα₀ hα n], by linarith [initialZ_pos α n],
    hr', hz'⟩).elim

/-- The signed Cartesian datum of index `n`, including the odd reflection. -/
def initialRingPair (α : ℝ) (χ : RingCutoff) (n : ℕ) (x : Space) : Space :=
  singleRingVorticity α χ (initialR α n) (initialZ α n) (reflectAxial x) -
    singleRingVorticity α χ (initialR α n) (initialZ α n) x

private theorem initialRingPair_off {α : ℝ} (χ : RingCutoff)
    (hα₀ : 0 < α) (hα : α < 1/3) (n : ℕ) (x : Space)
    (hx : (cylindricalRadius x, x 2) ∉ upperRing α χ n ∪ reflectedRing α χ n) :
    initialRingPair α χ n x = 0 := by
  have hu := singleRing_zero_off χ hα₀ hα n x (fun h => hx (Or.inl h))
  have hl := singleRing_zero_off χ hα₀ hα n (reflectAxial x) (fun h => hx (Or.inr h))
  simp [initialRingPair, hu, hl]

private theorem initialRingPair_eq_on {α : ℝ} (χ : RingCutoff)
    (hα₀ : 0 < α) (hα : α < 1/3) (n : ℕ) (x : Space)
    (hx : (cylindricalRadius x, x 2) ∈ upperRing α χ n ∪ reflectedRing α χ n) :
    cartesianInitialVorticity α χ x = initialRingPair α χ n x := by
  rcases hx with hu | hl
  · have hoff := singleRing_zero_off χ hα₀ hα n (reflectAxial x) (by
      intro h
      have hz : 0 < x 2 := hu.2.1
      have hz' : 0 < -x 2 := h.2.1
      linarith)
    rw [initialRingPair, hoff, zero_sub, cartesianInitialVorticity,
      initialVorticity_on_upperRing hα₀ hα hu]
    simp [singleRingVorticity, neg_div]
  · have hoff := singleRing_zero_off χ hα₀ hα n x (by
      intro h
      have hz : 0 < -x 2 := hl.2.1
      have hz' : 0 < x 2 := h.2.1
      linarith)
    rw [initialRingPair, hoff, sub_zero, cartesianInitialVorticity,
      initialVorticity_on_reflectedRing hα₀ hα hl]
    rfl

private theorem cartesianInitialVorticity_at_index {α : ℝ} (χ : RingCutoff)
    (hα₀ : 0 < α) (hα : α < 1/3) (x : Space) :
    ∃ i : ℕ, cartesianInitialVorticity α χ x = initialRingPair α χ i x ∧
      ∀ k ≠ i, initialRingPair α χ k x = 0 := by
  by_cases h : ∃ n, (cylindricalRadius x, x 2) ∈ upperRing α χ n ∪ reflectedRing α χ n
  · obtain ⟨i, hi⟩ := h
    refine ⟨i, initialRingPair_eq_on χ hα₀ hα i x hi, fun k hk => ?_⟩
    apply initialRingPair_off χ hα₀ hα
    exact Set.disjoint_left.mp (ringPair_pairwiseDisjoint α χ hα₀ hα (Ne.symm hk)) hi
  · push Not at h
    have hzero := initialVorticity_zero_off_rings h
    refine ⟨0, ?_, fun k _ => initialRingPair_off χ hα₀ hα k x (h k)⟩
    simp [cartesianInitialVorticity, hzero, initialRingPair_off χ hα₀ hα 0 x (h 0)]

/-- A common Hölder estimate for the signed vortex ring pairs gives a
global estimate, even when the two points belong to different pairs. -/
theorem cartesianInitialVorticity_holder_of_pairs {α C : ℝ} (χ : RingCutoff)
    (hα₀ : 0 < α) (hα : α < 1/3) (hC : 0 ≤ C)
    (hpairs : ∀ (n : ℕ) (x y : Space), ‖initialRingPair α χ n x - initialRingPair α χ n y‖
      ≤ C * ‖x - y‖ ^ α) (x y : Space) :
    ‖cartesianInitialVorticity α χ x - cartesianInitialVorticity α χ y‖ ≤
      2 * C * ‖x - y‖ ^ α := by
  obtain ⟨i, hx, hxo⟩ := cartesianInitialVorticity_at_index χ hα₀ hα x
  obtain ⟨j, hy, hyo⟩ := cartesianInitialVorticity_at_index χ hα₀ hα y
  rw [hx, hy]
  by_cases hij : i = j
  · subst j
    have h := hpairs i x y
    linarith [mul_nonneg hC (Real.rpow_nonneg (norm_nonneg (x-y)) α)]
  · have hi := hpairs i x y
    have hj := hpairs j x y
    rw [hyo i hij, sub_zero] at hi
    rw [hxo j (Ne.symm hij), zero_sub, norm_neg] at hj
    linarith [norm_sub_le (initialRingPair α χ i x) (initialRingPair α χ j y)]

end

end EulerBlowup
