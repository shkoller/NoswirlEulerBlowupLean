import EulerBlowup.Cartesian

/-! Section 3: support of the explicit Cartesian vorticity, including the
accumulation point of the vortex ring label sets. -/

namespace EulerBlowup
open Set

theorem upperRing_radial_bounds {α : ℝ} {χ : RingCutoff} {n : ℕ} {Y : ℝ × ℝ}
    (hα₀ : 0 < α) (hα : α < 1/3) (hY : Y ∈ upperRing α χ n) :
    initialR α n < Y.1 ∧ Y.1 < 2 * initialR α n := by
  have hs := χ.tsupport_subset hY.2.2.1
  have hp := initialR_pos α hα₀ hα n
  exact ⟨by simpa using (lt_div_iff₀ hp).mp hs.1, (div_lt_iff₀ hp).mp hs.2⟩

private theorem ring_coordinates_le_two {α : ℝ} {χ : RingCutoff} {n : ℕ} {R Z : ℝ}
    (hα₀ : 0 < α) (hα : α < 1/3) (hY : (R,Z) ∈ upperRing α χ n) :
    R ≤ 2 ∧ |Z| ≤ 2 := by
  have hz := (initialZ_le_geometric α hα₀ hα n).trans (pow_le_one₀ (by norm_num) (by norm_num))
  have hr := (initialR_le_initialZ α hα₀ hα n).trans hz
  obtain ⟨_, hr'⟩ := upperRing_radial_bounds hα₀ hα hY
  obtain ⟨_, hz'⟩ := upperRing_axial_bounds hY
  rw [abs_of_pos hY.2.1]
  exact ⟨by linarith, by linarith⟩

/-- Both the upper vortex rings and their reflections lie in the cylinder
`0 ≤ R ≤ 2`, `|Z| ≤ 2`. -/
theorem initialVorticity_support_bounds {α : ℝ} {χ : RingCutoff} {R Z : ℝ}
    (hα₀ : 0 < α) (hα : α < 1/3) (h : initialVorticity α χ R Z ≠ 0) :
    R ≤ 2 ∧ |Z| ≤ 2 := by
  by_contra hn
  apply h
  apply initialVorticity_zero_off_rings
  intro n hm
  rcases hm with hu | hl
  · exact hn (ring_coordinates_le_two hα₀ hα hu)
  · have hr := ring_coordinates_le_two hα₀ hα (show (R,-Z) ∈ upperRing α χ n from hl)
    exact hn (by simpa only [abs_neg] using hr)

theorem cartesianInitialVorticity_support_subset_closedBall {α : ℝ} (χ : RingCutoff)
    (hα₀ : 0 < α) (hα : α < 1/3) :
    Function.support (cartesianInitialVorticity α χ) ⊆ Metric.closedBall (0 : Space) 3 := by
  intro x hx
  have hn : initialVorticity α χ (cylindricalRadius x) (x 2) ≠ 0 := by
    intro h
    exact hx (by simp [cartesianInitialVorticity, h])
  obtain ⟨hr,hz⟩ := initialVorticity_support_bounds hα₀ hα hn
  have hr₀ : 0 ≤ cylindricalRadius x := Real.sqrt_nonneg _
  have hs : cylindricalRadius x ^ 2 = x 0 ^ 2 + x 1 ^ 2 := Real.sq_sqrt (by positivity)
  have hnorm := EuclideanSpace.real_norm_sq_eq x
  rw [Fin.sum_univ_three] at hnorm
  have hz' := abs_le.mp hz
  rw [Metric.mem_closedBall, dist_zero_right]
  nlinarith only [hr, hr₀, hs, hz'.1, hz'.2, hnorm, sq_nonneg (‖x‖ - 3),
    mul_nonneg (sub_nonneg.mpr hr) (add_nonneg hr₀ (by norm_num : (0:ℝ) ≤ 2)),
    mul_nonneg (sub_nonneg.mpr hz'.2) (by linarith only [hz'.1] : 0 ≤ 2 + x 2),
    norm_nonneg x]

theorem cartesianInitialVorticity_hasCompactSupport {α : ℝ} (χ : RingCutoff)
    (hα₀ : 0 < α) (hα : α < 1/3) : HasCompactSupport (cartesianInitialVorticity α χ) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Space) 3)
    (cartesianInitialVorticity_support_subset_closedBall χ hα₀ hα)

end EulerBlowup
