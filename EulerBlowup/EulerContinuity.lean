import EulerBlowup.Cartesian

/-! Joint space–time continuity from the spatial and temporal norms in the theorem statement. -/
namespace EulerBlowup
open Set Filter
open scoped Topology
noncomputable section

theorem joint_continuity_of_uniform_time {E : Type*} [NormedAddCommGroup E]
    {I : Set ℝ} {v : Space → ℝ → E}
    (hspace : ∀ t ∈ I, Continuous (v · t))
    (htime : ∀ t ∈ I, ∀ ε : ℝ, 0 < ε → ∀ᶠ s in 𝓝[I] t, ∀ x, ‖v x s-v x t‖ ≤ ε) :
    ContinuousOn (fun p : Space × ℝ => v p.1 p.2) (univ ×ˢ I) := by
  intro p hp
  have ht : Tendsto Prod.snd (𝓝[univ ×ˢ I] p) (𝓝[I] p.2) :=
    continuous_snd.continuousAt.continuousWithinAt.tendsto_nhdsWithin (fun _ h => h.2)
  have hx : Tendsto (fun q : Space × ℝ => v q.1 p.2) (𝓝[univ ×ˢ I] p) (𝓝 (v p.1 p.2)) :=
    ((hspace p.2 hp.2).comp continuous_fst).continuousAt.continuousWithinAt
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [ht (htime p.2 hp.2 (ε/2) (half_pos hε)),
    Metric.tendsto_nhds.mp hx (ε/2) (half_pos hε)] with q hq hq'
  have h := hq q.1
  rw [← dist_eq_norm] at h
  exact (dist_triangle _ _ _).trans_lt (by linarith [h,hq'] : dist (v q.1 q.2) (v q.1 p.2) +
    dist (v q.1 p.2) (v p.1 p.2) < ε)

/-- Both the velocity and its full spatial derivative are jointly continuous
on the actual time domain of a classical Euler velocity. -/
theorem ClassicalEulerOn.joint_continuity {α : ℝ} {I : Set ℝ} {u₀ : Space → Space}
    {u : Space → ℝ → Space} {p : Space → ℝ → ℝ} (h : ClassicalEulerOn α I u₀ u p) :
    ContinuousOn (fun q : Space × ℝ => u q.1 q.2) (univ ×ˢ I) ∧
    ContinuousOn (fun q : Space × ℝ => fderiv ℝ (u · q.2) q.1) (univ ×ˢ I) := by
  constructor
  · apply joint_continuity_of_uniform_time (fun t ht => (h.space_regular t ht).1.1.continuous)
    exact fun t ht ε he => (h.path_continuous t ht ε he).mono (fun _ hs x => (hs.2.1 x).1)
  · apply joint_continuity_of_uniform_time (v := fun x t => fderiv ℝ (u · t) x)
      (fun t ht => (h.space_regular t ht).1.1.continuous_fderiv one_ne_zero)
    exact fun t ht ε he => (h.path_continuous t ht ε he).mono (fun _ hs x => (hs.2.1 x).2)

end
end EulerBlowup
