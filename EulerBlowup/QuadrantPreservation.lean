import EulerBlowup.FlowSeparation

/-! The axis and the plane of reflection are invariant for meridional trajectories. -/
namespace EulerBlowup
open Set Filter
noncomputable section
local notation "Plane" => ℝ × ℝ

theorem positive_of_deriv_bounded_by_self {b K : ℝ} {f g : ℝ → ℝ}
    (h0 : 0 < f 0) (hd : ∀ t ∈ Icc 0 b, HasDerivWithinAt f (g t) (Icc 0 b) t)
    (hbound : ∀ t ∈ Icc 0 b, ‖g t‖ ≤ K * ‖f t‖) (t : ℝ) (ht : t ∈ Icc 0 b) : 0 < f t := by
  have hn (v : ℝ) (hv : v ∈ Icc 0 b) : f v ≠ 0 := by
    intro hz
    have hback : MapsTo (fun s => v-s) (Icc 0 v) (Icc 0 b) :=
      fun _ hs => ⟨sub_nonneg.mpr hs.2,(sub_le_self _ hs.1).trans hv.2⟩
    have H (s : ℝ) (hs : s ∈ Icc 0 v) : HasDerivWithinAt (fun s => f (v-s)) (-g (v-s)) (Icc 0 v) s := by
      simpa using (hd _ (hback hs)).comp s ((hasDerivAt_id s).const_sub v).hasDerivWithinAt hback
    have hle := norm_le_gronwallBound_of_norm_deriv_right_le (f := fun s => f (v-s)) (f' := fun s => -g (v-s))
      (K := K) (ε := 0) (δ := 0) (fun s hs => (H s hs).continuousWithinAt)
      (fun s hs => (H s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hs))
      (by simp [hz]) (fun s hs => by simpa using hbound _ (hback (Ico_subset_Icc_self hs)))
      v (right_mem_Icc.mpr hv.1)
    simp [gronwallBound_ε0_δ0] at hle
    exact h0.ne' hle
  by_contra! h
  have hc' : ContinuousOn f (Icc 0 b) := fun s hs => (hd s hs).continuousWithinAt
  have hc := hc'.mono (Icc_subset_Icc_right ht.2)
  obtain ⟨s,hs,hz⟩ := intermediate_value_Icc' ht.1 hc (show (0:ℝ) ∈ Icc (f t) (f 0) from ⟨h,h0.le⟩)
  exact hn s ⟨hs.1,hs.2.trans ht.2⟩ hz

/-- Lipschitz control relative to the axis and the equatorial plane. -/
theorem projected_component_bounds {α b : ℝ} {I : Set ℝ} {u₀ : Space → Space}
    {u : Space → ℝ → Space} {p : Space → ℝ → ℝ} (he : ClassicalEulerOn α I u₀ u p)
    (hn : NoSwirlOn I u) (hI : Icc 0 b ⊆ I)
    (hplane : ∀ s ∈ Icc 0 b, ∀ r : ℝ, u (meridionalEmbedding (r,0)) s 2 = 0) :
    ∃ K : ℝ, ∀ s ∈ Icc 0 b, ∀ w : Plane,
      ‖u (meridionalEmbedding w) s 0‖ ≤ K*‖w.1‖ ∧ ‖u (meridionalEmbedding w) s 2‖ ≤ K*‖w.2‖ := by
  obtain ⟨M,hM⟩ := he.uniform_velocity_bounds isCompact_Icc hI
  have hcoord (s : ℝ) (hs : s ∈ Icc 0 b) (w w' : Plane) (i : Fin 3)
      (hzero : u (meridionalEmbedding w') s i = 0) :
      ‖u (meridionalEmbedding w) s i‖ ≤ ((M:ℝ)*‖meridionalEmbedding‖)*‖w-w'‖ := by
    have h := ((hM s hs).2.comp meridionalEmbedding.lipschitz).norm_sub_le w w'
    have hc := PiLp.norm_apply_le (u (meridionalEmbedding w) s-u (meridionalEmbedding w') s) i
    simpa only [PiLp.sub_apply,hzero,sub_zero] using hc.trans h
  have haxis (s : ℝ) (hs : s ∈ Icc 0 b) (z : ℝ) : u (meridionalEmbedding (0,z)) s 0 = 0 := by
    obtain ⟨ur,uz,hu⟩ := hn
    rw [hu s (hI hs)]
    simp [meridionalEmbedding_coords,cylindricalRadius]
  refine ⟨(M:ℝ)*‖meridionalEmbedding‖,fun s hs w => ⟨?_,?_⟩⟩
  · simpa [Prod.norm_def] using hcoord s hs w (0,w.2) 0 (haxis s hs _)
  · simpa [Prod.norm_def] using hcoord s hs w (w.1,0) 2 (hplane s hs _)

/-- No swirl makes the radial velocity zero on the axis. Vanishing of the
axial velocity on the equatorial plane then preserves the upper quadrant. -/
theorem meridionalFlow_positive_quadrant {α b : ℝ} {I : Set ℝ} {u₀ : Space → Space}
    {u : Space → ℝ → Space} {p : Space → ℝ → ℝ} {φ : Plane → ℝ → Plane}
    (he : ClassicalEulerOn α I u₀ u p) (hn : NoSwirlOn I u) (hf : IsMeridionalFlowOn I u φ)
    (hI : Icc 0 b ⊆ I) (hplane : ∀ s ∈ Icc 0 b, ∀ r : ℝ, u (meridionalEmbedding (r,0)) s 2 = 0)
    {t : ℝ} (ht : t ∈ Icc 0 b) {y : Plane} (hr : 0 < y.1) (hz : 0 < y.2) :
    0 < (φ y t).1 ∧ 0 < (φ y t).2 := by
  obtain ⟨K,hK⟩ := projected_component_bounds he hn hI hplane
  let U := fun s => u (meridionalEmbedding (φ y s)) s
  have hd (s : ℝ) (hs : s ∈ Icc 0 b) : HasDerivWithinAt (φ y) (U s 0,U s 2) (Icc 0 b) s := by
    simpa [U,meridionalEmbedding_coords] using (hf.2.2 s (hI hs) y).mono hI
  constructor
  · apply positive_of_deriv_bounded_by_self (f := fun s => (φ y s).1) (g := fun s => U s 0)
      (by simpa [hf.1] using hr) (fun s hs => (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt s (hd s hs))
      (K := K) _ t ht
    intro s hs
    exact (hK s hs (φ y s)).1
  · apply positive_of_deriv_bounded_by_self (f := fun s => (φ y s).2) (g := fun s => U s 2)
      (by simpa [hf.1] using hz) (fun s hs => (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt s (hd s hs))
      (K := K) _ t ht
    intro s hs
    exact (hK s hs (φ y s)).2

end
end EulerBlowup
