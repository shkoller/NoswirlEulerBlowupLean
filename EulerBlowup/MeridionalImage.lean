import EulerBlowup.QuadrantPreservation
import EulerBlowup.ClassicalTrajectories

/-! The origin and the image of the open upper quadrant for a meridional Euler flow. -/
namespace EulerBlowup
open Set Filter
open scoped Topology NNReal
noncomputable section
local notation "Plane" => ℝ × ℝ
local notation "Q" => SProd.sprod (Ioi (0:ℝ)) (Ioi (0:ℝ))

/-- Solving the particle equation from its terminal point proves that every
point of the open upper quadrant is the image of a label in that quadrant. -/
theorem meridionalFlow_image {α t : ℝ} {I : Set ℝ} {u₀ : Space → Space}
    {u : Space → ℝ → Space} {p : Space → ℝ → ℝ} {φ : Plane → ℝ → Plane}
    (he : ClassicalEulerOn α I u₀ u p) (hn : NoSwirlOn I u) (hf : IsMeridionalFlowOn I u φ)
    (ht : 0 ≤ t) (hI : Icc 0 t ⊆ I)
    (hplane : ∀ s ∈ Icc 0 t, ∀ r : ℝ, u (meridionalEmbedding (r,0)) s 2 = 0) :
    φ (0,0) t = (0,0) ∧ Function.Injective (φ · t) ∧ BijOn (φ · t) Q Q := by
  let v := fun s y => meridionalProjection (u (meridionalEmbedding y) s)
  obtain ⟨M,hM⟩ := he.uniform_velocity_bounds isCompact_Icc hI
  let K := ‖meridionalProjection‖₊*M*‖meridionalEmbedding‖₊
  let L := ‖meridionalProjection‖₊*M
  have hv (s : ℝ) (hs : s ∈ Icc 0 t) : LipschitzWith K (v s) :=
    (meridionalProjection.lipschitz.comp (hM s hs).2).comp meridionalEmbedding.lipschitz
  have H (y : Plane) (s : ℝ) (hs : s ∈ Icc 0 t) :
      HasDerivWithinAt (φ y) (v s (φ y s)) (Icc 0 t) s := by
    simpa [v,meridionalProjection,meridionalEmbedding_coords] using (hf.2.2 s (hI hs) y).mono hI
  have coincide (f : ℝ → Plane) (hd : ∀ s ∈ Icc 0 t, HasDerivWithinAt f (v s (f s)) (Icc 0 t) s) :
      f t = φ (f 0) t := by
    have h := dist_le_of_trajectories_ODE_of_mem (v := v) (s := fun _ => (univ : Set Plane)) (δ := 0)
      (fun s hs => (hv s (Ico_subset_Icc_self hs)).lipschitzOnWith)
      (fun s hs => (hd s hs).continuousWithinAt)
      (fun s hs => (hd s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hs))
      (fun _ _ => mem_univ _) (fun s hs => (H (f 0) s hs).continuousWithinAt)
      (fun s hs => (H (f 0) s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hs))
      (fun _ _ => mem_univ _) (by simp [hf.1]) t (right_mem_Icc.mpr ht)
    simpa using h
  obtain ⟨N,hN⟩ := projected_component_bounds he hn hI hplane
  have hzero (s : ℝ) (hs : s ∈ Icc 0 t) : v s (0,0) = 0 := by
    have h := hN s hs (0,0)
    simpa [v,meridionalProjection, Prod.ext_iff] using h
  have hfix := coincide (fun _ => (0,0)) (fun s hs => by
    rw [show (fun _ : ℝ => ((0,0):Plane)) s = (0,0) from rfl,hzero s hs]
    exact hasDerivWithinAt_const _ _ _)
  obtain ⟨c,hc,hsep⟩ := meridionalFlow_uniform_separation he hf hI
  have hinj : Function.Injective (φ · t) := by
    intro x y hxy
    have h := hsep t (right_mem_Icc.mpr ht) x y
    change φ x t = φ y t at hxy
    rw [hxy,sub_self,norm_zero] at h
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_right h hc) (norm_nonneg _)))
  refine ⟨hfix.symm,hinj,(fun _ hy => meridionalFlow_positive_quadrant he hn hf hI hplane (right_mem_Icc.mpr ht) hy.1 hy.2),hinj.injOn,?_⟩
  intro x hx
  let last : Icc 0 t := ⟨t,right_mem_Icc.mpr ht⟩
  have pic : IsPicardLindelof v last x (L*⟨t,ht⟩) 0 L K := by
    constructor
    · exact fun s hs => (hv s hs).lipschitzOnWith
    · intro y _
      exact meridionalProjection.continuous.comp_continuousOn (he.joint_continuity.1.comp
        (f := fun s : ℝ => (meridionalEmbedding y,s)) (continuous_const.prodMk continuous_id).continuousOn
        (fun _ hs => ⟨mem_univ _,hI hs⟩))
    · intro s hs y _
      exact (meridionalProjection.le_opNorm _).trans (mul_le_mul_of_nonneg_left ((hM s hs).1 _) (norm_nonneg _))
    · simp [last,max_eq_right ht]
  obtain ⟨f,hft,hd⟩ := pic.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  change f t = x at hft
  have maps : MapsTo (fun s => t-s) (Icc 0 t) (Icc 0 t) :=
    fun _ hs => ⟨sub_nonneg.mpr hs.2, sub_le_self _ hs.1⟩
  have back (s : ℝ) (hs : s ∈ Icc 0 t) :
      HasDerivWithinAt (fun s => f (t-s)) (-v (t-s) (f (t-s))) (Icc 0 t) s := by
    simpa using (hd _ (maps hs)).scomp s ((hasDerivAt_id s).const_sub t).hasDerivWithinAt maps
  refine ⟨f 0,⟨?_,?_⟩,(coincide f hd).symm.trans hft⟩
  · have h := positive_of_deriv_bounded_by_self (f := fun s => (f (t-s)).1)
      (g := fun s => (-v (t-s) (f (t-s))).1) (K := N)
      (by simpa [hft] using hx.1)
      (fun s hs => (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt s (back s hs))
      (fun s hs => by simpa [v,meridionalProjection] using (hN _ (maps hs) (f (t-s))).1)
      t (right_mem_Icc.mpr ht)
    simpa using h
  · have h := positive_of_deriv_bounded_by_self (f := fun s => (f (t-s)).2)
      (g := fun s => (-v (t-s) (f (t-s))).2) (K := N)
      (by simpa [hft] using hx.2)
      (fun s hs => (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt s (back s hs))
      (fun s hs => by simpa [v,meridionalProjection] using (hN _ (maps hs) (f (t-s))).2)
      t (right_mem_Icc.mpr ht)
    simpa using h

end
end EulerBlowup
