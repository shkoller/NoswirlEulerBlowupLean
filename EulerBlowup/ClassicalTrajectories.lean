import EulerBlowup.FlowSeparation
import Mathlib.Analysis.ODE.PicardLindelof

/-! Construction and uniqueness of Cartesian trajectories on compact Euler time intervals. -/
namespace EulerBlowup
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

/-- Every prescribed classical Euler velocity generates Cartesian trajectories
from all of three-space over the entire compact slab. A uniform bound for the
velocity gives a Picard ball of radius bM about each initial point. -/
theorem ClassicalEulerOn.cartesian_trajectories {α b : ℝ} {I : Set ℝ} {u₀ : Space → Space}
    {u : Space → ℝ → Space} {p : Space → ℝ → ℝ} (he : ClassicalEulerOn α I u₀ u p)
    (hb : 0 ≤ b) (hI : Icc 0 b ⊆ I) :
    ∃ F : Space → ℝ → Space, (∀ x, F x 0 = x) ∧
      (∀ x t, t ∈ Icc 0 b → HasDerivWithinAt (F x) (u (F x t) t) (Icc 0 b) t) ∧
      ContinuousOn (fun q : Space × ℝ => F q.1 q.2) (univ ×ˢ Icc 0 b) ∧
      ∀ x (f : ℝ → Space), f 0 = x →
        (∀ t ∈ Icc 0 b, HasDerivWithinAt f (u (f t) t) (Icc 0 b) t) →
        EqOn f (F x) (Icc 0 b) := by
  obtain ⟨M,hM⟩ := he.uniform_velocity_bounds isCompact_Icc hI
  let t₀ : Icc 0 b := ⟨0,left_mem_Icc.mpr hb⟩
  let v := fun (t : ℝ) (x : Space) => u x t
  have pic (x : Space) : IsPicardLindelof v t₀ x (M*⟨b,hb⟩) 0 M M := by
    constructor
    · exact fun t ht => (hM t ht).2.lipschitzOnWith
    · intro y _
      exact he.joint_continuity.1.comp (f := fun t : ℝ => (y,t)) (continuous_const.prodMk continuous_id).continuousOn
        (fun _ ht => ⟨mem_univ _,hI ht⟩)
    · exact fun t ht y _ => (hM t ht).1 y
    · simp [t₀,max_eq_left hb]
  choose F hf₀ hf using fun x => (pic x).exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  change ∀ x, F x 0 = x at hf₀
  have times (f : ℝ → Space) (h : ∀ s ∈ Icc 0 b, HasDerivWithinAt f (v s (f s)) (Icc 0 b) s) :
      ContinuousOn f (Icc 0 b) ∧ ∀ s ∈ Ico 0 b, HasDerivWithinAt f (v s (f s)) (Ici s) s :=
    ⟨fun s hs => (h s hs).continuousWithinAt, fun s hs => (h s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem hs)⟩
  have stability {f g : ℝ → Space}
      (hf : ∀ t ∈ Icc 0 b, HasDerivWithinAt f (v t (f t)) (Icc 0 b) t)
      (hg : ∀ t ∈ Icc 0 b, HasDerivWithinAt g (v t (g t)) (Icc 0 b) t) (t : ℝ) (ht : t ∈ Icc 0 b) :
      dist (f t) (g t) ≤ dist (f 0) (g 0) * Real.exp (M*t) := by
    have h := dist_le_of_trajectories_ODE_of_mem (v := v) (s := fun _ => (univ : Set Space))
      (fun t ht => (hM t (Ico_subset_Icc_self ht)).2.lipschitzOnWith) (times f hf).1 (times f hf).2
      (fun _ _ => mem_univ _) (times g hg).1 (times g hg).2 (fun _ _ => mem_univ _) le_rfl t ht
    simpa using h
  refine ⟨F,hf₀,hf,?_,?_⟩
  · let K : ℝ≥0 := ⟨Real.exp (M*b),(Real.exp_pos _).le⟩
    apply continuousOn_prod_of_continuousOn_lipschitzOnWith _ K
    · exact fun x _ => (times _ (hf x)).1
    · intro t ht
      apply LipschitzOnWith.of_dist_le_mul
      intro x _ y _
      have h := stability (hf x) (hf y) t ht
      simpa only [K,hf₀, mul_comm] using h.trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 M.coe_nonneg)) (dist_nonneg : 0 ≤ dist (F x 0) (F y 0)))
  · intro x f h0 hd t ht
    have h := stability hd (hf x) t ht
    simpa only [h0,hf₀,dist_self,zero_mul,dist_le_zero] using h

end
end EulerBlowup
