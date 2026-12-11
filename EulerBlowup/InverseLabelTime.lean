import EulerBlowup.InverseLabelGeometry
import EulerBlowup.InverseDerivativeContinuity
import EulerBlowup.FlowVariation

/-! Uniform time continuity of the inverse Euler label differential on compact slabs. -/
namespace EulerBlowup
open Set Filter Metric
open scoped Topology NNReal
noncomputable section
local notation "Plane" => ℝ × ℝ

theorem meridionalFlow_inverse_derivative_time_continuous {α b : ℝ} {I : Set ℝ}
    {u₀ : Space → Space} {u : Space → ℝ → Space} {p : Space → ℝ → ℝ} {φ : Plane → ℝ → Plane}
    (he : ClassicalEulerOn α I u₀ u p) (hp : 0<α) (hf : IsMeridionalFlowOn I u φ) (hI : Icc 0 b ⊆ I) :
    ∀ t∈Icc 0 b, ∀ ε>0, ∀ᶠ s in 𝓝[Icc 0 b] t, ∀ x,
      ‖fderiv ℝ (inverseLabelFlow φ · s) x-fderiv ℝ (inverseLabelFlow φ · t) x‖≤ε := by
  by_cases hb : 0≤b
  · let S := Icc 0 b
    let v := planeVelocity u
    obtain ⟨M,K,hK,bnd,vd,vD,vc,vcD,H,hH,hHH⟩ := planeVelocity_regular he hp.le hI
    let P : ℝ≥0 := ⟨Real.exp (K*b),(Real.exp_pos _).le⟩
    have d (y : Plane) s (hs:s∈S) : HasDerivWithinAt (φ y) (v (φ y s) s) S s := by
      simpa [v,planeVelocity,meridionalProjection,meridionalEmbedding_coords] using (hf.2.2 s (hI hs) y).mono hI
    have L s (hs:s∈S) : LipschitzWith K (v · s) := lipschitzWith_of_nnnorm_fderiv_le (vd _ hs) (vD _ hs)
    have lip s (hs:s∈S) : LipschitzWith P (φ · s) := by
      apply LipschitzWith.of_dist_le_mul;intro x y
      have h := trajectory_distance_on_slab L (d x) (d y) hs
      rw [hf.1,hf.1] at h
      change _ ≤ Real.exp (K*b)*dist x y
      exact h.trans (by rw [mul_comm];gcongr;exact hs.2)
    have cont x : ContinuousOn (φ x) S := fun s hs => (d x s hs).continuousWithinAt
    have V x : ContinuousOn (fun s => fderiv ℝ (v · s) (φ x s)) S :=
      vcD.comp (f:=fun s => (φ x s,s)) ((cont x).prodMk continuousOn_id)
        (fun _ h => ⟨mem_univ _,h⟩)
    obtain ⟨B,hB,sp⟩ := flow_label_derivative_estimates hp hb hf.1 d vd hK vD V hH hHH lip
    obtain ⟨a,ha,sep⟩ := meridionalFlow_uniform_separation he hf hI
    have inv t (ht:t∈S) := meridionalFlow_inverse he hp hf ht.1 ((Icc_subset_Icc_right ht.2).trans hI)
    have ilip s (hs:s∈S) : LipschitzWith ⟨a⁻¹,inv_nonneg.mpr ha.le⟩ (inverseLabelFlow φ · s) := by
      apply LipschitzWith.of_dist_le_mul;intro x y
      have h := sep s hs (inverseLabelFlow φ x s) (inverseLabelFlow φ y s)
      have eq z : φ (inverseLabelFlow φ z s) s=z := (inv s hs).2.1 z
      rw [eq,eq] at h
      change ‖inverseLabelFlow φ x s-inverseLabelFlow φ y s‖ ≤ a⁻¹*‖x-y‖
      rw [←div_eq_inv_mul];exact (le_div_iff₀ ha).mpr ((mul_comm ..).trans_le h)
    have pair := (meridionalFlow_joint_continuous he hf hI).prodMk continuous_snd.continuousOn
    have maps : MapsTo (fun q : Plane × ℝ => (φ q.1 q.2,q.2)) (univ ×ˢ S) (univ ×ˢ S) :=
      fun _ h => ⟨mem_univ _,h.2⟩
    have odeD (y : Plane) s (hs:s∈S) :=
      flow_variational_eq hf.1 d (fun _ t ht => vd t ht _) (fun _ t ht => (sp t ht).1.differentiable one_ne_zero _)
        (fun x => vc.comp (f:=fun t => (φ x t,t)) ((cont x).prodMk continuousOn_id)
          (fun _ h => ⟨mem_univ _,h⟩))
        ((vcD.comp pair maps).clm_comp (meridionalFlow_derivative_joint_continuous he hf hI)) y s hs
    apply inverse_derivative_time_continuous (L:=(K:ℝ)*(P:ℝ)) (F:=fun s x => φ x s) hp hB
      (fun s hs => (sp s hs).1.differentiable one_ne_zero) (fun s hs => (inv s hs).2.2.differentiable one_ne_zero)
      (fun s hs => (inv s hs).1) (fun s hs => (inv s hs).2.1) ilip
      (fun s hs x y => (sp s hs).2 y x)
    · intro t ht s hs y
      exact (convex_Icc (0:ℝ) b).norm_image_sub_le_of_norm_hasDerivWithin_le (d y)
        (fun z hz => bnd z hz _) ht hs
    · intro t ht s hs y
      apply (convex_Icc (0:ℝ) b).norm_image_sub_le_of_norm_hasDerivWithin_le (odeD y) _ ht hs
      intro z hz
      exact ((fderiv ℝ (v · z) (φ y z)).opNorm_comp_le _).trans
        (mul_le_mul (vD z hz _) (norm_fderiv_le_of_lipschitz ℝ (lip z hz)) (norm_nonneg _) K.coe_nonneg)
  · intro t ht
    exact (hb (ht.1.trans ht.2)).elim

end
end EulerBlowup
