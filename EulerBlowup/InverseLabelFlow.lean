import EulerBlowup.MeridionalFlowExistence

/-! Inverse meridional labels from the ODE with reversed time. -/
namespace EulerBlowup
open Set Filter Metric
open scoped Topology NNReal
noncomputable section
local notation "Plane" => ℝ × ℝ

def inverseLabelFlow (φ : Plane → ℝ → Plane) (x : Plane) (t : ℝ) : Plane :=
  Function.invFun (φ · t) x

/-- The backwards flow is a C¹ inverse on the entire signed meridional
plane, including the axis and the equator. -/
theorem meridionalFlow_inverse {α t : ℝ} {I : Set ℝ} {u₀ : Space → Space}
    {u : Space → ℝ → Space} {p : Space → ℝ → ℝ} {φ : Plane → ℝ → Plane}
    (he : ClassicalEulerOn α I u₀ u p) (hp : 0<α) (hf : IsMeridionalFlowOn I u φ)
    (ht : 0≤t) (hI : Icc 0 t ⊆ I) :
    Function.LeftInverse (inverseLabelFlow φ · t) (φ · t) ∧
    Function.RightInverse (inverseLabelFlow φ · t) (φ · t) ∧
    ContDiff ℝ 1 (inverseLabelFlow φ · t) := by
  obtain ⟨M,K,hK,bnd,vd,vD,vc,vcD,H,hH,hHH⟩ := planeVelocity_regular he hp.le hI
  let v := planeVelocity u
  let w := fun (x : Plane) s => -v x (t-s)
  let S := Icc 0 t
  have maps : MapsTo (fun s => t-s) S S :=
    fun s hs => ⟨sub_nonneg.mpr hs.2,sub_le_self _ hs.1⟩
  have pm : MapsTo (fun q : Plane × ℝ => (q.1,t-q.2)) (univ ×ˢ S) (univ ×ˢ S) :=
    fun q hq => ⟨mem_univ _,maps hq.2⟩
  have cp : Continuous (fun q : Plane × ℝ => (q.1,t-q.2)) := continuous_fst.prodMk (continuous_const.sub continuous_snd)
  have dw (s : ℝ) (hs:s∈S) x : fderiv ℝ (w · s) x = -fderiv ℝ (v · (t-s)) x :=
    ((vd _ (maps hs) x).hasFDerivAt.neg).fderiv
  have wd s (hs:s∈S) : Differentiable ℝ (w · s) := (vd _ (maps hs)).neg
  have wb s (hs:s∈S) x : ‖w x s‖≤M := by simpa only [w,norm_neg] using bnd _ (maps hs) x
  have wD s (hs:s∈S) x : ‖fderiv ℝ (w · s) x‖≤K := by rw [dw s hs,norm_neg];exact vD _ (maps hs) _
  have wH s (hs:s∈S) x y : ‖fderiv ℝ (w · s) x-fderiv ℝ (w · s) y‖≤H*‖x-y‖^α := by
    rw [dw s hs,dw s hs,neg_sub_neg,norm_sub_rev];exact hHH _ (maps hs) _ _
  have wc : ContinuousOn (fun q : Plane × ℝ => w q.1 q.2) (univ ×ˢ S) := (vc.comp cp.continuousOn pm).neg
  have wcD : ContinuousOn (fun q : Plane × ℝ => fderiv ℝ (w · q.2) q.1) (univ ×ˢ S) :=
    (vcD.comp cp.continuousOn pm).neg.congr (fun q hq => dw _ hq.2 _)
  obtain ⟨G,init,reg,ode⟩ := exists_flow_on_slab hp ht hK wb wd wD wc wcD hH wH
  have V s (hs:s∈S) : LipschitzWith K (v · s) := lipschitzWith_of_nnnorm_fderiv_le (vd _ hs) (vD _ hs)
  have W s (hs:s∈S) : LipschitzWith K (w · s) := lipschitzWith_of_nnnorm_fderiv_le (wd _ hs) (wD _ hs)
  have f (x : Plane) s (hs:s∈S) : HasDerivWithinAt (φ x) (v (φ x s) s) S s := by
    simpa [v,planeVelocity,meridionalProjection,meridionalEmbedding_coords] using (hf.2.2 s (hI hs) x).mono hI
  have backG x s (hs:s∈S) : HasDerivWithinAt (fun r => G x (t-r)) (v (G x (t-s)) s) S s := by
    simpa [w] using (ode x _ (maps hs)).scomp s ((hasDerivAt_id s).const_sub t).hasDerivWithinAt maps
  have backF x s (hs:s∈S) : HasDerivWithinAt (fun r => φ x (t-r)) (w (φ x (t-s)) s) S s := by
    simpa only [w,Function.comp_def,smul_neg,neg_smul,one_smul] using
      (f x _ (maps hs)).scomp s ((hasDerivAt_id s).const_sub t).hasDerivWithinAt maps
  have left : Function.LeftInverse (G · t) (φ · t) := by
    intro x
    have h := trajectory_distance_on_slab W (ode (φ x t)) (backF x) (right_mem_Icc.mpr ht)
    simpa [init,hf.1,dist_le_zero] using h
  have right : Function.RightInverse (G · t) (φ · t) := by
    intro x
    have h := trajectory_distance_on_slab V (f (G x t)) (backG x) (right_mem_Icc.mpr ht)
    simpa [init,hf.1,dist_le_zero] using h
  have eq : (inverseLabelFlow φ · t) = (G · t) :=
    Function.invFun_eq_of_injective_of_rightInverse left.injective right
  rw [eq]
  exact ⟨left,right,reg t (right_mem_Icc.mpr ht)⟩

end
end EulerBlowup
