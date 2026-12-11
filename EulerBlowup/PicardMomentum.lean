import EulerBlowup.PicardAcceleration
import EulerBlowup.PicardEulerian

/-! The time derivative of the recovered velocity at a fixed Eulerian point. -/
namespace EulerBlowup
open MeasureTheory Set Metric Filter Function Asymptotics
open scoped Topology
noncomputable section
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 900000

/-- Recover the derivative at a fixed point from the derivative along a path. -/
private theorem time_derivative_of_material {I : Set ℝ} {t : ℝ}
    {u : Space → ℝ → Space} {γ : ℝ → Space} {v w : Space}
    (ht : t ∈ I) (hγ : HasDerivWithinAt γ w I t)
    (hspace : ∀ s ∈ I, Differentiable ℝ (u · s))
    (material : HasDerivWithinAt (fun s => u (γ s) s) v I t)
    (hnear : ∀ ε > 0, ∀ᶠ s in 𝓝[I] t, ∀ x,
      ‖fderiv ℝ (u · s) x - fderiv ℝ (u · t) x‖ ≤ ε) :
    HasDerivWithinAt (u (γ t)) (v-fderiv ℝ (u · t) (γ t) w) I t := by
  let err := fun s => (u (γ s) s-u (γ s) t)-(u (γ t) s-u (γ t) t)
  have herr : err =o[𝓝[I] t] (fun s => γ s-γ t) := by
    apply IsLittleO.of_bound
    intro ε hε
    filter_upwards [hnear ε hε,self_mem_nhdsWithin] with s hs hsI
    apply Convex.norm_image_sub_le_of_norm_fderiv_le (f := fun x => u x s-u x t) (s := univ)
      (fun x _ => (hspace s hsI x).sub (hspace t ht x)) (fun x _ => ?_) convex_univ (mem_univ _) (mem_univ _)
    rw [fderiv_fun_sub (hspace s hsI x) (hspace t ht x)]
    exact hs x
  have zero : HasDerivWithinAt err 0 I t := by
    apply HasDerivWithinAt.of_isLittleO
    simpa [err] using herr.trans_isBigO hγ.hasFDerivWithinAt.isBigO_sub
  have fixed := (hspace t ht (γ t)).hasFDerivAt.comp_hasDerivWithinAt t hγ
  convert (material.sub (fixed.sub_const (u (γ t) t))).sub zero using 1
  · funext s
    dsimp [err,Pi.sub_apply]
    abel
  · simp

/-- The inverse labels depend jointly continuously on time and position.
The inverse Lipschitz constant is uniform throughout the displacement ball. -/
private theorem picard_inverse_joint {α : ℝ} {I : Set ℝ} (f : ℝ → holderDisplacement α)
    (cont : ContinuousOn f I) (small : ∀ t∈I, ‖f t‖≤1/8) :
    ∃ A : ℝ → Space → Space, ContinuousOn (fun p : ℝ × Space => A p.1 p.2) (I ×ˢ univ) ∧
      ∀ t∈I, LeftInverse (A t) (picardTrialMap (f t)) ∧ RightInverse (A t) (picardTrialMap (f t)) := by
  classical
  have existsA t (ht : t∈I) := picard_trial_inverse (f t) (small t ht)
  let A := fun t => if ht : t∈I then (existsA t ht).choose else id
  have spec t (ht : t∈I) : LeftInverse (A t) (picardTrialMap (f t)) ∧ RightInverse (A t) (picardTrialMap (f t)) ∧ LipschitzWith 2 (A t) := by
    have h := (existsA t ht).choose_spec
    simpa only [A,dif_pos ht] using (show LeftInverse (existsA t ht).choose _ ∧ RightInverse (existsA t ht).choose _ ∧
      LipschitzWith 2 (existsA t ht).choose from ⟨h.1,h.2.1,h.2.2.1⟩)
  refine ⟨A,?_,fun t ht => ⟨(spec t ht).1,(spec t ht).2.1⟩⟩
  intro p hp
  have tf : ContinuousOn (fun q : ℝ × Space => f q.1) (I ×ˢ univ) :=
    cont.comp continuous_fst.continuousOn (fun _ h => h.1)
  have dx : Tendsto (fun q : ℝ × Space => ‖q.2-p.2‖) (𝓝[I ×ˢ univ] p) (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp continuous_snd.continuousWithinAt
  have df : Tendsto (fun q : ℝ × Space => ‖f q.1-f p.1‖) (𝓝[I ×ˢ univ] p) (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp (tf p hp)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _ (by simpa using (dx.add df).const_mul 2)
  filter_upwards [self_mem_nhdsWithin] with q hq
  let a := A p.1 p.2
  have eq := (spec q.1 hq.1).1 a
  have close : ‖picardTrialMap (f p.1) a-picardTrialMap (f q.1) a‖≤‖f q.1-f p.1‖ := by
    rw [norm_sub_rev]
    change ‖(a+_)-(a+_)‖≤_
    rw [add_sub_add_left_eq_sub]
    exact ((holderDisplacement.bounds (f q.1-f p.1)).1 a).1
  have px : picardTrialMap (f p.1) a=p.2 := (spec p.1 hp.1).2.1 _
  rw [px] at close
  calc
    ‖A q.1 q.2-a‖ = ‖A q.1 q.2-A q.1 (picardTrialMap (f q.1) a)‖ := by rw [eq]
    _ ≤ 2*‖q.2-picardTrialMap (f q.1) a‖ := (spec q.1 hq.1).2.2.norm_sub_le .. 
    _ ≤ _ := mul_le_mul_of_nonneg_left ((norm_sub_le_norm_sub_add_norm_sub _ p.2 _).trans
      (add_le_add le_rfl close)) (by norm_num)

attribute [local irreducible] picardMaterialVelocity picardMaterialAcceleration

/-- A jointly continuous material acceleration in physical coordinates
and the pointwise Eulerian time derivative, including the initial endpoint. -/
theorem picard_eulerian_acceleration {α γ T : ℝ} {ω : Space → Space}
    (hc : Continuous ω) (hw : HasCompactSupport ω) (f V : ℝ → holderDisplacement α)
    (u : Space → ℝ → Space) (cf : ContinuousOn f (Icc 0 T)) (cV : ContinuousOn V (Icc 0 T))
    (ode : ∀ t∈Icc 0 T, HasDerivWithinAt f (V t) (Icc 0 T) t)
    (small : ∀ t∈Icc 0 T, ‖f t‖≤1/8)
    (vel : ∀ t∈Icc 0 T, ∀ a, displacementEval α a (V t)=u (picardTrialMap (f t) a) t)
    (kernel : ∀ t∈Icc 0 T, ∀ a, picardMaterialVelocity ω (f t) a=u (picardTrialMap (f t) a) t)
    (reg : ∀ t∈Icc 0 T, Differentiable ℝ (u · t)) (ct : ContinuousVelocityOn γ (Icc 0 T) u) :
    ∃ b : Space → ℝ → Space, ContinuousOn (fun p : ℝ × Space => b p.2 p.1) (Icc 0 T ×ˢ univ) ∧
      ∀ t∈Icc 0 T, ∀ x, HasDerivWithinAt (u x) (b x t-fderiv ℝ (u · t) x (u x t)) (Icc 0 T) t := by
  obtain ⟨M,bound⟩ := (isCompact_Icc : IsCompact (Icc 0 T)).exists_bound_of_continuousOn cV
  obtain ⟨A,contA,inv⟩ := picard_inverse_joint f cf small
  let b := fun x t => picardMaterialAcceleration ω (f t) (V t) (A t x)
  obtain ⟨continuous,der⟩ := picard_material_velocity_time_c1 (α := α) (T := T) (M := M) (f := f) (V := V) hc hw cf cV ode small bound
  have lift : ContinuousOn (fun q : ℝ × Space => (q.1,A q.1 q.2)) (Icc 0 T ×ˢ univ) :=
    continuous_fst.continuousOn.prodMk contA
  have maps : MapsTo (fun q : ℝ × Space => (q.1,A q.1 q.2)) (Icc 0 T ×ˢ univ) (Icc 0 T ×ˢ univ) :=
    fun q h => ⟨h.1,mem_univ _⟩
  have cb : ContinuousOn (fun q : ℝ × Space => b q.2 q.1) (Icc 0 T ×ˢ univ) := continuous.comp lift maps
  refine ⟨b,cb,?_⟩
  intro t ht x
  let a := A t x
  let path := fun s => picardTrialMap (f s) a
  have atT : path t=x := (inv t ht).2 x
  have traj : HasDerivWithinAt path (u (path t) t) (Icc 0 T) t := by
    change HasDerivWithinAt path (u (picardTrialMap (f t) a) t) (Icc 0 T) t
    rw [←vel t ht a]
    exact ((displacementEval α a).hasFDerivAt.comp_hasDerivWithinAt t (ode t ht)).const_add a
  have atLabel : HasDerivWithinAt (fun s => picardMaterialVelocity ω (f s) a) (b x t) (Icc 0 T) t := der t ht a
  have along : HasDerivWithinAt (fun s => u (path s) s) (b x t) (Icc 0 T) t :=
    atLabel.congr (fun s hs => (kernel s hs a).symm) (kernel t ht a).symm
  have fixed := time_derivative_of_material (γ := path) (u := u) ht traj reg along
    (fun ε he => (ct t ht ε he).mono (fun s hs x => (hs.2.1 x).2))
  simpa only [atT] using fixed

end
end EulerBlowup
