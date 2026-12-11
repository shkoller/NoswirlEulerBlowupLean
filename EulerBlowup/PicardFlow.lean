import EulerBlowup.PicardSources
import EulerBlowup.PicardJacobian
import EulerBlowup.DivCurlSchauder

/-! Picard iteration for the material Biot–Savart integral. -/

namespace EulerBlowup
open Set Metric MeasureTheory Function
open scoped NNReal Topology
set_option maxHeartbeats 1200000
noncomputable section

/-- On the displacement ball the integral defines a locally Lipschitz vector
field in the full spatial Hölder norm. -/
theorem picard_biot_field {α : ℝ} (hp : 0<α) (hu : α<1) (S H : ℝ) (hH : 0≤H) :
    ∃ K B : ℝ≥0, ∀ ω : Space → Space,
    Continuous ω → tsupport ω ⊆ closedBall 0 S → (∀ x, ‖ω x‖≤H) →
    (∀ x y, ‖ω x-ω y‖ ≤ H*‖x-y‖^α) →
    (∀ ψ : Space → ℝ, ContDiff ℝ 1 ψ → (∫ y, fderiv ℝ ψ y (ω y)) = 0) →
    ∃ F : holderDisplacement α → holderDisplacement α, ‖F 0‖₊≤B ∧
      LipschitzOnWith K F (closedBall 0 (1/8)) ∧
      ∀ f ∈ closedBall 0 (1/8), ∀ X, displacementEval α X (F f) = picardMaterialVelocity ω f X := by
  obtain ⟨M,hM,reconstruct⟩ := picard_trial_reconstruction (S := S) hp hu hH
  obtain ⟨C,hC,src⟩ := picard_relative_source_bounds hp hu hM
  obtain ⟨P,hP,ell⟩ := div_curl_schauder hp hu
  let V := closedBall (0:Space) S
  let mass : ℝ := ∫ x, V.indicator (fun _ => H) x
  have massPos : 0≤mass := integral_nonneg (fun x => indicator_nonneg (fun _ _ => hH) x)
  obtain ⟨L,hL,uniform⟩ := picard_material_velocity_uniform_sup hH massPos
  let N := L+P*(L+C+C)
  have n : 0≤N := add_nonneg hL (mul_nonneg hP.le (by positivity))
  refine ⟨⟨8*N, by positivity⟩, ⟨8*M, by linarith⟩, fun ω hc supp size hold div => ?_⟩
  have recover := reconstruct ω hc supp size hold div
  have compact : HasCompactSupport ω := (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) supp
  have hi : Integrable ω volume := hc.integrable_of_hasCompactSupport compact
  have hmass : (∫ x, ‖ω x‖)≤mass := by
    have integ : Integrable (V.indicator (fun _ => H)) volume :=
      (integrableOn_const (μ := volume) (s := V) measure_closedBall_lt_top.ne).integrable_indicator isClosed_closedBall.measurableSet
    apply integral_mono hi.norm integ
    intro x
    by_cases hx : x ∈ V
    · simpa only [indicator_of_mem hx] using size x
    · change ‖ω x‖ ≤ _
      rw [indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport (fun h => hx (supp h)),norm_zero]
  have supdiff := uniform hc hi size hmass
  have reg (f : holderDisplacement α) (hf : f ∈ closedBall 0 (1/8)) : IsHolderVelocity α (picardMaterialVelocity ω f) := by
    obtain ⟨u,ru,_,sz,hd,_,_,rep⟩ := recover f (by simpa using hf)
    obtain ⟨r,s,d⟩ := picard_composition_bounds hp hu (by linarith : 0≤M) f (by simpa using hf)
      ru (fun x => ⟨(sz x).1,(sz x).2.1⟩) (fun x y => (hd x y).1)
    rw [rep]
    exact ⟨r,8*M,by linarith,s,d⟩
  classical
  let F := fun f : holderDisplacement α => if hf : f ∈ closedBall 0 (1/8) then displacementOfHolder (reg f hf) else 0
  have rep (f) (hf : f ∈ closedBall 0 (1/8)) : ((F f).val.1 : Space → Space)=picardMaterialVelocity ω f := by
    dsimp only [F]
    rw [dif_pos hf]
    rfl
  refine ⟨F,?_,LipschitzOnWith.of_dist_le_mul (fun f hf g hg => ?_),
    fun f hf x => congrFun (rep f hf) x⟩
  · have z : (0:holderDisplacement α)∈closedBall 0 (1/8) := mem_closedBall_self (by norm_num)
    obtain ⟨u,ru,_,sz,hd,_,_,repr⟩ := recover 0 (by simp)
    obtain ⟨_,sb,hd'⟩ := picard_composition_bounds hp hu (by linarith : 0≤M) 0 (by simp) ru
      (fun x => ⟨(sz x).1,(sz x).2.1⟩) (fun x y => (hd x y).1)
    change ‖F 0‖≤8*M
    apply holderDisplacement.norm_le_of_bounds _ (by linarith)
    · simpa only [rep 0 z,repr] using sb
    · simpa only [rep 0 z,repr] using hd'
  have sf : ‖f‖≤1/8 := by simpa using hf
  have sg : ‖g‖≤1/8 := by simpa using hg
  obtain ⟨u,ru,_,su,hu',divu,cf,uf⟩ := recover f sf
  obtain ⟨v,rv,_,sv,hv',divv,cg,vg⟩ := recover g sg
  obtain ⟨A,left,right,lipA,regA⟩ := picard_trial_inverse g sg
  let θ := picardTrialMap f ∘ A
  let w := (u ∘ θ)-v
  let e := ‖f-g‖
  have e0 : 0≤e := norm_nonneg _
  have rt : ContDiff ℝ 1 θ := (contDiff_id.add (holderDisplacement.regular f)).comp regA
  have rw' : ContDiff ℝ 1 w := (ru.comp rt).sub rv
  have θlip : LipschitzWith 4 θ := by simpa only [show (2:ℝ≥0)*2=4 by norm_num] using (picard_trial_lipschitz f sf).comp lipA
  have wd (x) : fderiv ℝ w x = (fderiv ℝ u (θ x)).comp (fderiv ℝ θ x)-fderiv ℝ v x := by
    rw [show fderiv ℝ w x = _ from fderiv_sub ((ru.comp rt).differentiable one_ne_zero x)
      (rv.differentiable one_ne_zero x),fderiv_comp x (ru.differentiable one_ne_zero _) (rt.differentiable one_ne_zero x)]
  have db (x) : ‖fderiv ℝ w x‖≤5*M := by
    rw [wd]
    have t : ‖fderiv ℝ θ x‖≤4 := norm_fderiv_le_of_lipschitz ℝ θlip
    exact (norm_sub_le ..).trans ((add_le_add (((fderiv ℝ u (θ x)).opNorm_comp_le _).trans
      (mul_le_mul (su _).2.1 t (norm_nonneg _) (by linarith))) (sv x).2.1).trans_eq (by ring))
  have bound := supdiff f.val.1 g.val.1 e (holderDisplacement.regular f) (holderDisplacement.regular g)
    (fun x => ⟨((holderDisplacement.bounds f).1 x).2.trans (sf.trans (by norm_num)),
      ((holderDisplacement.bounds g).1 x).2.trans (sg.trans (by norm_num))⟩)
    (fun x => by simpa only [holderDisplacement.derivative] using ((holderDisplacement.bounds (f-g)).1 x).2)
  have val (x) : ‖w x‖≤L*e := by
    have b := bound (A x)
    change ‖picardMaterialVelocity ω f (A x)-picardMaterialVelocity ω g (A x)‖≤_ at b
    simpa only [uf,vg,comp_apply,right x,w,θ,Pi.sub_apply] using b
  obtain ⟨ss,hs⟩ := src ω u v f g sf sg left right lipA (regA.differentiable one_ne_zero)
    (ru.differentiable one_ne_zero) (rv.differentiable one_ne_zero) divu divv
    (fun x => (su x).2.1) (fun x => (sv x).2.2) (fun x y => (hu' x y).1) (fun x y => (hv' x y).2) cf cg
  obtain ⟨est,holder⟩ := ell rw' ⟨5*M,db⟩ (mul_nonneg hL e0) (mul_nonneg hC e0) (mul_nonneg hC e0) val ss hs
  have c₁ : L*e≤N*e := mul_le_mul_of_nonneg_right (by dsimp [N]; nlinarith [mul_nonneg hP.le (by positivity : 0≤L+C+C)]) e0
  have c₂ : P*(L*e+C*e+C*e)≤N*e := by
    rw [show P*(L*e+C*e+C*e)=(P*(L+C+C))*e by ring]
    exact mul_le_mul_of_nonneg_right (by dsimp [N]; linarith) e0
  obtain ⟨_,vb,vd⟩ := picard_composition_bounds hp hu (mul_nonneg n e0) g sg rw'
    (fun x => ⟨(val x).trans c₁,(est x).trans c₂⟩)
    (fun x y => (holder x y).trans (mul_le_mul_of_nonneg_right c₂ (Real.rpow_nonneg (norm_nonneg _) _)))
  have same : ((F f-F g).val.1 : Space → Space)=w ∘ picardTrialMap g := by
    funext x
    change (F f).val.1 x-(F g).val.1 x=_
    rw [congrFun (rep f hf),congrFun (rep g hg),uf,vg]
    simp only [w,θ,comp_apply,Pi.sub_apply,left x]
  rw [show dist (F f) (F g)=‖F f-F g‖ from dist_eq_norm ..,show dist f g=‖f-g‖ from dist_eq_norm ..]
  change ‖F f-F g‖≤(8*N)*e
  rw [mul_assoc]
  apply holderDisplacement.norm_le_of_bounds _ (by positivity)
  · simpa only [same] using vb
  · simpa only [same] using vd

/-- A common interval for all compact, solenoidal vorticities in a bounded
Hölder class. Each trial map on the resulting solution preserves volume. -/
theorem picard_biot_local_flow {α : ℝ} (hp : 0<α) (hu : α<1) (S H : ℝ) (hH : 0≤H) :
    ∃ T : ℝ, 0<T ∧ ∀ ω : Space → Space, Continuous ω → tsupport ω ⊆ closedBall 0 S →
      (∀ x, ‖ω x‖≤H) → (∀ x y, ‖ω x-ω y‖ ≤ H*‖x-y‖^α) →
      (∀ ψ : Space → ℝ, ContDiff ℝ 1 ψ → (∫ y, fderiv ℝ ψ y (ω y)) = 0) →
      ∃ f V : ℝ → holderDisplacement α, f 0=0 ∧ ContinuousOn f (Icc 0 T) ∧ ContinuousOn V (Icc 0 T) ∧
        (∀ t ∈ Icc 0 T, HasDerivWithinAt f (V t) (Icc 0 T) t ∧
          ∀ x, displacementEval α x (V t)=picardMaterialVelocity ω (f t) x) ∧
        ∀ t ∈ Icc 0 T, ‖f t‖≤1/8 ∧ ∀ x, HasDerivWithinAt (fun s => picardTrialMap (f s) x)
          (picardMaterialVelocity ω (f t) x) (Icc 0 T) t ∧
          LinearMap.det (fderiv ℝ (picardTrialMap (f t)) x).toLinearMap=1 := by
  obtain ⟨K,B,field⟩ := picard_biot_field hp hu S H hH
  let a : ℝ≥0 := 1/8
  let T : ℝ := (a:ℝ)/(K*a+B+1)
  have ha : 0<a := by norm_num [a]
  have hT : 0<T := by dsimp only [T]; positivity
  refine ⟨T,hT,fun ω hc supp size hold div => ?_⟩
  obtain ⟨F,hB,lip,rep⟩ := field ω hc supp size hold div
  obtain ⟨_,f,init,bounds,_⟩ := local_flow_of_picard_bound_for_time ω F (a := a) (K := K) ha B hB
    (by simpa [a] using lip) (by simpa [a,picardMaterialVelocity] using rep)
  change ∀ t ∈ Icc 0 T, _ at bounds
  obtain ⟨M,_,reconstruct⟩ := picard_trial_reconstruction (S := S) hp hu hH
  have small t (ht : t∈Icc 0 T) : ‖f t‖≤1/8 := by simpa [a] using (bounds t ht).1
  have uexists (t) (ht : t∈Icc 0 T) : ∃ u : Space → Space, Differentiable ℝ u ∧
      (∀ x, (fderiv ℝ u x).trace ℝ Space=0) ∧ ((F (f t)).val.1 : Space → Space)=u ∘ picardTrialMap (f t) := by
    obtain ⟨u,ru,_,_,_,dv,_,e⟩ := reconstruct ω hc supp size hold div (f t) (small t ht)
    refine ⟨u,ru.differentiable one_ne_zero,dv,?_⟩
    exact (funext (rep _ (by simpa using small t ht))).trans e
  classical
  let u := fun t => if ht : t∈Icc 0 T then (uexists t ht).choose else 0
  have spec t (ht : t∈Icc 0 T) := (uexists t ht).choose_spec
  have path : ContinuousOn f (Icc 0 T) := fun t ht => (bounds t ht).2.1.continuousWithinAt
  refine ⟨f,F ∘ f,init,path,lip.continuousOn.comp path (fun t ht => by simpa using small t ht),
    fun t ht => ⟨(bounds t ht).2.1,rep _ (by simpa using small t ht)⟩,fun t ht => ⟨small t ht,fun x =>
    ⟨(bounds t ht).2.2 x,?_⟩⟩⟩
  exact picard_flow_jacobian_one hT.le f (F ∘ f) u init (fun t ht => (bounds t ht).2.1)
    (fun t ht => by simpa only [u,dif_pos ht,comp_apply] using (spec t ht).2.2)
    (fun t ht => by simpa only [u,dif_pos ht,comp_apply] using (spec t ht).1)
    (fun t ht => by simpa only [u,dif_pos ht,comp_apply] using (spec t ht).2.1) ht x

end
end EulerBlowup
