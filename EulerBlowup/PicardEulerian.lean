import EulerBlowup.PicardFlow
import EulerBlowup.BiotSavartEnergyContinuity

/-! Continuity in physical coordinates for the velocity of a material flow. -/
namespace EulerBlowup
open Set Metric MeasureTheory Filter Function
open scoped Topology
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 400000
noncomputable section

/-- Strong continuity in the supremum norm and a uniform α estimate
give continuity of the Hölder differences at exponent α/2. -/
private theorem holder_half_continuity {α N : ℝ} (hN : 0≤N)
    {I : Set ℝ} {Ω : ℝ → Space → Space}
    (holder : ∀ t∈I, ∀ x y, ‖Ω t x-Ω t y‖≤N*‖x-y‖^α)
    (sup : ∀ t∈I, ∀ b : ℝ, 0<b → ∀ᶠ s in 𝓝[I] t, ∀ x, ‖Ω s x-Ω t x‖≤b)
    {t : ℝ} (ht : t∈I) {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ s in 𝓝[I] t, (∀ x, ‖Ω s x-Ω t x‖≤ε) ∧
      ∀ x y, ‖(Ω s x-Ω t x)-(Ω s y-Ω t y)‖≤ε*‖x-y‖^(α/2) := by
  let b := min ε (ε^2/(4*(N+1)))
  have hb : 0<b := lt_min hε (by positivity)
  have small : 4*b*(N+1)≤ε^2 := by
    have h := (le_div_iff₀ (by positivity : 0<4*(N+1))).mp (min_le_right ε (ε^2/(4*(N+1))))
    dsimp [b]; linarith only [h]
  filter_upwards [self_mem_nhdsWithin,sup t ht b hb] with s hs bound
  refine ⟨fun x => (bound x).trans (min_le_left ..),fun x y => ?_⟩
  let d := ‖(Ω s x-Ω t x)-(Ω s y-Ω t y)‖
  have d₀ : 0≤d := norm_nonneg _
  have ds : d≤2*b := (norm_sub_le ..).trans (by linarith [bound x,bound y])
  have dh : d≤2*N*‖x-y‖^α := by
    dsimp only [d]
    rw [sub_sub_sub_comm]
    exact (norm_sub_le ..).trans (by linarith [holder s hs x y,holder t ht x y])
  have sq := mul_le_mul ds dh d₀ (by positivity : 0≤2*b)
  have pos := Real.rpow_nonneg (norm_nonneg (x-y)) (α/2)
  have pow : (‖x-y‖^(α/2))^2=‖x-y‖^α := by
    rw [←Real.rpow_mul_natCast (norm_nonneg _)]; congr 1; push_cast; ring
  have bd : (2*b)*(2*N*‖x-y‖^α)≤ε^2*‖x-y‖^α := by
    calc
      _ = (4*b*N)*‖x-y‖^α := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith only [small,hb.le]) (Real.rpow_nonneg (norm_nonneg _) _)
  change d≤_
  apply le_of_sq_le_sq _ (mul_nonneg hε.le pos)
  rw [mul_pow,pow,pow_two d]
  exact sq.trans bd

/-- The physical vorticity is the determinant-one pushforward. Uniform
continuity in time follows by comparing at the same label; the Biot–Savart
estimate then gives strong continuity of the velocity in C¹,α/2 and L². -/
theorem picard_eulerian_velocity {α S H : ℝ} (hp : 0<α) (hu : α<1) (ω : Space → Space)
    (hc : Continuous ω) (supp : tsupport ω ⊆ closedBall 0 S)
    (size : ∀ x, ‖ω x‖≤H) (hold : ∀ x y, ‖ω x-ω y‖ ≤ H*‖x-y‖^α)
    (div : ∀ ψ : Space → ℝ, ContDiff ℝ 1 ψ → (∫ y, fderiv ℝ ψ y (ω y)) = 0)
    {I : Set ℝ} (f : ℝ → holderDisplacement α) (cont : ContinuousOn f I)
    (small : ∀ t∈I, ‖f t‖≤1/8)
    (det : ∀ t∈I, ∀ x, LinearMap.det (fderiv ℝ (picardTrialMap (f t)) x).toLinearMap=1) :
    ∃ u : Space → ℝ → Space, ContinuousVelocityOn (α/2) I u ∧ ∀ t∈I,
      IsHolderVelocity α (u · t) ∧ MemLp (u · t) 2 volume ∧
      (∀ x, (fderiv ℝ (u · t) x).trace ℝ Space=0) ∧
      (∀ a, velocityCurl (u · t) (picardTrialMap (f t) a)=fderiv ℝ (picardTrialMap (f t)) a (ω a)) ∧
      (∀ a, u (picardTrialMap (f t) a) t=picardMaterialVelocity ω (f t) a) := by
  classical
  have hH := (norm_nonneg _).trans (size 0)
  obtain ⟨N,hN,source⟩ := picard_trial_vorticity_bounds (S := S) hp hH
  have chooseSource t (ht : t∈I) := source ω hc supp size hold (f t) (small t ht)
  let Ω := fun t => if ht : t∈I then (chooseSource t ht).choose else 0
  have info t (ht : t∈I) := (chooseSource t ht).choose_spec
  have eqΩ t (ht : t∈I) : Ω t=(chooseSource t ht).choose := dif_pos ht
  have hh t (ht : t∈I) : ∀ x y, ‖Ω t x-Ω t y‖≤N*‖x-y‖^α := eqΩ t ht ▸ (info t ht).2.2.2.1
  have transport t (ht : t∈I) a : Ω t (picardTrialMap (f t) a)=fderiv ℝ (picardTrialMap (f t)) a (ω a) := by
    rw [eqΩ t ht,(info t ht).2.2.2.2,picardVorticityMatrix,←picard_trial_gradient,det t ht,inv_one,one_smul]
  have sup t (ht : t∈I) (b : ℝ) (hb : 0<b) :
      ∀ᶠ s in 𝓝[I] t, ∀ x, ‖Ω s x-Ω t x‖≤b := by
    let d := fun s => ‖f s-f t‖
    have lim : Tendsto d (𝓝[I] t) (𝓝 0) := tendsto_iff_norm_sub_tendsto_zero.mp (cont t ht)
    have err : Tendsto (fun s => H*d s+N*(d s)^α) (𝓝[I] t) (𝓝 0) := by
      simpa [Real.zero_rpow hp.ne'] using (lim.const_mul H).add ((lim.rpow_const (Or.inr hp.le)).const_mul N)
    filter_upwards [self_mem_nhdsWithin,err.eventually_lt_const hb] with s hs eb
    intro x
    obtain ⟨A,_,right,_,_⟩ := picard_trial_inverse (f s) (small s hs)
    let a := A x
    have xa : picardTrialMap (f s) a=x := right x
    have loc : ‖picardTrialMap (f s) a-picardTrialMap (f t) a‖≤d s := by
      change ‖(a+_)-(a+_)‖≤_
      rw [add_sub_add_left_eq_sub]
      exact ((holderDisplacement.bounds (f s-f t)).1 a).1
    have der : ‖fderiv ℝ (picardTrialMap (f s)) a-fderiv ℝ (picardTrialMap (f t)) a‖≤d s := by
      simp only [picard_trial_gradient,add_sub_add_left_eq_sub,holderDisplacement.derivative]
      simpa only [holderDisplacement.derivative] using ((holderDisplacement.bounds (f s-f t)).1 a).2
    have same : ‖Ω s (picardTrialMap (f s) a)-Ω t (picardTrialMap (f t) a)‖≤H*d s := by
      rw [transport s hs,transport t ht,←ContinuousLinearMap.sub_apply]
      exact ((ContinuousLinearMap.le_opNorm ..).trans (mul_le_mul der (size a) (norm_nonneg _) (norm_nonneg _))).trans_eq (mul_comm ..)
    have reversed : ‖picardTrialMap (f t) a-picardTrialMap (f s) a‖≤d s := (norm_sub_rev ..).le.trans loc
    have other : ‖Ω t (picardTrialMap (f t) a)-Ω t (picardTrialMap (f s) a)‖≤N*(d s)^α := (hh t ht (picardTrialMap (f t) a) (picardTrialMap (f s) a)).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) reversed hp.le) hN)
    rw [←xa]
    exact (norm_sub_le_norm_sub_add_norm_sub ..).trans ((add_le_add same other).trans eb.le)
  have less t (ht : t∈I) : ∃ H' : ℝ, 0≤H' ∧ ∀ x y, ‖Ω t x-Ω t y‖≤H'*‖x-y‖^(α/2) := by
    refine ⟨2*N,by positivity,fun x y => ?_⟩
    by_cases xy : x=y
    · subst y; simp [Real.zero_rpow (half_pos hp).ne']
    by_cases h : ‖x-y‖≤1
    · exact (hh t ht x y).trans (mul_le_mul (by linarith) (Real.rpow_le_rpow_of_exponent_ge
        (norm_pos_iff.mpr (sub_ne_zero.mpr xy)) h (by linarith : α/2≤α)) (Real.rpow_nonneg (norm_nonneg _) _) (by positivity))
    · have large := Real.one_le_rpow (le_of_not_ge h) (half_pos hp).le
      have sz : ∀ x, ‖Ω t x‖≤N := eqΩ t ht ▸ (info t ht).2.2.1
      exact (norm_sub_le ..).trans ((add_le_add (sz x) (sz y)).trans (by nlinarith))
  let u := fun x t => (4*Real.pi)⁻¹ • ∫ y, biotIntegrand (Ω t) x y
  refine ⟨u,biotSavart_continuousVelocityOn (half_pos hp) (by linarith) (fun t ht => eqΩ t ht ▸ (info t ht).1)
    (fun t ht => eqΩ t ht ▸ (info t ht).2.1) less
    (fun t ht _ he => holder_half_continuity hN hh sup ht he),fun t ht => ?_⟩
  obtain ⟨K,_,reconstruct⟩ := picard_trial_reconstruction (S := S) hp hu hH
  obtain ⟨v,reg,v2,sz,dv,divv,cv,material⟩ := reconstruct ω hc supp size hold div (f t) (small t ht)
  obtain ⟨A,left,right,_,_⟩ := picard_trial_inverse (f t) (small t ht)
  have bij := Function.bijective_iff_has_inverse.mpr ⟨A,left,right⟩
  have positive a : 0<LinearMap.det (ContinuousLinearMap.id ℝ Space+fderiv ℝ (f t).val.1 a).toLinearMap := by
    rw [←picard_trial_gradient,det t ht]; norm_num
  have material' (a) : picardMaterialVelocity ω (f t) a=u (picardTrialMap (f t) a) t :=
    congrArg ((4*Real.pi)⁻¹ • ·) (picard_material_integral_eq_eulerian ((holderDisplacement.regular (f t)).differentiable one_ne_zero)
      bij positive (fun b => eqΩ t ht ▸ (info t ht).2.2.2.2 b) a)
  have eq : (u · t)=v := funext (fun x => by
    have e := (material' (A x)).symm.trans (congrFun material (A x))
    simpa only [right x,comp_apply] using e)
  refine ⟨eq ▸ ⟨reg,K,(norm_nonneg _).trans (sz 0).1,fun x => ⟨(sz x).1,(sz x).2.1⟩,fun x y => (dv x y).1⟩,
    eq ▸ v2,eq ▸ divv,?_,fun a => (material' a).symm⟩
  intro a
  rw [eq,cv,picardVorticityMatrix,←picard_trial_gradient,det t ht,inv_one,one_smul]

end
end EulerBlowup
