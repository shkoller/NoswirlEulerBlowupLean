import EulerBlowup.CompactRingSeries

/-! The true hyperbolic comparison near the origin on a compact interval of Euler flow. -/
namespace EulerBlowup
open Set Filter Metric MeasureTheory
open scoped Topology
noncomputable section
local notation "Plane" => ℝ × ℝ

private theorem zero_of_deriv_bounded_by_self {b K : ℝ} {f g : ℝ → ℝ} (h0 : f 0 = 0)
    (hd : ∀ t ∈ Icc 0 b, HasDerivWithinAt f (g t) (Icc 0 b) t)
    (hbound : ∀ t ∈ Icc 0 b, ‖g t‖ ≤ K*‖f t‖) {t : ℝ} (ht : t ∈ Icc 0 b) : f t = 0 := by
  have h := norm_le_gronwallBound_of_norm_deriv_right_le (f := f) (f' := g) (K := K) (ε := 0) (δ := 0)
    (fun s hs => (hd s hs).continuousWithinAt)
    (fun s hs => (hd s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hs))
    (by simp [h0]) (fun s hs => by simpa using hbound s (Ico_subset_Icc_self hs)) t ht
  simpa [gronwallBound_ε0_δ0] using h

theorem meridionalFlow_axes {α b : ℝ} {I : Set ℝ} {u₀ : Space → Space}
    {u : Space → ℝ → Space} {p : Space → ℝ → ℝ} {φ : Plane → ℝ → Plane}
    (he : ClassicalEulerOn α I u₀ u p) (hn : NoSwirlOn I u) (hf : IsMeridionalFlowOn I u φ)
    (hI : Icc 0 b ⊆ I) (hplane : ∀ s ∈ Icc 0 b, ∀ r : ℝ, u (meridionalEmbedding (r,0)) s 2 = 0)
    {t : ℝ} (ht : t ∈ Icc 0 b) : (∀ z : ℝ, (φ (0,z) t).1 = 0) ∧ (∀ r : ℝ, (φ (r,0) t).2 = 0) := by
  obtain ⟨K,hK⟩ := projected_component_bounds he hn hI hplane
  let U := fun y s => u (meridionalEmbedding (φ y s)) s
  have hd (y : Plane) (s : ℝ) (hs : s ∈ Icc 0 b) :
      HasDerivWithinAt (φ y) (U y s 0,U y s 2) (Icc 0 b) s := by
    simpa [U,meridionalEmbedding_coords] using (hf.2.2 s (hI hs) y).mono hI
  constructor
  · intro z
    exact zero_of_deriv_bounded_by_self (f := fun s => (φ (0,z) s).1) (by simp [hf.1])
      (fun s hs => (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt s (hd _ s hs))
      (fun s hs => (hK s hs _).1) ht
  · intro r
    exact zero_of_deriv_bounded_by_self (f := fun s => (φ (r,0) s).2) (by simp [hf.1])
      (fun s hs => (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt s (hd _ s hs))
      (fun s hs => (hK s hs _).2) ht

/-- The differential at the origin has eigenvalues J⁻¹ and J² on the two
coordinate axes. This follows from the invariant axes and cylindrical volume. -/
theorem euler_origin_flow_differential {α b : ℝ} {I : Set ℝ} {u₀ : Space → Space}
    {u : Space → ℝ → Space} {p : Space → ℝ → ℝ} {φ : Plane → ℝ → Plane}
    (he : ClassicalEulerOn α I u₀ u p) (hn : NoSwirlOn I u) (hf : IsMeridionalFlowOn I u φ)
    (hI : Icc 0 b ⊆ I) (hplane : ∀ s ∈ Icc 0 b, ∀ r : ℝ, u (meridionalEmbedding (r,0)) s 2 = 0)
    {t : ℝ} (ht : t ∈ Icc 0 b) :
    let D := fderiv ℝ (φ · t) (0,0)
    D (1,0) = ((meridionalClock φ t)⁻¹,0) ∧ D (0,1) = (0,(meridionalClock φ t)^2) := by
  obtain ⟨haxis,hbase⟩ := meridionalFlow_axes he hn hf hI hplane ht
  let D := fderiv ℝ (φ · t) (0,0)
  let J := meridionalClock φ t
  have hder := ((hf.2.1 t (hI ht)).differentiable one_ne_zero (0,0)).hasFDerivAt
  have dr := hder.comp_hasDerivAt (f := fun r : ℝ => (r,(0:ℝ))) 0 ((hasDerivAt_id (0:ℝ)).prodMk (hasDerivAt_const (0:ℝ) (0:ℝ)))
  have dz := hder.comp_hasDerivAt (f := fun z : ℝ => ((0:ℝ),z)) 0 ((hasDerivAt_const (0:ℝ) (0:ℝ)).prodMk (hasDerivAt_id (0:ℝ)))
  have hr : HasDerivAt (fun r => (φ (r,0) t).1) (D (1,0)).1 0 :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 dr
  have hz : HasDerivAt (fun z => (φ (0,z) t).1) (D (0,1)).1 0 :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 dz
  have hzr : HasDerivAt (fun r => (φ (r,0) t).2) (D (1,0)).2 0 :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 dr
  rw [funext hbase] at hzr
  rw [funext haxis] at hz
  have hc : Continuous (fun r : ℝ => LinearMap.det (fderiv ℝ (φ · t) (r,0)).toLinearMap) :=
    ContinuousLinearMap.continuous_det.comp (((hf.2.1 t (hI ht)).continuous_fderiv one_ne_zero).comp
      (continuous_id.prodMk continuous_const))
  have hprod : (D (1,0)).1*J=1 := volume_on_axis hr (haxis 0) hc.continuousAt
    (fun r _ => euler_meridional_volume he hn hf hI (r,0) ht)
  have hrad : (D (1,0)).1 = J⁻¹ := by
    rw [← one_div,eq_div_iff (right_ne_zero_of_mul_eq_one hprod)]
    exact hprod
  have hh := hzr.unique (hasDerivAt_const (0:ℝ) (0:ℝ))
  have hh' := hz.unique (hasDerivAt_const (0:ℝ) (0:ℝ))
  have hdet : J = (D (1,0)).1*(D (0,1)).2 := by
    change LinearMap.det D.toLinearMap = _
    rw [meridional_det,hh',zero_mul,sub_zero]
  refine ⟨Prod.ext hrad hh,Prod.ext hh' ?_⟩
  calc
    _ = ((D (1,0)).1*J)*(D (0,1)).2 := by rw [hprod,one_mul]
    _ = ((D (1,0)).1*(D (0,1)).2)*J := by ring
    _ = _ := by rw [← hdet,pow_two]


/-- For every tolerance, one vortex ring index works simultaneously for every later
index, every label in its support, and every time in the compact classical interval. -/
theorem euler_fine_flow_comparison {α b : ℝ} (χ : RingCutoff) (hp : 0 < α) (hα : α < 1/3)
    {I : Set ℝ} {u₀ : Space → Space} {u : Space → ℝ → Space} {p : Space → ℝ → ℝ}
    {φ : Plane → ℝ → Plane} (he : ClassicalEulerOn α I u₀ u p) (hn : NoSwirlOn I u)
    (hf : IsMeridionalFlowOn I u φ) (hI : Icc 0 b ⊆ I)
    (hplane : ∀ s ∈ Icc 0 b, ∀ r : ℝ, u (meridionalEmbedding (r,0)) s 2 = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ t ∈ Icc 0 b, ∀ y ∈ upperRing α χ n,
      |(φ y t).1/y.1-(meridionalClock φ t)⁻¹| ≤ ε ∧ |(φ y t).2/y.2-(meridionalClock φ t)^2| ≤ ε := by
  let K := closedBall (0 : Plane) 1 ×ˢ Icc 0 b
  have hK : IsCompact K := (isCompact_closedBall _ _).prod isCompact_Icc
  have huc := hK.uniformContinuousOn_of_continuous (meridionalFlow_derivative_joint_continuous he hf hI |>.mono
    (prod_mono (subset_univ _) Subset.rfl))
  obtain ⟨δ,hδ,hmod⟩ := Metric.uniformContinuousOn_iff.mp huc ε hε
  let a := min 1 (δ/2)
  have ha : 0 < a := lt_min zero_lt_one (by positivity)
  have hzlim := (initialZ_tendsto_zero α hp hα).const_mul 2
  filter_upwards [hzlim.eventually_lt_const (by simpa using ha : 2*0 < a)] with n hn' t ht y hy
  have hr := (upperRing_radial_bounds hp hα hy).2
  have hz := (upperRing_axial_bounds hy).2
  have hr' : y.1 < a := hr.trans_le ((mul_le_mul_of_nonneg_left (initialR_le_initialZ α hp hα n) (by norm_num)).trans hn'.le)
  have hz' : y.2 < a := hz.trans hn'
  have hnorm : ‖y‖ < a := by
    simpa [Prod.norm_def,Real.norm_eq_abs,abs_of_pos hy.1,abs_of_pos hy.2.1] using (max_lt hr' hz')
  let D := fderiv ℝ (φ · t) (0,0)
  have hdiff (x : Plane) (hx : x ∈ ball (0:Plane) a) : ‖fderiv ℝ (φ · t) x-D‖ ≤ ε := by
    have hx' := mem_ball_zero_iff.mp hx
    have hx1 : x ∈ closedBall (0:Plane) 1 := mem_closedBall_zero_iff.mpr (hx'.le.trans (min_le_left ..))
    have h := hmod (x,t) ⟨hx1,ht⟩ ((0:Plane),t) ⟨mem_closedBall_self (by norm_num),ht⟩
      (by simpa [Prod.dist_eq,dist_zero_right] using hx'.trans_le ((min_le_right ..).trans (by linarith : δ/2 ≤ δ)))
    simpa only [dist_eq_norm] using h.le
  have hmean (v : Plane) (hv : ‖v‖ < a) :=
    (convex_ball (0:Plane) a).norm_image_sub_le_of_norm_hasFDerivWithin_le'
      (fun x _ => ((hf.2.1 t (hI ht)).differentiable one_ne_zero x).hasFDerivAt.hasFDerivWithinAt)
      hdiff (mem_ball_zero_iff.mpr hv) (mem_ball_zero_iff.mpr hnorm)
  obtain ⟨haxis,hbase⟩ := meridionalFlow_axes he hn hf hI hplane ht
  obtain ⟨dr,dz⟩ := euler_origin_flow_differential he hn hf hI hplane ht
  change D (1,0) = _ at dr
  change D (0,1) = _ at dz
  have rad := hmean (0,y.2) (by simpa [Prod.norm_def,Real.norm_eq_abs,abs_of_pos hy.2.1] using And.intro ha hz')
  have ax := hmean (y.1,0) (by simpa [Prod.norm_def,Real.norm_eq_abs,abs_of_pos hy.1] using And.intro hr' ha)
  have ry : y-(0,y.2) = y.1 • ((1,0):Plane) := by ext <;> simp
  have zy : y-(y.1,0) = y.2 • ((0,1):Plane) := by ext <;> simp
  rw [ry,map_smul,dr] at rad
  rw [zy,map_smul,dz] at ax
  have r1 := (norm_fst_le _).trans rad
  have z2 := (norm_snd_le _).trans ax
  simp only [Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,haxis,hbase,sub_zero,
    norm_smul,Prod.norm_def,Real.norm_eq_abs,abs_one,abs_zero,max_eq_left (by norm_num : (0:ℝ) ≤ 1),max_eq_right (by norm_num : (0:ℝ) ≤ 1),mul_one,
    abs_of_pos hy.1,abs_of_pos hy.2.1] at r1 z2
  constructor
  · rw [div_sub' hy.1.ne',abs_div,abs_of_pos hy.1,div_le_iff₀ hy.1]
    exact r1
  · rw [div_sub' hy.2.1.ne',abs_div,abs_of_pos hy.2.1,div_le_iff₀ hy.2.1]
    exact z2

/-- On each compact classical slab both coordinates, divided by the hyperbolic
comparison associated with the indexed clock, converge to one on the fine rings. -/
theorem euler_fine_indexed_flow_comparison {α b : ℝ} (χ : RingCutoff) (hp : 0 < α) (hα : α < 1/3)
    {I : Set ℝ} {u₀ : Space → Space} {u : Space → ℝ → Space} {p : Space → ℝ → ℝ}
    {φ : Plane → ℝ → Plane} {q : ℝ → ℝ → ℝ → ℝ}
    (he : ClassicalEulerOn α I u₀ u p) (hn : NoSwirlOn I u) (hf : IsMeridionalFlowOn I u φ)
    (hI : Icc 0 b ⊆ I)
    (hrep : ∀ s ∈ Icc 0 b, (u · s) = fun x => (4*Real.pi)⁻¹ • ∫ y, biotIntegrand (azimuthalVorticity (q s)) x y)
    (hq : ∀ s ∈ Icc 0 b, Measurable (Function.uncurry (q s)) ∧ Continuous (azimuthalVorticity (q s)) ∧
      HasCompactSupport (azimuthalVorticity (q s)) ∧ (∀ r z, q s r (-z) = -q s r z) ∧
      ∃ H : ℝ, 0 ≤ H ∧ ∀ x y, ‖azimuthalVorticity (q s) x-azimuthalVorticity (q s) y‖ ≤ H*‖x-y‖^α)
    (ht : ∀ s ∈ Icc 0 b, ∀ y ∈ Ioi (0:ℝ) ×ˢ Ioi (0:ℝ), q s (φ y s).1 (φ y s).2 =
      (φ y s).1/y.1 * initialVorticity α χ y.1 y.2) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ t ∈ Icc 0 b, ∀ y ∈ upperRing α χ n,
      let J := ringClock (labelStrain (ringMeasure α χ) φ) n t
      |J*((φ y t).1/y.1)-1| < ε ∧ |((φ y t).2/y.2)/J^2-1| < ε := by
  let J := meridionalClock φ
  let K := Icc 0 b ×ˢ closedBall (0 : ℝ × ℝ × ℝ) 1
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_closedBall _ _)
  have plane (s : ℝ) (hs : s ∈ Icc 0 b) (r : ℝ) : u (meridionalEmbedding (r,0)) s 2 = 0 := by
    change (u · s) _ 2 = 0
    rw [hrep s hs]
    exact biotSavart_equatorial_zero (hq s hs).2.1 (hq s hs).2.2.1 (hq s hs).2.2.2.1 r
  have hj (s : ℝ) (hs : s ∈ Icc 0 b) : 0 < J s := by
    have sub : Icc 0 s ⊆ Icc 0 b := Icc_subset_Icc_right hs.2
    change 0 < meridionalClock φ s
    rw [eulerClock_eq_exp_axial_strain he hn hf hs.1 (sub.trans hI) (meridionalFlow_joint_continuous he hf (sub.trans hI))
      (meridionalFlow_derivative_joint_continuous he hf (sub.trans hI)) (fun v hv =>
        Prod.ext ((meridionalFlow_axes he hn hf hI plane (sub hv)).1 0) ((meridionalFlow_axes he hn hf hI plane (sub hv)).2 0))]
    exact Real.exp_pos _
  have hjc : ContinuousOn J (Icc 0 b) := ContinuousLinearMap.continuous_det.comp_continuousOn
    ((meridionalFlow_derivative_joint_continuous he hf hI).comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ h => ⟨mem_univ _,h⟩))
  let F := fun (p : ℝ × ℝ × ℝ × ℝ) => (Real.exp p.2.1*(1+J p.1*p.2.2.1),
    Real.exp (-2*p.2.1)*(1+p.2.2.2/(J p.1)^2))
  have htJ := hjc.comp (continuous_fst.continuousOn (s := K)) (fun _ h => h.1)
  have hG : ContinuousOn F K := by
    dsimp [F]
    apply ContinuousOn.prodMk
    · exact (Real.continuous_exp.comp (continuous_fst.comp continuous_snd)).continuousOn.mul
        (continuousOn_const.add (htJ.mul (continuous_fst.comp (continuous_snd.comp continuous_snd)).continuousOn))
    · apply ContinuousOn.mul (by fun_prop)
      apply continuousOn_const.add
      exact (continuous_snd.comp (continuous_snd.comp continuous_snd)).continuousOn.div (htJ.pow 2)
        (fun p hp => pow_ne_zero _ (hj _ hp.1).ne')
  obtain ⟨δ,hδ,hmod⟩ := Metric.uniformContinuousOn_iff.mp (hK.uniformContinuousOn_of_continuous hG) ε hε
  let a := min 1 (δ/2)
  have ha : 0 < a := lt_min zero_lt_one (by positivity)
  have hlog := Metric.tendstoUniformlyOn_iff.mp (euler_log_ringClock_ratio_uniform χ hp hα he hn hf hI hrep hq ht) a ha
  filter_upwards [hlog,euler_fine_flow_comparison χ hp hα he hn hf hI plane ha] with n hN hP t ht' y hy
  let R := ringClock (labelStrain (ringMeasure α χ) φ) n t
  let e := Real.log (R/J t)
  let err : ℝ × ℝ × ℝ := (e,(φ y t).1/y.1-(J t)⁻¹,(φ y t).2/y.2-(J t)^2)
  have hE : ‖err‖ ≤ a := by
    have h₁ : |e| ≤ a := by simpa only [Real.dist_eq,zero_sub,abs_neg] using (hN t ht').le
    exact (by simpa only [err,Prod.norm_def,Real.norm_eq_abs,max_le_iff] using And.intro h₁ (hP t ht' y hy) : ‖err‖ ≤ a)
  have h := hmod (t,err) ⟨ht',mem_closedBall_zero_iff.mpr (hE.trans (min_le_left ..))⟩ (t,0)
    ⟨ht',mem_closedBall_self (by norm_num)⟩ (by
      simpa [Prod.dist_eq,dist_zero_right] using hE.trans_lt (lt_of_le_of_lt (min_le_right ..) (by linarith : δ/2 < δ)))
  have hRt : 0 < R := ringClock_pos ..
  have hexp : Real.exp e = R/J t := Real.exp_log (div_pos hRt (hj _ ht'))
  have hexp' : Real.exp (-2*e) = (J t)^2/R^2 := by
    rw [show -2*e = -(e+e) by ring,Real.exp_neg,Real.exp_add,hexp]
    field_simp
  have v0 : F (t,0) = (1,1) := by simp [F]
  have v1 : F (t,err) = (R*((φ y t).1/y.1),((φ y t).2/y.2)/R^2) := by
    ext <;> dsimp only [F,err]
    · rw [hexp]; field_simp [(hj _ ht').ne',hy.1.ne']; ring
    · rw [hexp']; field_simp [(hj _ ht').ne',hRt.ne',hy.2.1.ne']; ring
  rw [v0,v1,Prod.dist_eq,max_lt_iff,Real.dist_eq,Real.dist_eq] at h
  exact h


end
end EulerBlowup
