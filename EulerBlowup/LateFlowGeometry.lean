import EulerBlowup.EarlyFlowGeometry
import EulerBlowup.RingVelocityMass
import EulerBlowup.LateRadiusScales

/-! Late particle bounds on the closed active ring, and the improved geometry
on the whole trial interval. -/
namespace EulerBlowup

open Set MeasureTheory Real Filter
open scoped Topology

noncomputable section

local notation "Plane" => ℝ × ℝ
local notation "Upper" => SProd.sprod (Ioi (0:ℝ)) (Ioi (0:ℝ))

/-- Compare a derivative with a clock derivative and a constant on a closed interval. -/
private theorem late_clock_comparison {l r c e : ℝ} {f df Q dQ : ℝ → ℝ}
    (hlr : l ≤ r) (hf : ContinuousOn f (Icc l r)) (hQ : ContinuousOn Q (Icc l r))
    (hf' : ∀ t∈Ioo l r, HasDerivAt f (df t) t)
    (hQ' : ∀ t∈Ioo l r, HasDerivAt Q (dQ t) t)
    (hbound : ∀ t∈Ioo l r, df t ≤ c*dQ t + e) :
    f r - f l ≤ c*(Q r - Q l) + e*(r-l) := by
  let g := fun t => f t - c*Q t
  have hg : ContinuousOn g (Icc l r) := hf.sub (continuousOn_const.mul hQ)
  have hgd (t) (ht : t∈Ioo l r) : HasDerivAt g (df t-c*dQ t) t :=
    (hf' t ht).sub ((hQ' t ht).const_mul c)
  have hg' : DifferentiableOn ℝ g (interior (Icc l r)) := by
    rw [interior_Icc]
    exact fun t ht => (hgd t ht).differentiableAt.differentiableWithinAt
  have H := (convex_Icc l r).image_sub_le_mul_sub_of_deriv_le hg hg'
    (C := e) (by
      rw [interior_Icc]
      intro t ht
      rw [(hgd t ht).deriv]
      linarith only [hbound t ht])
    l (left_mem_Icc.mpr hlr) r (right_mem_Icc.mpr hlr) hlr
  dsimp only [g] at H
  linarith only [H]

private theorem radius_le_sum {x : Plane} (hr : 0≤x.1) (hz : 0≤x.2) :
    meridionalRadius x ≤ x.1+x.2 := by
  apply (sq_le_sq₀ (show 0≤meridionalRadius x from norm_nonneg _) (add_nonneg hr hz)).mp
  rw [meridionalRadius_sq]
  nlinarith only [mul_nonneg hr hz]

private theorem axial_le_radius (x : Plane) : x.2 ≤ meridionalRadius x := by
  rw [meridionalRadius_eq_norm_embedding, ←show meridionalEmbedding x 2=x.2 by simp [meridionalEmbedding_coords]]
  exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (meridionalEmbedding x) (2:Fin 3))

/-- The radial and axial components of the active ring satisfy the strict
support bounds on the entire closed trial interval. -/
theorem euler_active_flow_geometry {α b : ℝ} (χ : RingCutoff) (hp : 0<α) (hα : α<1/3)
    (n : ℕ) {I : Set ℝ} {u₀ : Space → Space} {u : Space → ℝ → Space} {p : Space → ℝ → ℝ}
    {φ : Plane → ℝ → Plane} {q : ℝ → ℝ → ℝ → ℝ}
    (he : ClassicalEulerOn α I u₀ u p) (hn : NoSwirlOn I u) (hf : IsMeridionalFlowOn I u φ)
    (hI : Icc 0 b ⊆ I)
    (hrep : ∀ s∈Icc 0 b, (u · s) = fun x => (4*π)⁻¹ • ∫ y, biotIntegrand (azimuthalVorticity (q s)) x y)
    (hq : ∀ s∈Icc 0 b, Measurable (Function.uncurry (q s)) ∧ Continuous (azimuthalVorticity (q s)) ∧
      HasCompactSupport (azimuthalVorticity (q s)) ∧ ∀ r z, q s r (-z) = -q s r z)
    (ht : ∀ s∈Icc 0 b, ∀ Y∈Upper, q s (φ Y s).1 (φ Y s).2=(φ Y s).1/Y.1*initialVorticity α χ Y.1 Y.2)
    (hclock : ∀ s∈Icc 0 b, -log (ringClock (labelStrain (ringMeasure α χ) φ) (n+1) s)≤lambda α*((2:ℝ)^(n+1)-1)+1)
    (hfine : ∀ s∈Icc 0 b, ∀ k>n+1, ∀ Y∈upperRing α χ k, (φ Y s).1≤5*supportClockFloor α k*initialZ α k)
    (hsource : ∀ s∈Icc 0 b, let J := ringClock (labelStrain (ringMeasure α χ) φ) (n+1) s
      let ρ := stageInteriorRadius α n J
      let K := 5*(4000*sqrt (lambda α*((2:ℝ)^(n+2)-1)))*(initialR α n^(α-1)*supportClockFloor α n*initialZ α (n+1))
      ∀ y∈reflectedCylindricalRing (coarseInteriorImage α χ (φ · s) n ρ), ‖y‖<ρ ∧ ‖azimuthalVorticity (q s) y‖*ρ ≤ K*cylindricalRadius y)
    (hrad : ∀ s∈Icc 0 b, ∀ Y∈upperRing α χ (n+1),
      meridionalRadius (φ Y s)≤5*max ((ringClock (labelStrain (ringMeasure α χ) φ) (n+1) s)^2)
        (supportClockFloor α (n+1))*initialZ α (n+1))
    (hcap : b≤2*((10:ℝ)^22*lambda α)^8) :
    let J := ringClock (labelStrain (ringMeasure α χ) φ) (n+1)
    let R := initialR α (n+1)
    let Z := initialZ α (n+1)
    let F := supportClockFloor α (n+1)
    let d := (1-3*beta α)*(lambda α*((2:ℝ)^(n+1)-1))
    ∀ s∈Icc 0 b, ∀ Y∈upperRing α χ (n+1),
      J s^2*(φ Y s).1 < 3*R ∧
      (φ Y s).1 < exp (-40)*F*Z ∧
      meridionalRadius (φ Y s) < 3*max (J s^2) F*Z ∧
      (d < -log (J s) → (φ Y s).2 < 2.02*F*Z) ∧
      (-log (J s) ≤ d → (1/2)*J s^2*Z < (φ Y s).2) := by
  let K := Icc (0:ℝ) b
  let A := upperRing α χ (n+1)
  let R := initialR α (n+1)
  let Z := initialZ α (n+1)
  let F := supportClockFloor α (n+1)
  let L := lambda α*((2:ℝ)^(n+2)-1)
  let E := lambda α*((2:ℝ)^(n+1)-1)
  let d := (1-3*beta α)*E
  let C := 4000*sqrt L
  let a := 16200/C^2
  let T := 2*((10:ℝ)^22*lambda α)^8
  let W := labelStrain (ringMeasure α χ) φ
  let S := fun t => ∑ i ∈ Finset.range (n+1), W i t
  let J := ringClock W (n+1)
  let Q := fun t => -log (J t)
  let dQ := fun t => -S t/2
  let X := fun y t => meridionalEmbedding (φ y t)
  let U := fun y t => u (X y t) t
  let N := fun y t => J t*(φ y t).1
  let dN := fun y t => J t*((U y t) 0+(S t/2)*(φ y t).1)
  let self := fun y t => transportedRingVelocity α χ (φ · t) (q t) (n+1) (X y t)
  have hR : 0<R := initialR_pos α hp hα _
  have hZ : 0<Z := initialZ_pos α _
  have hl := lambda_pos α hp hα
  have hβ₁ : beta α≤1 := by unfold beta; linarith
  have hl₁ : 1≤lambda α := by linarith [beta_mul_lambda_ge α hp hα,mul_le_of_le_one_left hl.le hβ₁]
  have hE : 0<E := mul_pos hl (sub_pos.mpr (one_lt_pow₀ (by norm_num) (by omega)))
  have hL : 0<L := mul_pos hl (sub_pos.mpr (one_lt_pow₀ (by norm_num) (by omega)))
  have hEL : E+1≤L := by
    have H := one_le_pow₀ (n:=n+1) (by norm_num : (1:ℝ)≤2)
    dsimp only [L,E]
    rw [show n+2=(n+1)+1 by omega, pow_succ (2:ℝ) (n+1)]
    nlinarith only [one_le_mul_of_one_le_of_one_le hl₁ H]
  have hd : 0≤d := mul_nonneg (by unfold beta; linarith) hE.le
  have hF : F = exp (-2*d) := by unfold F supportClockFloor; congr 1; dsimp [d,E]; ring
  have hF₂ : exp (-d)^2=F := by rw [hF,←exp_nat_mul]; push_cast; congr 1; ring
  have hF₀ : 0<F := by rw [hF]; positivity
  have hT : 0<T := by dsimp [T]; positivity
  have ha : 0≤a := by dsimp [a]; positivity
  have hcoef : a*L=0.0010125 := by
    dsimp only [a,C]
    rw [mul_pow,sq_sqrt hL.le]
    field_simp; norm_num
  have ha₂ : a≤2 := by
    have H := mul_le_mul_of_nonneg_left (show 1≤L by linarith only [hE,hEL]) ha
    linarith only [H,hcoef]
  have hj (t : ℝ) : 0<J t := ringClock_pos ..
  have hplane (t) (ht' : t∈K) (r : ℝ) : u (meridionalEmbedding (r,0)) t 2=0 := by
    change (u · t) _ 2=0
    rw [hrep t ht']
    exact biotSavart_equatorial_zero (hq t ht').2.1 (hq t ht').2.2.1 (hq t ht').2.2.2 r
  have geom (t) (h:t∈K) := meridionalFlow_image he hn hf h.1 ((Icc_subset_Icc_right h.2).trans hI)
    (fun t' h' => hplane t' (Icc_subset_Icc_right h.2 h'))
  have pos (t) (h:t∈K) (l) (Y) (hY:Y∈upperRing α χ l) := (geom t h).2.2.mapsTo ⟨hY.1,hY.2.1⟩
  have hφ := meridionalFlow_joint_continuous he hf hI
  have hw (i : ℕ) : ContinuousOn (W i) K := (labelStrain_continuousOn_interval χ hp hα i hφ
    (fun y hr hz t ht' => ((geom t ht').2.2.mapsTo ⟨hr,hz⟩).2)).2
  have hneg (t) (h:t∈K) (i) : W i t≤0 := by
    unfold W labelStrain
    exact neg_nonpos.mpr (integral_nonneg_of_ae ((ringMeasure_ae_mem_upperRing α χ i).mono (fun y hy => by
      have hz : 0<(φ y t).2 := (pos t h i y hy).2
      change 0≤axialKernel (φ y t).1 (φ y t).2
      unfold axialKernel
      positivity)))
  have hdQ₀ (t) (h:t∈K) : 0≤dQ t :=
    div_nonneg (neg_nonneg.mpr (Finset.sum_nonpos fun i _ => hneg t h i)) (by norm_num)
  have hjc : ContinuousOn J K := ringClock_continuousOn_slab (fun i _ => hw i)
  have hQc : ContinuousOn Q K := (hjc.log (fun t _ => (hj t).ne')).neg
  have hjd (t) (h:t∈Ioo 0 b) : HasDerivAt J (J t*(S t/2)) t :=
    ringClock_hasDerivAt (fun i _ => (hw i).mono Ico_subset_Icc_self) h
  have hQd (t) (h:t∈Ioo 0 b) : HasDerivAt Q (dQ t) t := by
    have H := ((hjd t h).log (hj t).ne').neg
    rw [mul_div_cancel_left₀ _ (hj t).ne'] at H
    simpa only [dQ,neg_div] using H
  have hmono (s t : ℝ) (hs : 0≤s) (hst : s≤t) (ht : t≤b) : J t≤J s :=
    ringClock_le_earlier hs hst (fun i _ => (hw i).mono (Icc_subset_Icc_right ht))
      (fun i _ x hx => hneg x ⟨hs.trans hx.1,hx.2.trans ht⟩ i)
  have hj₁ (t) (h : t∈K) : J t≤1 := by simpa [J] using hmono 0 t le_rfl h.1 h.2
  have hQ₀ : Q 0=0 := by simp [Q,J]
  have hφc (y : Plane) : ContinuousOn (φ y) K :=
    hφ.comp (continuous_const.prodMk continuous_id).continuousOn (fun t h => ⟨mem_univ y,h⟩)
  have hφd (t : ℝ) (h : t∈Ioo 0 b) (y : Plane) :
      HasDerivAt (φ y) ((U y t) 0,(U y t) 2) t := by
    have H := (hf.2.2 t (hI (Ioo_subset_Icc_self h)) y).mono hI
    simpa only [U,X,meridionalEmbedding_coords] using
      H.hasDerivAt (mem_of_superset (Ioo_mem_nhds h.1 h.2) Ioo_subset_Icc_self)
  have hNd (y : Plane) (t : ℝ) (h : t∈Ioo 0 b) : HasDerivAt (N y) (dN y t) t := by
    convert (hjd t h).mul ((hφd t h y).fst) using 1
    dsimp [dN]
    ring
  have hψ (t : ℝ) (ht' : t∈K) (y : Plane) (hy : y∈A) :
      ‖self y t‖ ≤ 11*R^α*sqrt (Z*(φ y t).1)+11*R^(α+1/3)*Z^(2/3:ℝ) := by
    have G := geom t ht'
    exact transportedRingVelocity_radial_scale χ hp hα (n+1) (hq t ht').2.1
      (hq t ht').2.2.1 (hq t ht').2.2.2
      (fun y _ => (hf.2.1 t (hI ht')).differentiable one_ne_zero y) G.2.1.injOn
      (fun y hy => pos t ht' (n+1) y hy)
      (fun y _ => euler_meridional_volume he hn hf hI y ht')
      (fun y hy => ht t ht' y ⟨hy.1,hy.2.1⟩) (φ y t) (pos t ht' (n+1) y hy).1.le
  have hsm := flow_error_small_exp
  have hsm' : exp (-110:ℝ)<0.0001 := (exp_le_exp.mpr (by norm_num : (-110:ℝ)≤ -103)).trans_lt hsm
  have early := euler_early_flow_geometry χ hp hα n he hn hf hI hrep hq ht hclock hfine hsource hrad hcap
  change ∀ s∈K, ∀ y∈A, J s^2*(φ y s).1<3*R ∧ (φ y s).1<exp (-40)*F*Z ∧
    meridionalRadius (φ y s)<3*max (J s^2) F*Z ∧
    (d<Q s → (φ y s).2<2.02*F*Z) ∧ (Q s≤d → (1/2)*J s^2*Z<(φ y s).2)
  intro s hs y hy
  by_cases hearly : Q s≤d
  · obtain ⟨hr,hzl,_,hnorm⟩ := early s hs hearly y hy
    have hr₁ : J s^2*(φ y s).1 ≤ N y s := by
      rw [pow_two, mul_assoc]
      exact mul_le_of_le_one_left (mul_nonneg (hj s).le (pos s hs (n+1) y hy).1.le) (hj₁ s hs)
    have hfixed := early_fixed_radius_lt hp hα n (hj s) hearly hr
    change (φ y s).1 < exp (-100)*F*Z at hfixed
    refine ⟨hr₁.trans_lt hr,hfixed.trans_le ?_,hnorm.trans_le ?_,fun H => (H.not_ge hearly).elim,fun _ => hzl⟩
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by norm_num)) hF₀.le) hZ.le
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_left ..) (by norm_num)) hZ.le
  have hslate : d<Q s := lt_of_not_ge hearly
  -- Choose a threshold time and use monotonicity of the clock thereafter.
  obtain ⟨l,hl',hQl⟩ := intermediate_value_Icc hs.1
    (hQc.mono (Icc_subset_Icc_right hs.2)) (show d∈Icc (Q 0) (Q s) from ⟨hQ₀.symm ▸ hd,hslate.le⟩)
  have hlK : l∈K := ⟨hl'.1,hl'.2.trans hs.2⟩
  have hlateK : Icc l s ⊆ K := fun _ ht' => ⟨hl'.1.trans ht'.1,ht'.2.trans hs.2⟩
  have hlateO : Ioo l s ⊆ Ioo 0 b := fun _ ht' => ⟨hl'.1.trans_lt ht'.1,ht'.2.trans_le hs.2⟩
  have hjl : J l=exp (-d) := by
    rw [←exp_log (hj l)]
    exact congrArg exp (by linarith only [show -log (J l)=d from hQl])
  have hlJ (t : ℝ) (ht' : t∈Icc l s) : J t≤exp (-d) :=
    (hmono l t hl'.1 ht'.1 (ht'.2.trans hs.2)).trans_eq hjl
  have hlJ₂ (t : ℝ) (ht' : t∈Icc l s) : J t^2≤F :=
    (pow_le_pow_left₀ (hj t).le (hlJ t ht') 2).trans_eq hF₂
  obtain ⟨hNr,_,hZl,_⟩ := early l hlK (le_of_eq hQl) y hy
  have hNc : ContinuousOn (N y) K := hjc.mul (hφc y).fst
  -- Apply the radial comparison at a maximizer of the normalized radius.
  obtain ⟨v,hv,hmax⟩ := isCompact_Icc.exists_isMaxOn
    ⟨l,left_mem_Icc.mpr hl'.2⟩ (hNc.mono hlateK)
  let M := N y v
  have hM : 0≤M := mul_nonneg (hj v).le (pos v (hlateK hv) (n+1) y hy).1.le
  let ε := exp (-103)/T
  let δ := (exp (-103)+exp (-110))/T
  let B := 11*exp (-d/2)*R^α*sqrt Z
  let D := 11*exp (-d)*R^(α+1/3)*Z^(2/3:ℝ)
  have hε (m : ℝ) (hm : 0≤m) : ε*m*T ≤ 0.0001*m := by
    have hεT : ε*T=exp (-103) := by dsimp [ε]; field_simp
    calc ε*m*T = (ε*T)*m := by ring
         _ ≤ _ := by rw [hεT]; exact mul_le_mul_of_nonneg_right hsm.le hm
  have hδ (m : ℝ) (hm : 0≤m) : δ*m*T ≤ 0.0002*m := by
    have hδT : δ*T=exp (-103)+exp (-110) := by dsimp [δ]; field_simp
    calc δ*m*T = (δ*T)*m := by ring
         _ ≤ _ := by rw [hδT]; exact mul_le_mul_of_nonneg_right (by linarith only [hsm,hsm']) hm
  have hB : 0≤B := by dsimp [B]; positivity
  have hD : 0≤D := by dsimp [D]; positivity
  have hNv (t : ℝ) (ht' : t∈Ioo l v) :
      dN y t ≤ (a*M)*dQ t + (ε*M+δ*R+D+B*sqrt M) := by
    have hlt : t∈Icc l s := ⟨ht'.1.le,ht'.2.le.trans hv.2⟩
    have hk := hlateK hlt
    have G := geom t hk
    have H := active_radial_flow_upper χ hp hα n ((hf.2.1 t (hI hk)).differentiable one_ne_zero)
      G.2.1 G.2.2.surjOn G.2.2.mapsTo (fun y => euler_meridional_volume he hn hf hI y hk)
      (ht t hk) (hq t hk).2.1 (hq t hk).2.2.1 (hq t hk).2.2.2 (hq t hk).1
      (J t) (hj t) (hj₁ t hk) (hclock t hk) (hfine t hk) (hsource t hk) y hy (hrad t hk y hy)
    dsimp only at H
    rw [←congrFun (hrep t hk) (X y t)] at H
    change dN y t ≤ a*dQ t*N y t+ε*(N y t+R)+(exp (-110)/T)*R+J t*‖self y t‖ at H
    have hm : N y t≤M := hmax hlt
    have hsqrt : J t*sqrt (Z*(φ y t).1) ≤ exp (-d/2)*sqrt Z*sqrt M := by
      have hsJ : sqrt (J t) ≤ exp (-d/2) :=
        (sqrt_le_sqrt (hlJ t hlt)).trans_eq (by rw [sqrt_eq_rpow,←exp_mul]; congr 1; ring)
      calc
        J t*sqrt (Z*(φ y t).1) = sqrt (J t)*sqrt Z*sqrt (N y t) := by
          simp only [N, sqrt_mul (hj t).le, sqrt_mul hZ.le]
          nlinarith only [congrArg (· * (sqrt Z*sqrt (φ y t).1)) (sq_sqrt (hj t).le)]
        _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right hsJ (sqrt_nonneg _)) (sqrt_le_sqrt hm)
          (sqrt_nonneg _) (by positivity)
    have Hself : J t*‖self y t‖ ≤ B*sqrt M+D := by
      have H₀ := mul_le_mul_of_nonneg_left (hψ t hk y hy) (hj t).le
      have H₁ := mul_le_mul_of_nonneg_left hsqrt (show 0≤11*R^α by positivity)
      have H₂ := mul_le_mul_of_nonneg_right (hlJ t hlt) (show 0≤11*R^(α+1/3)*Z^(2/3:ℝ) by positivity)
      dsimp only [B,D]
      nlinarith only [H₀,H₁,H₂]
    have H₁ := mul_le_mul_of_nonneg_left hm (mul_nonneg ha (hdQ₀ t hk))
    have H₂ := mul_le_mul_of_nonneg_left hm (show 0≤ε by positivity)
    have hδ' : δ = ε+exp (-110)/T := by dsimp [δ,ε]; ring
    rw [hδ']
    nlinarith only [H,Hself,H₁,H₂]
  have hsubc : Icc l v⊆K := fun _ ht' => hlateK ⟨ht'.1,ht'.2.trans hv.2⟩
  have hsubo : Ioo l v⊆Ioo 0 b := fun _ ht' => hlateO ⟨ht'.1,ht'.2.trans_le hv.2⟩
  have H := late_clock_comparison hv.1 (hNc.mono hsubc) (hQc.mono hsubc)
    (fun t ht' => hNd y t (hsubo ht')) (fun t ht' => hQd t (hsubo ht')) hNv
  change M-N y l ≤ _ at H
  have hclockv : a*(Q v-Q l) ≤ 0.0010125 := by
    rw [←hcoef]
    have h := (hclock v (hlateK hv)).trans hEL
    change Q v≤L at h
    exact mul_le_mul_of_nonneg_left (by rw [hQl]; linarith only [h,hd]) ha
  have htime : v-l≤T := by linarith only [hv.2,hs.2,hl'.1,hcap]
  have hcost := mul_le_mul_of_nonneg_left htime
    (show 0≤ε*M+δ*R+D+B*sqrt M from
      add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by positivity) hM)
        (mul_nonneg (by positivity) hR.le)) hD) (mul_nonneg hB (sqrt_nonneg _)))
  have hYoung : B*T*sqrt M ≤ M/2+(T*B)^2/2 := by
    nlinarith only [sq_nonneg (sqrt M-T*B), sq_sqrt hM]
  have hMbound : M ≤ 3*(4*R+T*D+(T*B)^2/2) := by
    nlinarith only [H,hNr,hM,hR,hD,hT,sq_nonneg (T*B),hcost,hε M hM,hδ R hR.le,
      mul_le_mul_of_nonneg_right hclockv hM,hYoung,mul_nonneg hT.le hD]
  have hjinv (t : ℝ) (ht' : t∈K) : (J t)⁻¹ ≤ exp (E+1) := by
    rw [←exp_log (inv_pos.mpr (hj t)),log_inv,exp_le_exp]
    exact hclock t ht'
  have hradlate (t : ℝ) (ht' : t∈Icc l s) : (φ y t).1 < exp (-40)*F*Z := by
    have hr' : (φ y t).1 ≤ exp (E+1)*(3*(4*R+T*D+(T*B)^2/2)) := by
      calc
        (φ y t).1 = (J t)⁻¹*N y t := by dsimp [N]; field_simp [(hj t).ne']
        _ ≤ _ := mul_le_mul (hjinv t (hlateK ht')) ((hmax ht').trans hMbound)
          (mul_nonneg (hj t).le (pos t (hlateK ht') (n+1) y hy).1.le) (exp_pos _).le
    apply hr'.trans_lt
    have H := late_radial_bracket_lt hp hα n hT.le (le_refl T)
    change exp (E+1)*(3*(4*R+11*T*exp (-d)*R^(α+1/3)*Z^(2/3:ℝ)+
      (11*T*exp (-d/2)*R^α*sqrt Z)^2/2)) < exp (-40)*(F*Z) at H
    convert H using 1 <;> dsimp only [D,B] <;> ring
  have hrs := hradlate s (right_mem_Icc.mpr hl'.2)
  have hweighted : J s^2*(φ y s).1 < 3*R := by
    calc
      J s^2*(φ y s).1 ≤ F*(φ y s).1 := mul_le_mul_of_nonneg_right
        (hlJ₂ s (right_mem_Icc.mpr hl'.2)) (pos s hs (n+1) y hy).1.le
      _ < F*(exp (-40)*F*Z) := mul_lt_mul_of_pos_left hrs hF₀
      _ ≤ 3*R := by
        have H := late_weighted_radius_le hp hα n
        change exp (-40)*F*(F*Z)≤3*R at H
        linarith only [show F*(exp (-40)*F*Z)=exp (-40)*F*(F*Z) by ring,H]
  let V := 11*R^α*sqrt (Z*(exp (-40)*F*Z))+11*R^(α+1/3)*Z^(2/3:ℝ)
  have hV : V*T < exp (-110)*F*Z := by
    rw [mul_comm V T]
    simpa only [V,mul_assoc] using late_self_velocity_lt hp hα n hT.le (le_refl T)
  -- The clock strain dominates its linear error in the equation for the
  -- unnormalized height. The trial cylinder bounds the remaining coefficient.
  have hVz (t : ℝ) (ht' : t∈Ioo l s) : (U y t) 2 ≤ (5*ε+δ)*F*Z+V := by
    have hlt := Ioo_subset_Icc_self ht'
    have hk := hlateK hlt
    have G := geom t hk
    have H := active_axial_flow_error χ hp hα n ((hf.2.1 t (hI hk)).differentiable one_ne_zero)
      G.2.1 G.2.2.surjOn G.2.2.mapsTo (fun y => euler_meridional_volume he hn hf hI y hk)
      (ht t hk) (hq t hk).2.1 (hq t hk).2.2.1 (hq t hk).2.2.2 (hq t hk).1
      (J t) (hj t) (hj₁ t hk) (hclock t hk) (hfine t hk) (hsource t hk) y hy (hrad t hk y hy)
    dsimp only at H
    rw [←congrFun (hrep t hk) (X y t)] at H
    let z := (φ y t).2
    change |(U y t) 2-(self y t) 2-S t*z|/(J t)^2 ≤ (a*dQ t+ε)*(z/(J t)^2)+δ*Z at H
    have Haz := (div_le_iff₀ (sq_pos_of_pos (hj t))).mp H
    have heq : ((a*dQ t+ε)*(z/(J t)^2)+δ*Z)*(J t)^2 =
        (a*dQ t+ε)*z+δ*Z*(J t)^2 := by field_simp [(hj t).ne']
    rw [heq] at Haz
    have hsign : (S t+a*dQ t)*z≤0 := by
      have hdq := hdQ₀ t hk
      have heq : S t+a*dQ t=(a-2)*dQ t := by dsimp only [dQ]; ring
      rw [heq]
      exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ha₂) hdq)
        (pos t hk (n+1) y hy).2.le
    have hz : z≤5*F*Z := by
      apply (axial_le_radius _).trans
      have Hrad : meridionalRadius (φ y t)≤5*max (J t^2) F*Z := hrad t hk y hy
      rwa [max_eq_right (hlJ₂ t hlt)] at Hrad
    have hvs : (self y t) 2≤V := by
      apply ((le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (self y t) (2:Fin 3))).trans
      apply (hψ t hk y hy).trans
      exact add_le_add (mul_le_mul_of_nonneg_left
        (sqrt_le_sqrt (mul_le_mul_of_nonneg_left (hradlate t hlt).le hZ.le))
        (show 0≤11*R^α by positivity)) le_rfl
    nlinarith only [(le_abs_self _).trans Haz,hsign,hvs,
      mul_le_mul_of_nonneg_left hz (show 0≤ε by positivity),
      mul_le_mul_of_nonneg_left (hlJ₂ t hlt) (show 0≤δ*Z by positivity)]
  have hz := late_clock_comparison (c:=0) hl'.2 ((hφc y).snd.mono hlateK) (hQc.mono hlateK)
    (fun t ht' => (hφd t (hlateO ht') y).snd) (fun t ht' => hQd t (hlateO ht'))
    (fun t ht' => by simpa only [zero_mul,zero_add] using hVz t ht')
  have hzstart : (φ y l).2<2.01*F*Z := by rw [←hF₂,←hjl]; exact hZl
  have htime' : s-l≤T := by linarith only [hs.2,hl'.1,hcap]
  have hca := mul_le_mul_of_nonneg_left htime' (show 0≤(5*ε+δ)*F*Z+V by positivity)
  have hzfinal : (φ y s).2<2.02*F*Z := by
    have H₁ := hε (F*Z) (mul_nonneg hF₀.le hZ.le)
    have H₂ := hδ (F*Z) (mul_nonneg hF₀.le hZ.le)
    nlinarith only [hz,hzstart,hca,H₁,H₂,hV,mul_lt_mul_of_pos_right hsm' (mul_pos hF₀ hZ),
      mul_pos hF₀ hZ]
  have hn : meridionalRadius (φ y s)<3*F*Z := by
    have hpos := pos s hs (n+1) y hy
    have hsum := radius_le_sum hpos.1.le hpos.2.le
    have hsmall : exp (-40:ℝ)<0.5 := by
      rw [exp_neg,inv_lt_comm₀ (exp_pos _) (by norm_num)]
      linarith [add_one_le_exp (40:ℝ)]
    nlinarith only [hsum,hrs,hzfinal,mul_lt_mul_of_pos_right hsmall (mul_pos hF₀ hZ),mul_pos hF₀ hZ]
  exact ⟨hweighted,hrs,by rwa [max_eq_right (hlJ₂ s (right_mem_Icc.mpr hl'.2))],
    fun _ => hzfinal,fun H => (hslate.not_ge H).elim⟩

end
end EulerBlowup
