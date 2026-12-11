import EulerBlowup.IntegratedFlowBounds
import EulerBlowup.TransportedEulerRegularity
import EulerBlowup.TransportedSupportVolume
import EulerBlowup.LogarithmicContinuation

/-! The finite-endpoint Hölder and energy estimate for the actual Euler solution. -/
namespace EulerBlowup
open Set Filter Metric MeasureTheory Real
open scoped Topology
noncomputable section
local notation "Plane" => ℝ × ℝ

private theorem integral_sup_le_bkm {α t T : ℝ} {u₀ : Space → Space}
    {u : Space → ℝ → Space} {p : Space → ℝ → ℝ}
    (he : ClassicalEulerOn α (Ico 0 T) u₀ u p) (ht:t∈Ico 0 T)
    (hfin : (∫⁻ s in Ico 0 T, eLpNorm (velocityCurl (u · s)) ⊤ volume) ≠ ⊤) :
    (∫ s in (0:ℝ)..t, vorticitySup u s) ≤
      (∫⁻ s in Ico 0 T, eLpNorm (velocityCurl (u · s)) ⊤ volume).toReal := by
  have sub : Icc 0 t ⊆ Ico 0 T := fun _ h => ⟨h.1,h.2.trans_lt ht.2⟩
  have sub' : Ioc 0 t ⊆ Ico 0 T := fun _ h => sub ⟨h.1.le,h.2⟩
  have hi := ((he.vorticitySup_continuousOn.mono sub).intervalIntegrable_of_Icc (μ:=volume) ht.1).1
  rw [intervalIntegral.integral_of_le ht.1,←ENNReal.ofReal_le_iff_le_toReal hfin]
  have eq := ofReal_integral_eq_lintegral_ofReal hi ((ae_restrict_mem (μ:=volume) measurableSet_Ioc).mono
    fun s hs => (norm_nonneg _).trans (vorticitySup_bound (he.space_regular s (sub' hs)).1 0))
  rw [eq]
  refine le_trans ?_ (lintegral_mono_set sub')
  exact (setLIntegral_congr_fun measurableSet_Ioc (fun s hs => (eLpNorm_curl_eq_ofReal_sup (he.space_regular s (sub' hs)).1).symm)).le

/-- If the physical BKM integral is finite, one constant bounds the full
velocity and its derivative Hölder seminorm and L² norm up to the endpoint.
It depends on T, the BKM integral, and the prescribed datum. -/
theorem physical_continuation_on_ball {α T : ℝ} (χ : RingCutoff)
    (hp : 0<α) (hα : α<1/3)
    {u : Space → ℝ → Space} {p : Space → ℝ → ℝ} {φ : Plane → ℝ → Plane}
    (he : ClassicalEulerOn α (Ico 0 T) (initialVelocity α χ) u p) (hn : NoSwirlOn (Ico 0 T) u)
    (hf : IsMeridionalFlowOn (Ico 0 T) u φ)
    (hz : ∀ t∈Ico 0 T, ∀ x, u (reflectAxial x) t=reflectAxial (u x t))
    (hP : ∀ b∈Ico 0 T, ContinuousOn (fun q : Space × ℝ => gradient (p · q.2) q.1) (univ ×ˢ Icc 0 b))
    (hfin : (∫⁻ s in Ico 0 T, eLpNorm (velocityCurl (u · s)) ⊤ volume) ≠ ⊤) :
    ∃ K S : ℝ, 0<K ∧ 0<S ∧ ∀ t∈Ico 0 T,
      tsupport (velocityCurl (u · t)) ⊆ closedBall 0 S ∧
      eLpNorm (u · t) 2 volume ≤ ENNReal.ofReal K ∧
      (∀ x, ‖u x t‖≤K ∧ ‖fderiv ℝ (u · t) x‖≤K) ∧
      ∀ x y, ‖fderiv ℝ (u · t) x-fderiv ℝ (u · t) y‖≤K*‖x-y‖^α := by
  let I := Ico 0 T
  let κ := meridionalStretchRate u
  let F := fun t => ∫ s in (0:ℝ)..t, κ s
  let c := fun t => exp (F t)
  let A := inverseLabelFlow φ
  let W := fun t => transportedDatumVorticity α χ (A · t)
  let M := vorticitySup u
  let B := 11+12*χ.derivSup
  have hB : 0≤B := by dsimp only [B]; linarith [χ.derivSup_nonneg]
  have slab t (ht:t∈I) : Icc 0 t ⊆ I := fun _ h => ⟨h.1,h.2.trans_lt ht.2⟩
  have plane t (ht:t∈I) (r:ℝ) : u (meridionalEmbedding (r,0)) t 2=0 := by
    have eq := congrArg (fun v:Space => v 2) (hz t ht (meridionalEmbedding (r,0)))
    have h : u (meridionalEmbedding (r,0)) t 2 = -u (meridionalEmbedding (r,0)) t 2 := by
      simpa [meridionalEmbedding_coords,reflectAxial] using eq
    linarith
  have inv t (ht:t∈I) : 1≤c t ∧ MeridionalInverseBounds (c t) (A · t) := by
    obtain ⟨h,H⟩ := meridionalFlow_inverseBounds_gradientSup he hp hn hf (slab t ht)
      (fun s hs => plane s (slab t ht hs)) (right_mem_Icc.mpr ht.1)
    exact ⟨h,H t (right_mem_Icc.mpr ht.1)⟩
  let q := fun t r z => meridionalCurl (u · t) (r,z)
  have vel t (ht:t∈I) := (he.space_regular t ht).1
  have curl t (ht:t∈I) : velocityCurl (u · t) = azimuthalVorticity (q t) :=
    noSwirl_velocityCurl hn ht ((vel t ht).1.differentiable one_ne_zero)
  have eqW t (ht:t∈I) : azimuthalVorticity (q t)=W t := (curl t ht).symm.trans
    (physical_curl_eq_transportedDatum χ hp hα hp (exp_pos _) he hn hf (slab t ht) (hP t ht)
      (right_mem_Icc.mpr ht.1) (inv t ht).2)
  have sp t (ht:t∈I) : tsupport (W t) ⊆ closedBall 0 (4*c t) :=
    transportedDatumVorticity_tsupport_subset χ hp hα (exp_pos _) (inv t ht).2
  have compact t (ht:t∈I) : HasCompactSupport (azimuthalVorticity (q t)) := by
    rw [eqW t ht]
    exact HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _) ((subset_tsupport _).trans (sp t ht))
  have rep := he.biotSavart_representation hp (by linarith : α<1) curl compact
  have mh t (ht:t∈I) : 0≤M t := (norm_nonneg _).trans (vorticitySup_bound (vel t ht) 0)
  obtain ⟨C,hC,logbound⟩ := transportedVorticity_logarithmic_gradient χ hp hα
  let D := (‖meridionalProjection‖*‖meridionalEmbedding‖)*C
  have hD : 0≤D := by dsimp only [D];positivity
  have spatial t (ht:t∈I) : κ t ≤ D*(1+M t)*(1+log (1+B*(c t)^3)) := by
    have img := meridionalFlow_image he hn hf ht.1 (slab t ht) (fun s hs => plane s (slab t ht hs))
    have odd := meridionalCurl_odd ((vel t ht).1.differentiable one_ne_zero) (hz t ht)
    have trans (y : Plane) (hy:y∈(Ioi (0:ℝ)) ×ˢ (Ioi (0:ℝ))) := (meridionalCurl_transport he hn hf
      (slab t ht) (hP t ht) y hy.1 (right_mem_Icc.mpr ht.1)).trans (congrArg
        (fun w => (φ y t).1/y.1*w) (meridionalCurl_initial χ hp hα y hy.1))
    have H := logbound (M:=M t) (H:=B*(c t)^3) (q:=q t) ((hf.2.1 t ht).differentiable one_ne_zero) img.2.1 img.2.2
      (fun y _ => euler_meridional_volume he hn hf (slab t ht) y (right_mem_Icc.mpr ht.1))
      odd trans
    dsimp only at H
    have bound x : ‖fderiv ℝ (u · t) x‖≤C*(1+M t)*(1+log (1+B*(c t)^3)) := by
      rw [rep t ht]
      apply H ((curl t ht) ▸ (vel t ht).curl_regular.1) (mh t ht) (mul_nonneg hB (pow_nonneg (exp_pos _).le _))
      · intro x;rw [←curl t ht];exact vorticitySup_bound (vel t ht) x
      · rw [eqW t ht];exact transportedDatumVorticity_holder_polynomial χ hp hα (inv t ht).1 (inv t ht).2
    exact (mul_le_mul_of_nonneg_left (ciSup_le bound) (mul_nonneg (norm_nonneg meridionalProjection) (norm_nonneg meridionalEmbedding))).trans_eq (by dsimp only [D];ring)
  let J := (∫⁻ s in Ico 0 T, eLpNorm (velocityCurl (u · s)) ⊤ volume).toReal
  let U := exp ((D*(4+log (1+B)))*(T+J))
  have Fu t (ht:t∈I) : F t ≤ U := by
    obtain ⟨kc,kp,_⟩ := he.meridionalStretchRate_bounds hn (slab t ht) (fun s hs => plane s (slab t ht hs))
    have H := integrated_log_gradient_bound ht.1 hB hD kc (he.vorticitySup_continuousOn.mono (slab t ht))
      kp (fun s hs => mh _ (slab t ht hs)) (fun s hs => spatial s (slab t ht hs))
    refine (show F t≤1+F t by linarith).trans (H.trans (exp_le_exp.mpr ?_))
    exact mul_le_mul_of_nonneg_left (add_le_add ht.2.le (integral_sup_le_bkm he ht hfin))
      (mul_nonneg hD (by linarith [log_nonneg (show 1≤1+B by linarith)]))
  let cmax := exp U
  have cb t (ht:t∈I) : c t≤cmax := exp_le_exp.mpr (Fu t ht)
  let V := B*cmax^3
  have hV : 0≤V := mul_nonneg hB (pow_nonneg (exp_pos _).le _)
  let S := 4*cmax
  have hS : 0≤S := by dsimp only [S,cmax];positivity
  let m := V*S^α
  have hm : 0≤m := mul_nonneg hV (rpow_nonneg hS _)
  obtain ⟨E,hE,energy⟩ := biotSavart_uniform_energy_estimate S
  obtain ⟨N,hN,sch⟩ := biotSavart_uniform_holder_estimates hp (by linarith) S
  let K := 1+E*m+N*(m+V)
  have one : E*m≤K := by dsimp only [K];linarith [mul_nonneg hN.le (add_nonneg hm hV)]
  have two : N*(m+V)≤K := by dsimp only [K];linarith [mul_nonneg hE.le hm]
  refine ⟨K,S,by dsimp only [K];positivity,by dsimp [S,cmax];positivity,?_⟩
  intro t ht
  have suppt : tsupport (W t) ⊆ closedBall 0 S := (sp t ht).trans
    (closedBall_subset_closedBall (mul_le_mul_of_nonneg_left (cb t ht) (by norm_num)))
  have hW t (ht:t∈I) := transportedDatumVorticity_continuous χ hp hα (exp_pos _) (inv t ht).2
  have hh x y : ‖W t x-W t y‖≤V*‖x-y‖^α :=
    (transportedDatumVorticity_holder_polynomial χ hp hα (inv t ht).1 (inv t ht).2 x y).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (exp_pos _).le (cb t ht) 3) hB)
        (rpow_nonneg (norm_nonneg _) _))
  have wz : W t 0=0 := by rw [show W t 0 = _ from transportedDatumVorticity_apply α χ _ 0]; simp
  have sup x : ‖W t x‖≤m := by
    by_cases h : W t x=0
    · simpa only [h,norm_zero] using hm
    · have xB : ‖x‖≤S := by simpa only [mem_closedBall,dist_zero_right] using suppt (subset_tsupport _ h)
      have hx := hh x 0
      rw [wz,sub_zero,sub_zero] at hx
      exact hx.trans (mul_le_mul_of_nonneg_left (rpow_le_rpow (norm_nonneg _) xB hp.le) hV)
  have e := energy (hW t ht) suppt hm sup
  obtain ⟨_,n1,n2⟩ := sch (hW t ht) suppt hm hV sup hh
  have veq : (u · t) = fun x => (4*Real.pi)⁻¹ • ∫ y, biotIntegrand (W t) x y := by rw [rep t ht,eqW t ht]
  refine ⟨(curl t ht).symm ▸ (eqW t ht).symm ▸ suppt, ?_⟩
  simp only [congrFun veq]
  exact ⟨e.trans (ENNReal.ofReal_le_ofReal one),fun x => ⟨((n1 x).1).trans two,((n1 x).2).trans two⟩,
    fun x y => (n2 x y).trans (mul_le_mul_of_nonneg_right two (rpow_nonneg (norm_nonneg _) _))⟩

/-- If the physical BKM integral is finite, one constant bounds the full
velocity and its derivative Hölder seminorm and L² norm up to the endpoint.
It depends on T, the BKM integral, and the prescribed datum. -/
theorem physical_continuation_estimate {α T : ℝ} (χ : RingCutoff)
    (hp : 0<α) (hα : α<1/3)
    {u : Space → ℝ → Space} {p : Space → ℝ → ℝ} {φ : Plane → ℝ → Plane}
    (he : ClassicalEulerOn α (Ico 0 T) (initialVelocity α χ) u p) (hn : NoSwirlOn (Ico 0 T) u)
    (hf : IsMeridionalFlowOn (Ico 0 T) u φ)
    (hz : ∀ t∈Ico 0 T, ∀ x, u (reflectAxial x) t=reflectAxial (u x t))
    (hP : ∀ b∈Ico 0 T, ContinuousOn (fun q : Space × ℝ => gradient (p · q.2) q.1) (univ ×ˢ Icc 0 b))
    (hfin : (∫⁻ s in Ico 0 T, eLpNorm (velocityCurl (u · s)) ⊤ volume) ≠ ⊤) :
    ∃ K : ℝ, 0<K ∧ ∀ t∈Ico 0 T,
      eLpNorm (u · t) 2 volume ≤ ENNReal.ofReal K ∧
      (∀ x, ‖u x t‖≤K ∧ ‖fderiv ℝ (u · t) x‖≤K) ∧
      ∀ x y, ‖fderiv ℝ (u · t) x-fderiv ℝ (u · t) y‖≤K*‖x-y‖^α := by
  obtain ⟨K,S,hK,_,bounds⟩ := physical_continuation_on_ball χ hp hα he hn hf hz hP hfin
  exact ⟨K,hK,fun t ht => (bounds t ht).2⟩

end
end EulerBlowup
