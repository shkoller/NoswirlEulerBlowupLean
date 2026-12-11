import EulerBlowup.EulerStageHistory
import EulerBlowup.StageSupportClosure

/-! The estimates of Proposition 6.2 on the actual successive Euler intervals. -/
namespace EulerBlowup
open Set Real MeasureTheory
noncomputable section
local notation "Plane" => ℝ × ℝ
local notation "Upper" => SProd.sprod (Ioi (0:ℝ)) (Ioi (0:ℝ))

/-- The estimates on earlier intervals determine the support and active mass
on the next interval. All clock and velocity inputs use the prescribed flow. -/
theorem euler_stage_history {α : ℝ} (χ : RingCutoff) (hp : 0<α) (hα : α<1/3)
    {T : WithTop ℝ} (hT : 0<T) {u : Space → ℝ → Space} {p : Space → ℝ → ℝ}
    {φ : Plane → ℝ → Plane} {q : ℝ → ℝ → ℝ → ℝ}
    (he : ClassicalEulerOn α (classicalTimes T) (initialVelocity α χ) u p)
    (hn : NoSwirlOn (classicalTimes T) u) (hf : IsMeridionalFlowOn (classicalTimes T) u φ)
    (ht : ∀ s∈classicalTimes T, ∀ Y∈Upper, q s (φ Y s).1 (φ Y s).2=(φ Y s).1/Y.1*initialVorticity α χ Y.1 Y.2)
    (hrep : ∀ s∈classicalTimes T, (u · s) = fun x => (4*π)⁻¹ • ∫ y, biotIntegrand (azimuthalVorticity (q s)) x y)
    (hq : ∀ s∈classicalTimes T, Measurable (Function.uncurry (q s)) ∧ Continuous (azimuthalVorticity (q s)) ∧
      HasCompactSupport (azimuthalVorticity (q s)) ∧ (∀ r z, q s r (-z) = -q s r z) ∧
      ∃ H : ℝ, 0≤H ∧ ∀ x y, ‖azimuthalVorticity (q s) x-azimuthalVorticity (q s) y‖ ≤ H*‖x-y‖^α) :
    let τ := thresholdStop α T (nextLabelClock α χ φ)
    ∀ j, (τ j ≤ stageLeft τ j + (trialDuration α j:WithTop ℝ)) ∧
      (∀ s:ℝ, 0≤s → (s:WithTop ℝ)<T → (s:WithTop ℝ)≤τ j → stageSupportBound α χ φ j s) ∧
      (∀ s:ℝ, stageLeft τ j<(s:WithTop ℝ) → (s:WithTop ℝ)<τ j → stageGoodMass α χ φ j s) := by
  let τ := thresholdStop α T (nextLabelClock α χ φ)
  let W := labelStrain (ringMeasure α χ) φ
  let J := ringClock W
  let I := classicalTimes T
  have hI (b : ℝ) (hb : (b:WithTop ℝ)<T) : Icc 0 b ⊆ I :=
    fun _ h => ⟨h.1,(WithTop.coe_le_coe.mpr h.2).trans_lt hb⟩
  have H := euler_thresholdClocks χ hp hα I hI (fun _ h => h) he hn hf ht hrep hq
  have plane s (h:s∈I) r : u (meridionalEmbedding (r,0)) s 2=0 := by
    change (u · s) _ 2=0;rw [hrep s h]
    exact biotSavart_equatorial_zero (hq s h).2.1 (hq s h).2.2.1 (hq s h).2.2.2.1 r
  have geom s (h:s∈I) := meridionalFlow_image he hn hf h.1 (hI s h.2) (fun t ht' => plane t (hI s h.2 ht'))
  have hcW i (b : ℝ) (hb:(b:WithTop ℝ)<T) := (labelStrain_continuousOn_interval χ hp hα i
    (meridionalFlow_joint_continuous he hf (hI b hb)) (fun y hr hz s hs =>
      ((geom s (hI b hb hs)).2.2.mapsTo ⟨hr,hz⟩).2)).2
  have hneg i t (ht':t∈I) : W i t≤0 := by
    apply neg_nonpos.mpr (integral_nonneg_of_ae ?_)
    filter_upwards [ringMeasure_ae_mem_upperRing α χ i] with y hy
    have hz : 0 < (φ y t).2 := ((geom t ht').2.2.mapsTo (show y∈Upper from ⟨hy.1,hy.2.1⟩)).2
    change 0≤axialKernel (φ y t).1 (φ y t).2;unfold axialKernel;positivity
  apply induct_stopping_intervals (τ:=τ) (T:=T) (δ:=trialDuration α) (P:=stageSupportBound α χ φ)
    (Q:=stageGoodMass α χ φ) (thresholdStop_nonneg hT.le) (fun i => thresholdStop_le i)
    (fun n => by unfold trialDuration;positivity) (stageSupportBound_initial χ hp hα hf.1)
    (fun i s hs k hk => hs k (by omega))
  · intro j σ b hσ hσb hbT hbStop hcap prevDur prev
    have hσ₀ : 0≤σ := by
      have Hl : (0:WithTop ℝ)≤stageLeft τ j := by
        cases j with
        | zero => exact le_rfl
        | succ i => exact thresholdStop_nonneg hT.le i
      exact WithTop.coe_le_coe.mp (hσ ▸ Hl)
    have hb₀ := hσ₀.trans hσb.le
    have hb : b ∈ Icc 0 b := right_mem_Icc.mpr hb₀
    have sub := hI b hbT
    have Hcap := stage_time_le_trial_bound hp hα prevDur hσ hcap
    have sc := euler_coarseClockStage_le χ hp hα j he hn hf H hσ₀ hσb.le sub
      (fun t h => plane t (sub h)) hσ ((WithTop.coe_lt_coe.mpr hσb).trans_le hbStop) hcap
    have clock t (hs:t∈Icc 0 b) k (hk:max j 1≤k) : -log (J k t) ≤ lambda α*((2:ℝ)^k-1)+1 := by
      by_cases hsame : k=j
      · subst k
        exact (sc t hs).trans (add_le_add_right (by norm_num : (1e-40:ℝ)≤1) _)
      obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (n:=k) (by omega)
      have HH := H.log_le_at_or_before_stop (lambda_pos α hp hα) (show j ≤ i by omega)
        (show nextLabelClock α χ φ i 0=1 from ringClock_initial ..) hs.1 (sub hs).2
        ((WithTop.coe_le_coe.mpr hs.2).trans hbStop)
      exact HH.trans (le_add_of_nonneg_right zero_le_one)
    have prior s (hs:s∈Icc 0 b) m (hm:m<j) (hm' : s∈stageInterval T τ m)
        l (hml:m≤l) (hl:0<l) (_ : l<max j 1)
        (gate : -log (J l s)≤(1-3*beta α)*lambda α*((2:ℝ)^l-1))
        Y (hy:Y∈upperRing α χ l) : (J l s)^2*initialZ α l/5 ≤ (φ Y s).2 := by
      have hh := (prev m hm s hs.1 (sub hs).2 hm'.2.2.2 l (by omega) Y hy).2.2.2 gate
      have hpos := mul_nonneg (sq_nonneg (J l s)) (initialZ_pos α l).le
      change (J l s)^2*initialZ α l/4 ≤ _ at hh
      linarith only [hh,hpos]
    have shape := euler_stage_support_closure χ hp hα j he hn hf sub
      (fun t h => hrep t (sub h)) (fun t h => hq t (sub h)) (fun t h => ht t (sub h)) H
      hbT hbStop Hcap clock prior
    have support (t) (h:t∈Icc 0 b) : stageSupportBound α χ φ j t := by
      intro k hk Y hy
      obtain ⟨r,f,n,z⟩ := shape t h k hk Y hy
      exact ⟨r.le,f.le,n.le,fun hg => (z hg).le⟩
    refine ⟨support b hb,?_⟩
    have fine (t) (h:t∈Icc 0 b) k (hk:j<k) Y (hy:Y∈upperRing α χ k) :
        (φ Y t).1≤5*supportClockFloor α k*initialZ α k := by
      apply (support t h k (by omega) Y hy).2.1.trans
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num : (4:ℝ)≤5) (show 0≤supportClockFloor α k from (exp_pos _).le)) (initialZ_pos α k).le
    have q' (t) (h:t∈Icc 0 b) : Continuous (azimuthalVorticity (q t)) ∧ HasCompactSupport (azimuthalVorticity (q t)) ∧ ∀ r z, q t r (-z) = -q t r z := And.intro (hq t (sub h)).2.1
      ⟨(hq t (sub h)).2.2.1,(hq t (sub h)).2.2.2.1⟩
    cases j with
    | zero =>
      simpa only [stageGoodMass,ringClock_empty] using (euler_first_ring_active_mass χ hp hα he hn hf sub
        (fun t h => hrep t (sub h)) q' (fun t h => ht t (sub h)) fine Hcap hb hbT hbStop).2
    | succ n =>
      have source t (h:t∈Icc 0 b) := coarseInteriorImage_source_bound hp hα H (j:=n+1) (n:=n)
        (le_refl _) h.1 (sub h).2 ((WithTop.coe_le_coe.mpr h.2).trans hbStop)
        (fun i => (hcW i b hbT).mono (Icc_subset_Icc_right h.2))
        (fun i x hx => hneg i x (sub (Icc_subset_Icc_right h.2 hx))) χ φ
        (fun m _ hm l hl hml h₀ => prior t h m (by omega) hm l hml h₀ (by omega))
        (q:=q t) (q' t h).2.2
        (fun l _ Y hy => (geom t (sub h)).2.2.mapsTo (show Y∈Upper from ⟨hy.1,hy.2.1⟩))
        (fun l _ Y hy => ht t (sub h) Y ⟨hy.1,hy.2.1⟩)
      have rad t (h:t∈Icc 0 b) Y (hy:Y∈upperRing α χ (n+1)) := support t h (n+1) (by omega) Y hy
      apply (euler_active_ring_mass χ hp hα n he hn hf sub (fun t h => hrep t (sub h))
        (fun t h => ⟨(hq t (sub h)).1,q' t h⟩) (fun t h => ht t (sub h)) fine source
        (fun t h Y hy => ⟨(rad t h Y hy).2.2.1.trans ?_,(rad t h Y hy).1.trans ?_⟩) Hcap hb sc hbT hbStop).2
      · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num : (4:ℝ)≤5) (le_max_of_le_left (sq_nonneg _))) (initialZ_pos α _).le
      · exact mul_le_mul_of_nonneg_right (by norm_num : (4:ℝ)≤5) (initialR_pos α hp hα _).le
  · intro j σ hσ hσ₀ hσT hmass
    exact stop_le_of_capped_ring_mass χ hp hα φ H (fun t h => meridionalFlow_joint_continuous he hf (hI t h))
      (fun s hs ht' => (geom s ⟨hs,ht'⟩).2.2.mapsTo) j hσ₀ hσT hσ.symm hmass

end
end EulerBlowup
