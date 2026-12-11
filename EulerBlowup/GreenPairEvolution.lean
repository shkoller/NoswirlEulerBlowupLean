import EulerBlowup.GreenSpatialDerivatives
import EulerBlowup.GreenTailStrain
import EulerBlowup.EulerMeridionalVolume
import EulerBlowup.EquatorialVelocity

/-! First variation of the Green energy along the two transported labels. -/
namespace EulerBlowup
open Set Filter MeasureTheory MeasureTheory.Measure
open scoped Topology NNReal ENNReal Asymptotics
noncomputable section
local notation "Plane" => ℝ × ℝ

private def positivePair : Set (Plane × Plane) :=
  {p | 0 < p.1.1 ∧ 0 < p.1.2 ∧ 0 < p.2.1 ∧ 0 < p.2.2 ∧ p.1 ≠ p.2}

private theorem isOpen_positivePair : IsOpen positivePair := by
  exact (isOpen_lt continuous_const continuous_fst.fst).inter
    ((isOpen_lt continuous_const continuous_fst.snd).inter
    ((isOpen_lt continuous_const continuous_snd.fst).inter
    ((isOpen_lt continuous_const continuous_snd.snd).inter
    (isClosed_eq continuous_fst continuous_snd).isOpen_compl)))

private theorem greenPair_evolution_denominator_pos (b : Bool) {p : Plane × Plane}
    (hp : p ∈ positivePair) (θ : ℝ) : 0 < verticalPairDenominator b p.1 p.2 θ := by
  have h := (sq_pos_of_pos (meridionalRadius_pos (sub_ne_zero.mpr hp.2.2.2.2))).trans_le
    (greenDenominator_ge_distance_sq hp.1.le hp.2.1.le hp.2.2.1.le hp.2.2.2.1.le θ (τ := 0) le_rfl)
  simp only [greenDenominator,mul_zero,zero_mul,add_zero] at h
  cases b
  · exact h
  · rw [verticalPairDenominator_reflected]
    exact h.trans_le (le_add_of_nonneg_right
      (by have h1 := hp.2.1; have h2 := hp.2.2.2.1; positivity))

private theorem continuousAt_pair_angular_integral {f : (Plane × Plane) → ℝ → ℝ}
    {p : Plane × Plane} (hp : p ∈ positivePair)
    (hf : ContinuousOn (fun a : (Plane × Plane) × ℝ => f a.1 a.2)
      (positivePair ×ˢ Icc 0 (2*Real.pi))) :
    ContinuousAt (fun q => ∫ θ, f q θ ∂verticalPairAngleMeasure) p := by
  obtain ⟨δ,hδ,hsub⟩ := Metric.mem_nhds_iff.mp (isOpen_positivePair.mem_nhds hp)
  let K := Metric.closedBall p (δ/2)
  let Θ := Icc 0 (2*Real.pi)
  have hK : IsCompact K := isCompact_closedBall _ _
  have hΘ : IsCompact Θ := isCompact_Icc
  have hKO : K ⊆ positivePair := (Metric.closedBall_subset_ball (half_lt_self hδ)).trans hsub
  have hF : ContinuousOn (fun a : (Plane × Plane) × ℝ => f a.1 a.2) (K ×ˢ Θ) :=
    hf.mono (prod_mono hKO Subset.rfl)
  obtain ⟨M,hM⟩ := (hK.prod hΘ).exists_bound_of_continuousOn hF
  have hmem : ∀ᵐ θ ∂verticalPairAngleMeasure, θ ∈ Θ :=
    (ae_restrict_mem (μ := volume) measurableSet_Ioc).mono (fun _ h => Ioc_subset_Icc_self h)
  have hv (q : Plane × Plane) (hq : q ∈ K) : AEStronglyMeasurable (f q) verticalPairAngleMeasure := by
    have hsec : ContinuousOn (f q) Θ :=
      hF.comp (f := fun θ => (q,θ)) (continuous_const.prodMk continuous_id).continuousOn
        (fun _ hθ => ⟨hq,hθ⟩)
    exact (hsec.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hfc : ContinuousOn (fun q => ∫ θ, f q θ ∂verticalPairAngleMeasure) K := by
    apply continuousOn_of_dominated (bound := fun _ => M) hv
      (fun q hq => hmem.mono (fun θ hθ => hM (q,θ) ⟨hq,hθ⟩)) (integrable_const M)
    apply hmem.mono
    intro θ hθ
    exact hF.comp (f := fun q => (q,θ)) (continuous_id.prodMk continuous_const).continuousOn
      (fun _ hq => ⟨hq,hθ⟩)
  exact (hfc p (Metric.mem_closedBall_self (by positivity))).continuousAt (Metric.closedBall_mem_nhds _ (by positivity))

private theorem continuousAt_greenSpatialD_pair {p : Plane × Plane} (hp : p ∈ positivePair) :
    ContinuousAt (fun q : Plane × Plane => greenSpatialD q.1 q.2) p := by
  have hweight (b : Bool) : ContinuousOn (fun a : (Plane × Plane) × ℝ =>
      ((verticalPairDenominator b a.1.1 a.1.2 a.2) *
        Real.sqrt (verticalPairDenominator b a.1.1 a.1.2 a.2))⁻¹)
      (positivePair ×ˢ Icc 0 (2*Real.pi)) := by
    have hD : Continuous (fun a : (Plane × Plane) × ℝ => verticalPairDenominator b a.1.1 a.1.2 a.2) := by
      unfold verticalPairDenominator verticalPairHorizontal
      cases b <;> simp only [Bool.false_eq_true, if_false, if_true] <;> fun_prop
    apply ((hD.mul hD.sqrt).continuousOn).inv₀
    intro a ha
    have h := greenPair_evolution_denominator_pos b ha.1 a.2
    exact (mul_pos h (Real.sqrt_pos.mpr h)).ne'
  have hr (b : Bool) : ContinuousOn (fun a : (Plane × Plane) × ℝ =>
      radialPairKernel b a.1.1 a.1.2 a.2) (positivePair ×ˢ Icc 0 (2*Real.pi)) := by
    unfold radialPairKernel
    apply ContinuousOn.mul _ (hweight b)
    cases b <;> simp only [Bool.false_eq_true, if_false, if_true] <;> fun_prop
  have hz (b : Bool) : ContinuousOn (fun a : (Plane × Plane) × ℝ =>
      verticalPairKernel b a.1.1 a.1.2 a.2) (positivePair ×ˢ Icc 0 (2*Real.pi)) := by
    unfold verticalPairKernel verticalPairNumerator
    apply ContinuousOn.mul _ (hweight b)
    fun_prop
  have hR := continuousAt_pair_angular_integral (f := fun q θ =>
    radialPairKernel false q.1 q.2 θ - radialPairKernel true q.1 q.2 θ) hp ((hr false).sub (hr true))
  have hZ := continuousAt_pair_angular_integral (f := fun q θ =>
    verticalPairKernel false q.1 q.2 θ - verticalPairKernel true q.1 q.2 θ) hp ((hz false).sub (hz true))
  have h := continuous_fst.fst.continuousAt (x := p)
  unfold greenSpatialD greenVelocityPair
  exact ((h.mul (continuousAt_const.mul hZ)).neg.smul continuousAt_const).add
    ((h.mul (continuousAt_const.mul hR)).smul continuousAt_const)

private theorem greenPair_first_remainder {x y : Plane} (hp : (x,y) ∈ positivePair) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p : Plane × Plane in 𝓝 (x,y),
      ‖meridionalGreen p.1 p.2-meridionalGreen x p.2-greenSpatialD x y (p.1-x)‖ ≤ ε*‖p.1-x‖ := by
  have hclose : {p : Plane × Plane | ‖greenSpatialD p.1 p.2-greenSpatialD x y‖ < ε} ∈ 𝓝 (x,y) := by
    have hC := continuousAt_greenSpatialD_pair hp
    have h := hC.eventually (Metric.ball_mem_nhds (greenSpatialD x y) hε)
    simpa only [Metric.mem_ball,dist_eq_norm] using h
  have hO := inter_mem (isOpen_positivePair.mem_nhds hp) hclose
  obtain ⟨δ,hδ,hs⟩ := Metric.mem_nhds_iff.mp hO
  filter_upwards [Metric.ball_mem_nhds (x,y) hδ] with p hp'
  have hp₁ : p.1 ∈ Metric.ball x δ := by
    have h := Metric.mem_ball.mp hp'
    change max (dist p.1 x) (dist p.2 y) < δ at h
    exact Metric.mem_ball.mpr ((max_lt_iff.mp h).1)
  have hp₂ : p.2 ∈ Metric.ball y δ := by
    have h := Metric.mem_ball.mp hp'
    change max (dist p.1 x) (dist p.2 y) < δ at h
    exact Metric.mem_ball.mpr ((max_lt_iff.mp h).2)
  have hcross (w : Plane) (hw : w ∈ Metric.ball x δ) :
      (w,p.2) ∈ positivePair ∧ ‖greenSpatialD w p.2-greenSpatialD x y‖ < ε := by
    apply hs
    apply Metric.mem_ball.mpr
    change max (dist w x) (dist p.2 y) < δ
    exact max_lt_iff.mpr ⟨Metric.mem_ball.mp hw,Metric.mem_ball.mp hp₂⟩
  have hder (w : Plane) (hw : w ∈ Metric.ball x δ) :
      HasFDerivWithinAt (fun w => meridionalGreen w p.2-greenSpatialD x y (w-x))
        (greenSpatialD w p.2-greenSpatialD x y) (Metric.ball x δ) w := by
    have ho := (hcross w hw).1
    exact ((meridionalGreen_hasFDerivAt_spatial ⟨ho.1,ho.2.1⟩ ⟨ho.2.2.1,ho.2.2.2.1⟩
      ho.2.2.2.2).sub ((greenSpatialD x y).hasFDerivAt.comp w ((hasFDerivAt_id w).sub_const x))).hasFDerivWithinAt
  have h := (convex_ball x δ).norm_image_sub_le_of_norm_hasFDerivWithin_le hder
    (fun w hw => (hcross w hw).2.le) (Metric.mem_ball_self hδ) hp₁
  simp only [sub_self,map_zero,sub_zero] at h
  convert h using 1
  ring_nf

/-- The two-endpoint differential on the positive quadrant off the diagonal. -/
theorem meridionalGreen_hasFDerivAt_pair {x y : Plane}
    (hx : 0 < x.1 ∧ 0 < x.2) (hy : 0 < y.1 ∧ 0 < y.2) (hne : x ≠ y) :
    HasFDerivAt (fun p : Plane × Plane => meridionalGreen p.1 p.2)
      ((greenSpatialD x y).comp (ContinuousLinearMap.fst ℝ Plane Plane) +
        (greenSpatialD y x).comp (ContinuousLinearMap.snd ℝ Plane Plane)) (x,y) := by
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  have hp : (x,y) ∈ positivePair := ⟨hx.1,hx.2,hy.1,hy.2,hne⟩
  have hp' : (y,x) ∈ positivePair := ⟨hy.1,hy.2,hx.1,hx.2,hne.symm⟩
  have hs := greenPair_first_remainder hp (show 0 < ε/2 by positivity)
  have hh := greenPair_first_remainder hp' (show 0 < ε/2 by positivity)
  have hcont : ContinuousAt (fun q : Plane × Plane => (q.2,x)) (x,y) :=
    (continuous_snd.prodMk continuous_const).continuousAt
  have ht := hcont.eventually hh
  filter_upwards [hs,ht] with p h1 h2
  have h₂ : ‖meridionalGreen x p.2-meridionalGreen x y-greenSpatialD y x (p.2-y)‖ ≤ ε/2*‖p.2-y‖ := by
    simpa only [meridionalGreen_comm p.2 x, meridionalGreen_comm y x] using h2
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd',Prod.fst_sub,Prod.snd_sub]
  calc
    _ = ‖(meridionalGreen p.1 p.2-meridionalGreen x p.2-greenSpatialD x y (p.1-x))+
      (meridionalGreen x p.2-meridionalGreen x y-greenSpatialD y x (p.2-y))‖ := by congr 1; ring
    _ ≤ ε/2*‖p.1-x‖+ε/2*‖p.2-y‖ := (norm_add_le _ _).trans (add_le_add h1 h₂)
    _ ≤ ε*‖p-(x,y)‖ := by
      change ε/2*‖p.1-x‖+ε/2*‖p.2-y‖ ≤ ε*max ‖p.1-x‖ ‖p.2-y‖
      have h : 0 ≤ ε/2 := by positivity
      calc
        _ ≤ ε/2*max ‖p.1-x‖ ‖p.2-y‖ + ε/2*max ‖p.1-x‖ ‖p.2-y‖ :=
          add_le_add (mul_le_mul_of_nonneg_left (le_max_left ..) h)
            (mul_le_mul_of_nonneg_left (le_max_right ..) h)
        _ = _ := by ring

/-- The Green pair energy of the meridional flow at time t. -/
def ringGreenEnergy (μ : Measure Plane) (φ : Plane → ℝ → Plane) (t : ℝ) : ℝ :=
  2*Real.pi*(∫ Y, ∫ Z, meridionalGreen (φ Y t) (φ Z t) ∂μ ∂μ)

/-- Dominated differentiation of the moving pair integral on an interior time
of a closed slab. Exchanging the labels combines the two endpoint derivatives. -/
theorem ringGreenEnergy_hasDerivAt {μ : Measure Plane} [IsFiniteMeasure μ]
    {C : ℝ≥0} (hμ : μ ≤ (C : ℝ≥0∞) • volume) {A : Set Plane} (hA : ∀ᵐ Y ∂μ, Y ∈ A)
    {φ : Plane → ℝ → Plane} {V : Plane → ℝ → Plane} {b s c e R M : ℝ}
    (hs : s ∈ Ioo 0 b) (hc : 0 < c) (he : 0 < e) (hM : 0 ≤ M)
    (hφ : ∀ t ∈ Icc 0 b, Measurable (φ · t))
    (hV : ∀ t ∈ Icc 0 b, Measurable (V · t))
    (hpos : ∀ Y ∈ A, ∀ t ∈ Icc 0 b, e ≤ (φ Y t).1 ∧ 0 < (φ Y t).2)
    (hR : ∀ Y ∈ A, ∀ t ∈ Icc 0 b, (φ Y t).1 ≤ R)
    (hsep : ∀ t ∈ Icc 0 b, ∀ Y ∈ A, ∀ Z ∈ A, c*‖Y-Z‖ ≤ ‖φ Y t-φ Z t‖)
    (hVel : ∀ Y ∈ A, ∀ t ∈ Icc 0 b, ‖V Y t‖ ≤ M)
    (hder : ∀ Y ∈ A, ∀ t ∈ Ioo 0 b, HasDerivAt (φ Y) (V Y t) t) :
    Integrable (fun p : Plane × Plane => greenSpatialD (φ p.1 s) (φ p.2 s) (V p.1 s)) (μ.prod μ) ∧
      HasDerivAt (ringGreenEnergy μ φ)
        (4*Real.pi*(∫ Y, ∫ Z, greenSpatialD (φ Y s) (φ Z s) (V Y s) ∂μ ∂μ)) s := by
  let ν := μ.prod μ
  let F := fun (t : ℝ) (p : Plane × Plane) => meridionalGreen (φ p.1 t) (φ p.2 t)
  let Q := fun (t : ℝ) (p : Plane × Plane) => greenSpatialD (φ p.1 t) (φ p.2 t) (V p.1 t)
  let D := fun (t : ℝ) (p : Plane × Plane) => Q t p + Q t p.swap
  let B := 2*Real.pi*R^2*M/(e*c)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hmeas (t : ℝ) (ht : t ∈ Icc 0 b) : Measurable (F t) :=
    measurable_meridionalGreen.comp (((hφ t ht).comp measurable_fst).prodMk ((hφ t ht).comp measurable_snd))
  have hQm (t : ℝ) (ht : t ∈ Icc 0 b) : Measurable (Q t) :=
    ((continuous_fst.clm_apply continuous_snd :
      Continuous (fun a : (Plane →L[ℝ] ℝ) × Plane => a.1 a.2)).measurable).comp
      ((measurable_greenSpatialD.comp (((hφ t ht).comp measurable_fst).prodMk
        ((hφ t ht).comp measurable_snd))).prodMk ((hV t ht).comp measurable_fst))
  have hDm (t : ℝ) (ht : t ∈ Icc 0 b) : Measurable (D t) :=
    (hQm t ht).add ((hQm t ht).comp measurable_swap)
  have hFi (t : ℝ) (ht : t ∈ Icc 0 b) : Integrable (F t) ν :=
    integrable_meridionalGreen_of_label_separation hμ hA (hφ t ht) hc
      (fun Y hY => ⟨he.trans_le (hpos Y hY t ht).1,(hpos Y hY t ht).2⟩)
      (fun Y hY => hR Y hY t ht) (hsep t ht)
  have hpairs : ∀ᵐ p ∂ν, p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 ≠ p.2 := by
    filter_upwards [quasiMeasurePreserving_fst.ae hA,quasiMeasurePreserving_snd.ae hA,ae_label_pair_ne hμ]
      with p hp hq hn
    exact ⟨hp,hq,hn⟩
  have hgeom (p : Plane × Plane) (hp : p.1 ∈ A) (hq : p.2 ∈ A) (hpq : p.1 ≠ p.2)
      (t : ℝ) (ht : t ∈ Icc 0 b) :
      φ p.1 t ≠ φ p.2 t ∧ (c*‖p.1-p.2‖)^2 ≤
        ((φ p.1 t).1-(φ p.2 t).1)^2+((φ p.1 t).2-(φ p.2 t).2)^2 := by
    have h := hsep t ht p.1 hp p.2 hq
    have ha := mul_pos hc (norm_pos_iff.mpr (sub_ne_zero.mpr hpq))
    refine ⟨fun hh => ?_,(pow_le_pow_left₀ ha.le h 2).trans (norm_plane_sq_le (φ p.1 t-φ p.2 t))⟩
    rw [hh,sub_self,norm_zero] at h
    exact ha.not_ge h
  have hpoint (p : Plane × Plane) (hp : p.1 ∈ A) (hq : p.2 ∈ A) (hpq : p.1 ≠ p.2)
      (t : ℝ) (ht : t ∈ Icc 0 b) :
      ‖Q t p‖ ≤ (Real.pi*R^2*M/(e*c))*‖p.1-p.2‖⁻¹ := by
    let x := φ p.1 t
    let y := φ p.2 t
    let a := c*‖p.1-p.2‖
    have ha : 0 < a := mul_pos hc (norm_pos_iff.mpr (sub_ne_zero.mpr hpq))
    obtain ⟨hxr,hxz⟩ := hpos p.1 hp t ht
    obtain ⟨hyr,hyz⟩ := hpos p.2 hq t ht
    obtain ⟨hxy,hh⟩ := hgeom p hp hq hpq t ht
    have hprod : x.1*y.1 ≤ R^2 := by
      rw [pow_two]
      exact mul_le_mul (hR p.1 hp t ht) (hR p.2 hq t ht) (he.le.trans hyr)
        ((he.le.trans hxr).trans (hR p.1 hp t ht))
    have hxpos : 0 < x.1 := he.trans_le hxr
    have hypos : 0 < y.1 := he.trans_le hyr
    have hrad : Real.pi*x.1*y.1 ≤ Real.pi*R^2 := by
      simpa only [mul_assoc] using (mul_le_mul_of_nonneg_left hprod Real.pi_pos.le)
    calc
      _ ≤ ‖greenSpatialD x y‖*‖V p.1 t‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (Real.pi*x.1*y.1/(e*a))*M :=
        mul_le_mul (norm_greenSpatialD_le he ha hxr hyr hxz hyz hxy hh) (hVel p.1 hp t ht)
          (norm_nonneg _) (by positivity)
      _ ≤ (Real.pi*R^2/(e*a))*M := mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right hrad (mul_nonneg he.le ha.le)) hM
      _ = _ := by
        dsimp [a]
        field_simp [he.ne',hc.ne',(norm_pos_iff.mpr (sub_ne_zero.mpr hpq)).ne']
  have hQint : Integrable (Q s) ν := by
    apply ((integrable_inverseLabelDistance hμ).const_mul (Real.pi*R^2*M/(e*c))).mono'
      (hQm s (Ioo_subset_Icc_self hs)).aestronglyMeasurable
    exact hpairs.mono (fun p h => hpoint p h.1 h.2.1 h.2.2 s (Ioo_subset_Icc_self hs))
  have hDid : ∀ᵐ p ∂ν, ∀ t ∈ Ioo 0 b, HasDerivAt (fun τ => F τ p) (D t p) t := by
    refine hpairs.mono fun p hp t ht => ?_
    have ht' := Ioo_subset_Icc_self ht
    obtain ⟨hxr,hxz⟩ := hpos p.1 hp.1 t ht'
    obtain ⟨hyr,hyz⟩ := hpos p.2 hp.2.1 t ht'
    have hne := (hgeom p hp.1 hp.2.1 hp.2.2 t ht').1
    have hG := meridionalGreen_hasFDerivAt_pair ⟨he.trans_le hxr,hxz⟩ ⟨he.trans_le hyr,hyz⟩ hne
    have hMove := (hder p.1 hp.1 t ht).prodMk (hder p.2 hp.2.1 t ht)
    simpa only [F,D,Q,Function.comp_apply,Prod.swap_prod_mk,ContinuousLinearMap.add_apply,
      ContinuousLinearMap.comp_apply,ContinuousLinearMap.coe_fst',ContinuousLinearMap.coe_snd']
      using hG.comp_hasDerivAt t hMove
  have hdom : ∀ᵐ p ∂ν, ∀ t ∈ Ioo 0 b, ‖D t p‖ ≤ B*‖p.1-p.2‖⁻¹ := by
    refine hpairs.mono fun p hp t ht => ?_
    have h1 := hpoint p hp.1 hp.2.1 hp.2.2 t (Ioo_subset_Icc_self ht)
    have h2 := hpoint p.swap hp.2.1 hp.1 hp.2.2.symm t (Ioo_subset_Icc_self ht)
    simp only [Prod.fst_swap,Prod.snd_swap,norm_sub_rev p.2 p.1] at h2
    exact (norm_add_le ..).trans ((add_le_add h1 h2).trans_eq (by dsimp [B]; ring))
  have htime := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := ν) (s := Ioo 0 b)
    (F := F) (F' := D) (bound := fun p => B*‖p.1-p.2‖⁻¹)
    (isOpen_Ioo.mem_nhds hs)
    (Filter.Eventually.mono (isOpen_Ioo.mem_nhds hs)
      (fun t ht => (hmeas t (Ioo_subset_Icc_self ht)).aestronglyMeasurable))
    (hFi s (Ioo_subset_Icc_self hs)) (hDm s (Ioo_subset_Icc_self hs)).aestronglyMeasurable hdom
    ((integrable_inverseLabelDistance hμ).const_mul B) hDid).2
  have hQswap : Integrable (fun p : Plane × Plane => Q s p.swap) ν :=
    hQint.swap
  have hval : (∫ p, D s p ∂ν) = 2*(∫ Y, ∫ Z, greenSpatialD (φ Y s) (φ Z s) (V Y s) ∂μ ∂μ) := by
    unfold D
    rw [integral_add hQint hQswap,integral_prod_swap (Q s), integral_prod _ hQint]
    ring
  rw [hval] at htime
  refine ⟨hQint,?_⟩
  have h := htime.const_mul (2*Real.pi)
  have h' : HasDerivAt (fun t => 2*Real.pi*(∫ p, F t p ∂ν))
      (4*Real.pi*(∫ Y, ∫ Z, greenSpatialD (φ Y s) (φ Z s) (V Y s) ∂μ ∂μ)) s := by
    convert h using 1
    ring
  apply h'.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht
  rw [ringGreenEnergy,integral_prod _ (hFi t (Ioo_subset_Icc_self ht))]

/-- The time derivative of the actual transported ring energy on an interior
time of a closed classical Euler slab. -/
theorem euler_ringGreenEnergy_hasDerivAt {α b s : ℝ} (χ : RingCutoff)
    (hp : 0 < α) (hα : α < 1/3) (n : ℕ) {I : Set ℝ} {u₀ : Space → Space}
    {u : Space → ℝ → Space} {p : Space → ℝ → ℝ} {φ : Plane → ℝ → Plane}
    (he : ClassicalEulerOn α I u₀ u p) (hn : NoSwirlOn I u) (hf : IsMeridionalFlowOn I u φ)
    (hI : Icc 0 b ⊆ I) (hs : s ∈ Ioo 0 b)
    (hplane : ∀ t ∈ Icc 0 b, ∀ r : ℝ, u (meridionalEmbedding (r,0)) t 2 = 0) :
    let μ := ringMeasure α χ n
    let U := fun Y t => u (meridionalEmbedding (φ Y t)) t
    Integrable (fun q : Plane × Plane => greenSpatialD (φ q.1 s) (φ q.2 s)
      (U q.1 s 0,U q.1 s 2)) (μ.prod μ) ∧
    HasDerivAt (ringGreenEnergy μ φ)
      (4*Real.pi*(∫ Y, ∫ Z, greenSpatialD (φ Y s) (φ Z s) (U Y s 0,U Y s 2) ∂μ ∂μ)) s := by
  let μ := ringMeasure α χ n
  let A := upperRing α χ n
  let U := fun Y t => u (meridionalEmbedding (φ Y t)) t
  let V := fun Y t => (U Y t 0,U Y t 2)
  letI := ringMeasure_isFiniteMeasure α χ n hp hα
  have hA := ringMeasure_ae_mem_upperRing α χ n
  obtain ⟨C,hC⟩ := ringMeasure_le_smul_volume χ n hp hα
  obtain ⟨c,hc,hsep⟩ := meridionalFlow_uniform_separation he hf hI
  obtain ⟨M,hM⟩ := he.uniform_velocity_bounds isCompact_Icc hI
  have hpos (Y) (hY : Y ∈ A) (t) (ht : t ∈ Icc 0 b) :=
    meridionalFlow_positive_quadrant he hn hf hI hplane ht hY.1 hY.2.1
  have hK := (isCompact_upperRing χ n hp hα).prod (isCompact_Icc (a := 0) (b := b))
  have hcont : ContinuousOn (fun q : Plane × ℝ => (φ q.1 q.2).1) (A ×ˢ Icc 0 b) :=
    ((meridionalFlow_joint_continuous he hf hI).mono (prod_mono (subset_univ _) Subset.rfl)).fst
  obtain ⟨R,hR⟩ := hK.exists_bound_of_continuousOn hcont
  have hlower : ∃ e : ℝ, 0 < e ∧ ∀ Y ∈ A, ∀ t ∈ Icc 0 b, e ≤ (φ Y t).1 := by
    by_cases hA' : A.Nonempty
    · obtain ⟨Y₀,hY₀⟩ := hA'
      obtain ⟨q,hq,hmin⟩ := hK.exists_isMinOn ⟨(Y₀,s),hY₀,Ioo_subset_Icc_self hs⟩ hcont
      exact ⟨(φ q.1 q.2).1,(hpos q.1 hq.1 q.2 hq.2).1,fun Y hY t ht => hmin (a := (Y,t)) ⟨hY,ht⟩⟩
    · exact ⟨1,one_pos,fun Y hY => (hA' ⟨Y,hY⟩).elim⟩
  obtain ⟨e,he₀,hle⟩ := hlower
  have hcontφ (t : ℝ) (ht : t ∈ Icc 0 b) := (hf.2.1 t (hI ht)).continuous
  have hV (t : ℝ) (ht : t ∈ Icc 0 b) : Measurable (V · t) := by
    have hU : Continuous (U · t) :=
      (he.space_regular t (hI ht)).1.1.continuous.comp (meridionalEmbedding.continuous.comp (hcontφ t ht))
    exact (((PiLp.continuous_apply 2 _ (0 : Fin 3)).comp hU).prodMk
      ((PiLp.continuous_apply 2 _ (2 : Fin 3)).comp hU)).measurable
  have hVbound (Y : Plane) (t : ℝ) (ht : t ∈ Icc 0 b) : ‖V Y t‖ ≤ M := by
    rw [Prod.norm_def, max_le_iff]
    exact ⟨(PiLp.norm_apply_le _ _).trans ((hM t ht).1 _),
      (PiLp.norm_apply_le _ _).trans ((hM t ht).1 _)⟩
  have hder (Y : Plane) (t : ℝ) (ht : t ∈ Ioo 0 b) : HasDerivAt (φ Y) (V Y t) t := by
    have hh := (hf.2.2 t (hI (Ioo_subset_Icc_self ht)) Y).hasDerivAt
      (mem_of_superset (Icc_mem_nhds ht.1 ht.2) hI)
    simpa [U,V,meridionalEmbedding_coords] using hh
  exact ringGreenEnergy_hasDerivAt (φ := φ) (V := V) hC hA hs hc he₀ M.coe_nonneg
    (fun t ht => (hcontφ t ht).measurable) hV
    (fun Y hY t ht => ⟨hle Y hY t ht,(hpos Y hY t ht).2⟩)
    (fun Y hY t ht => (le_abs_self _).trans (hR (Y,t) ⟨hY,ht⟩))
    (fun t ht Y _ Z _ => hsep t ht Y Z) (fun Y _ t ht => hVbound Y t ht)
    (fun Y _ t ht => hder Y t ht)

/-- The ring's own reflected Biot–Savart velocity cancels in the first
variation. The remaining term contracts the ring velocity against the
full Euler velocity minus the ring velocity. -/
theorem euler_ringGreenEnergy_hasDerivAt_without_self {α b s : ℝ} (χ : RingCutoff)
    (hp : 0 < α) (hα : α < 1/3) (n : ℕ) {I : Set ℝ} {u₀ : Space → Space}
    {u : Space → ℝ → Space} {p : Space → ℝ → ℝ} {φ : Plane → ℝ → Plane}
    (he : ClassicalEulerOn α I u₀ u p) (hn : NoSwirlOn I u) (hf : IsMeridionalFlowOn I u φ)
    (hI : Icc 0 b ⊆ I) (hs : s ∈ Ioo 0 b)
    (hplane : ∀ t ∈ Icc 0 b, ∀ r : ℝ, u (meridionalEmbedding (r,0)) t 2 = 0)
    {q : ℝ → ℝ → ℝ} (hq : Continuous (azimuthalVorticity q))
    (hsp : HasCompactSupport (azimuthalVorticity q)) (ho : ∀ r z, q r (-z) = -q r z)
    (ht : ∀ Y ∈ upperRing α χ n, q (φ Y s).1 (φ Y s).2 =
      (φ Y s).1/Y.1*initialVorticity α χ Y.1 Y.2) :
    let μ := ringMeasure α χ n
    let X := fun Y => meridionalEmbedding (φ Y s)
    let W := fun Y => transportedRingVelocity α χ (φ · s) q n (X Y)
    let V := fun Y => u (X Y) s - W Y
    Integrable (fun Y => (φ Y s).1*(-W Y 2*V Y 0+W Y 0*V Y 2)) μ ∧
      HasDerivAt (ringGreenEnergy μ φ)
        (4*Real.pi*(∫ Y, (φ Y s).1*(-W Y 2*V Y 0+W Y 0*V Y 2) ∂μ)) s := by
  let μ := ringMeasure α χ n
  let X := fun Y => meridionalEmbedding (φ Y s)
  let W := fun Y => transportedRingVelocity α χ (φ · s) q n (X Y)
  let V := fun Y => u (X Y) s-W Y
  let F := fun Y Z => greenSpatialD (φ Y s) (φ Z s) (u (X Y) s 0,u (X Y) s 2)
  let H := fun Y => (φ Y s).1*(-W Y 2*V Y 0+W Y 0*V Y 2)
  letI := ringMeasure_isFiniteMeasure α χ n hp hα
  have hs' := Ioo_subset_Icc_self hs
  have hφ := hf.2.1 s (hI hs')
  obtain ⟨c,hc,hsep⟩ := meridionalFlow_uniform_separation he hf hI
  obtain ⟨hFin,hder⟩ := euler_ringGreenEnergy_hasDerivAt χ hp hα n he hn hf hI hs hplane
  have hid := transportedRingVelocity_greenSpatialD_eq χ hp hα n hq hsp ho hφ.continuous
    (fun Y _ => hφ.differentiable one_ne_zero Y)
    (fun _ hY => meridionalFlow_positive_quadrant he hn hf hI hplane hs' hY.1 hY.2.1)
    (fun Y _ => euler_meridional_volume he hn hf hI Y hs') ht hc
    (fun Y _ Z _ => hsep s hs' Y Z)
  have heq : (fun Y => ∫ Z, F Y Z ∂μ) =ᵐ[μ] H := by
    filter_upwards [hid] with Y hY
    change (∫ Z, greenSpatialD (φ Y s) (φ Z s) (u (X Y) s 0,u (X Y) s 2) ∂μ) = H Y
    rw [hY.2 (u (X Y) s 0,u (X Y) s 2)]
    change (φ Y s).1*(-W Y 2*u (X Y) s 0+W Y 0*u (X Y) s 2) = H Y
    dsimp only [H,V,PiLp.sub_apply]
    ring
  have hFin' : Integrable (fun q : Plane × Plane => F q.1 q.2) (μ.prod μ) := hFin
  have hIn := hFin'.integral_prod_left
  refine ⟨hIn.congr heq,?_⟩
  have hEq := integral_congr_ae heq
  change HasDerivAt (ringGreenEnergy μ φ) (4*Real.pi*(∫ Y, ∫ Z, F Y Z ∂μ ∂μ)) s at hder
  rw [hEq] at hder
  exact hder

/-- The moving Green energy is continuous up to both ends of the slab. -/
theorem ringGreenEnergy_continuousOn {μ : Measure Plane} [IsFiniteMeasure μ]
    {C : ℝ≥0} (hμ : μ ≤ (C : ℝ≥0∞) • volume) {A : Set Plane} (hA : ∀ᵐ Y ∂μ, Y ∈ A)
    {φ : Plane → ℝ → Plane} {b c R : ℝ} (hc : 0 < c)
    (hφ : ∀ t ∈ Icc 0 b, Measurable (φ · t))
    (hcont : ∀ Y ∈ A, ContinuousOn (φ Y) (Icc 0 b))
    (hpos : ∀ Y ∈ A, ∀ t ∈ Icc 0 b, 0 < (φ Y t).1 ∧ 0 < (φ Y t).2)
    (hR : ∀ Y ∈ A, ∀ t ∈ Icc 0 b, (φ Y t).1 ≤ R)
    (hsep : ∀ t ∈ Icc 0 b, ∀ Y ∈ A, ∀ Z ∈ A, c*‖Y-Z‖ ≤ ‖φ Y t-φ Z t‖) :
    ContinuousOn (ringGreenEnergy μ φ) (Icc 0 b) := by
  let ν := μ.prod μ
  let F := fun (t : ℝ) (q : Plane × Plane) => meridionalGreen (φ q.1 t) (φ q.2 t)
  have hF (t : ℝ) (ht : t ∈ Icc 0 b) : Measurable (F t) :=
    measurable_meridionalGreen.comp (((hφ t ht).comp measurable_fst).prodMk ((hφ t ht).comp measurable_snd))
  have hpair : ∀ᵐ q ∂ν, q.1 ∈ A ∧ q.2 ∈ A ∧ q.1 ≠ q.2 := by
    filter_upwards [quasiMeasurePreserving_fst.ae hA,quasiMeasurePreserving_snd.ae hA,ae_label_pair_ne hμ]
      with q h₁ h₂ h₃
    exact ⟨h₁,h₂,h₃⟩
  have hneq (q : Plane × Plane) (h₁ : q.1 ∈ A) (h₂ : q.2 ∈ A) (hne : q.1 ≠ q.2)
      (t : ℝ) (ht : t ∈ Icc 0 b) : φ q.1 t ≠ φ q.2 t := by
    intro heq
    have h := hsep t ht q.1 h₁ q.2 h₂
    rw [heq, sub_self, norm_zero] at h
    exact (mul_pos hc (norm_pos_iff.mpr (sub_ne_zero.mpr hne))).not_ge h
  have hdom (t : ℝ) (ht : t ∈ Icc 0 b) :
      ∀ᵐ q ∂ν, ‖F t q‖ ≤ (R^2/c)*‖q.1-q.2‖⁻¹ := by
    refine hpair.mono fun q hq => ?_
    let x := φ q.1 t
    let y := φ q.2 t
    have hx := hpos q.1 hq.1 t ht
    have hy := hpos q.2 hq.2.1 t ht
    have hrad : x.1*y.1 ≤ R^2 := by
      rw [pow_two]
      exact mul_le_mul (hR q.1 hq.1 t ht) (hR q.2 hq.2.1 t ht) hy.1.le (hx.1.le.trans (hR q.1 hq.1 t ht))
    have hn : 0 < c*‖q.1-q.2‖ := mul_pos hc (norm_pos_iff.mpr (sub_ne_zero.mpr hq.2.2))
    have hd : c*‖q.1-q.2‖ ≤ meridionalRadius (x-y) := by
      refine (hsep t ht q.1 hq.1 q.2 hq.2.1).trans ?_
      refine (sq_le_sq₀ (norm_nonneg _) (show 0 ≤ meridionalRadius (x-y) from norm_nonneg _)).mp ?_
      rw [meridionalRadius_sq]
      exact norm_plane_sq_le _
    change |meridionalGreen x y| ≤ _
    calc
      _ ≤ x.1*y.1*(meridionalRadius (x-y))⁻¹ :=
        abs_green_le_inverse_dist hx.1 hx.2 hy.1 hy.2 (hneq q hq.1 hq.2.1 hq.2.2 t ht)
      _ ≤ R^2*(c*‖q.1-q.2‖)⁻¹ := mul_le_mul hrad
        ((inv_le_inv₀ (hn.trans_le hd) hn).mpr hd) (inv_nonneg.mpr (norm_nonneg _)) (sq_nonneg _)
      _ = _ := by rw [mul_inv,div_eq_mul_inv,mul_assoc]
  have hinv := (integrable_inverseLabelDistance hμ).const_mul (R^2/c)
  have hJ : ContinuousOn (fun t => ∫ q, F t q ∂ν) (Icc 0 b) := by
    refine continuousOn_of_dominated (fun t ht => (hF t ht).aestronglyMeasurable) hdom hinv ?_
    refine hpair.mono fun q hq t ht => ?_
    have h := meridionalGreen_hasFDerivAt_pair (hpos q.1 hq.1 t ht)
      (hpos q.2 hq.2.1 t ht) (hneq q hq.1 hq.2.1 hq.2.2 t ht)
    have hG : ContinuousAt (fun w : Plane × Plane => meridionalGreen w.1 w.2) (φ q.1 t,φ q.2 t) :=
      h.continuousAt
    have hm := ((hcont q.1 hq.1).prodMk (hcont q.2 hq.2.1)) t ht
    change ContinuousWithinAt ((fun w : Plane × Plane => meridionalGreen w.1 w.2) ∘
      (fun τ : ℝ => (φ q.1 τ,φ q.2 τ))) (Icc 0 b) t
    exact hG.comp_continuousWithinAt_of_eq hm rfl
  have hscaled : ContinuousOn (fun t => 2*Real.pi*(∫ q, F t q ∂ν)) (Icc 0 b) :=
    continuousOn_const.mul hJ
  refine hscaled.congr fun t ht => ?_
  rw [ringGreenEnergy,integral_prod _ (hinv.mono' (hF t ht).aestronglyMeasurable (hdom t ht))]

/-- The Green energy of an actual Euler ring is continuous on its closed classical slab. -/
theorem euler_ringGreenEnergy_continuousOn {α b : ℝ} (χ : RingCutoff)
    (hp : 0 < α) (hα : α < 1/3) (n : ℕ) {I : Set ℝ} {u₀ : Space → Space}
    {u : Space → ℝ → Space} {p : Space → ℝ → ℝ} {φ : Plane → ℝ → Plane}
    (he : ClassicalEulerOn α I u₀ u p) (hn : NoSwirlOn I u) (hf : IsMeridionalFlowOn I u φ)
    (hI : Icc 0 b ⊆ I) (hplane : ∀ t ∈ Icc 0 b, ∀ r : ℝ, u (meridionalEmbedding (r,0)) t 2 = 0) :
    ContinuousOn (ringGreenEnergy (ringMeasure α χ n) φ) (Icc 0 b) := by
  letI := ringMeasure_isFiniteMeasure α χ n hp hα
  obtain ⟨C,hC⟩ := ringMeasure_le_smul_volume χ n hp hα
  obtain ⟨c,hc,hsep⟩ := meridionalFlow_uniform_separation he hf hI
  have hK := (isCompact_upperRing χ n hp hα).prod (isCompact_Icc (a := 0) (b := b))
  have hcont := meridionalFlow_joint_continuous he hf hI
  obtain ⟨R,hR⟩ := hK.exists_bound_of_continuousOn
    (hcont.mono (prod_mono (subset_univ _) Subset.rfl)).fst
  exact ringGreenEnergy_continuousOn hC (ringMeasure_ae_mem_upperRing α χ n) hc
    (fun t ht => (hf.2.1 t (hI ht)).continuous.measurable)
    (fun Y _ => hcont.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ ht => ⟨mem_univ Y,ht⟩))
    (fun Y hY _ ht => meridionalFlow_positive_quadrant he hn hf hI hplane ht hY.1 hY.2.1)
    (fun Y hY t ht => (le_abs_self _).trans (hR (Y,t) ⟨hY,ht⟩))
    (fun t ht Y _ Z _ => hsep t ht Y Z)

/-- The ring energy is continuous on the closed slab and satisfies the
variation formula with the Biot–Savart velocity of the odd vorticity profile. -/
theorem euler_ringGreenEnergy_evolution {α b : ℝ} (χ : RingCutoff)
    (hp : 0 < α) (hα : α < 1/3) (n : ℕ) {I : Set ℝ} {u₀ : Space → Space}
    {u : Space → ℝ → Space} {p : Space → ℝ → ℝ} {φ : Plane → ℝ → Plane}
    (he : ClassicalEulerOn α I u₀ u p) (hn : NoSwirlOn I u) (hf : IsMeridionalFlowOn I u φ)
    (hI : Icc 0 b ⊆ I) {q : ℝ → ℝ → ℝ → ℝ}
    (hrep : ∀ t ∈ Icc 0 b, (u · t) = fun x => (4*Real.pi)⁻¹ • ∫ y, biotIntegrand (azimuthalVorticity (q t)) x y)
    (hq : ∀ t ∈ Icc 0 b, Continuous (azimuthalVorticity (q t)) ∧
      HasCompactSupport (azimuthalVorticity (q t)) ∧ ∀ r z, q t r (-z) = -q t r z)
    (ht : ∀ t ∈ Icc 0 b, ∀ Y ∈ upperRing α χ n, q t (φ Y t).1 (φ Y t).2 =
      (φ Y t).1/Y.1*initialVorticity α χ Y.1 Y.2) :
    let μ := ringMeasure α χ n
    let E := ringGreenEnergy μ φ
    let X := fun t Y => meridionalEmbedding (φ Y t)
    let W := fun t Y => transportedRingVelocity α χ (φ · t) (q t) n (X t Y)
    let V := fun t Y => u (X t Y) t-W t Y
    let D := fun t Y => (φ Y t).1*(-W t Y 2*V t Y 0+W t Y 0*V t Y 2)
    ContinuousOn E (Icc 0 b) ∧ ∀ s ∈ Ioo 0 b, Integrable (D s) μ ∧
      HasDerivAt E (4*Real.pi*(∫ Y, D s Y ∂μ)) s := by
  have hplane (t : ℝ) (hti : t ∈ Icc 0 b) (r : ℝ) : u (meridionalEmbedding (r,0)) t 2 = 0 := by
    change (u · t) _ 2 = 0
    rw [hrep t hti]
    obtain ⟨hq₁,hq₂,hq₃⟩ := hq t hti
    exact biotSavart_equatorial_zero hq₁ hq₂ hq₃ r
  refine ⟨euler_ringGreenEnergy_continuousOn χ hp hα n he hn hf hI hplane,fun s hs => ?_⟩
  have hsi := Ioo_subset_Icc_self hs
  obtain ⟨hq₁,hq₂,hq₃⟩ := hq s hsi
  exact euler_ringGreenEnergy_hasDerivAt_without_self χ hp hα n he hn hf hI hs hplane hq₁ hq₂ hq₃ (ht s hsi)

end
end EulerBlowup
