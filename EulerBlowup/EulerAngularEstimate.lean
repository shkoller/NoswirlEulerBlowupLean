import EulerBlowup.GreenInnerBall
import EulerBlowup.GreenNearPotential
import EulerBlowup.GreenMultiplier
import EulerBlowup.ConeMass
import EulerBlowup.AngularTransport

/-! The angular transport estimate for the velocity of one reflected vortex ring. -/
namespace EulerBlowup
open Set Filter MeasureTheory MeasureTheory.Measure
open scoped ENNReal NNReal
noncomputable section
local notation "Plane" => ℝ × ℝ

private theorem cone_potential {α B s ζ Q : ℝ} (χ : RingCutoff) (hp : 0 < α)
    (hα : α < 1/3) (n : ℕ) {I : Set ℝ} {u₀ : Space → Space} {u : Space → ℝ → Space}
    {p : Space → ℝ → ℝ} {φ : Plane → ℝ → Plane} (he : ClassicalEulerOn α I u₀ u p)
    (hn : NoSwirlOn I u) (hf : IsMeridionalFlowOn I u φ) (hI : Icc 0 B ⊆ I) (hs : s ∈ Icc 0 B)
    (hplane : ∀ t ∈ Icc 0 B, ∀ r : ℝ, u (meridionalEmbedding (r,0)) t 2 = 0)
    (hQ : 0 ≤ Q) (hbound : ∀ Y ∈ upperRing α χ n, -initialVorticity α χ Y.1 Y.2/Y.1 ≤ Q)
    {x : Plane} (hr : 0 < x.1) (hz : 0 < x.2) (hl : 2*x.2 ≤ x.1) (hu : x.1 ≤ 4*x.2)
    (hζ : 0 < ζ) (hiG : Integrable (fun y => meridionalGreen x (φ y s)) (ringMeasure α χ n)) :
    let μ := ringMeasure α χ n
    (∫ y, meridionalGreen x (φ y s) ∂μ)/meridionalRadius x ≤ 59000*(Q*ζ^3+
      ζ^(-(1/2:ℝ))*Real.sqrt (2*Real.pi*(∫ Y, ∫ Y', meridionalGreen (φ Y s) (φ Y' s) ∂μ ∂μ))) := by
  let μ := ringMeasure α χ n
  let b := meridionalRadius x
  let E := Real.sqrt (2*Real.pi*(∫ Y, ∫ Y', meridionalGreen (φ Y s) (φ Y' s) ∂μ ∂μ))
  have hterm : 0 ≤ ζ^(-(1/2:ℝ))*E := mul_nonneg (Real.rpow_nonneg hζ.le _) (Real.sqrt_nonneg _)
  have hsource : 0 ≤ Q*ζ^3 := by positivity
  change (∫ y, meridionalGreen x (φ y s) ∂μ)/b ≤ 59000*(Q*ζ^3+ζ^(-(1/2:ℝ))*E)
  rcases le_total b (ζ/2) with hx|hx
  · have h := euler_green_small_radius χ hp hα n he hn hf hI hs hplane hQ hbound hr hz hl hζ hx hiG
    change (∫ y, meridionalGreen x (φ y s)/b ∂μ) ≤ 16*Q*ζ^3+5103*ζ^(-(1/2:ℝ))*E at h
    rw [integral_div] at h
    linarith only [h,hsource,hterm]
  · let S := {y | meridionalRadius (x-φ y s) < b/5}
    have hS : MeasurableSet S := measurableSet_lt (continuous_meridionalRadius.comp
        (continuous_const.sub (hf.2.1 _ (hI hs)).continuous)).measurable measurable_const
    have hN := (euler_ring_near_potential_le χ hp hα n he hn hf hI hs hplane hQ hbound hz hl hu hζ hx).2
    have hF := euler_ring_far_potential_strong_le χ hp hα n he hn hf hI hs hplane hz hl hζ hx
    have hSc : Sᶜ = {y | b/5 ≤ meridionalRadius (x-φ y s)} := by ext; simp [S]
    change b⁻¹*(∫ y in S, meridionalGreen x (φ y s) ∂μ) ≤ Real.pi/40*Q*ζ^3 + 1100*ζ^(-(1/2:ℝ))*E at hN
    change b⁻¹*(∫ y in _, meridionalGreen x (φ y s) ∂μ) ≤ (21/4:ℝ)*6^5*Real.sqrt 2*ζ^(-(1/2:ℝ))*E at hF
    rw [← hSc] at hF
    rw [← integral_add_compl hS hiG,div_eq_inv_mul,mul_add]
    have hπ := mul_le_mul_of_nonneg_right (show Real.pi/40 ≤ 59000 by linarith only [Real.pi_lt_four]) hsource
    nlinarith only [hN,hF,hπ,mul_le_mul_of_nonneg_right green_far_potential_step_two_margin.le hterm]

private lemma angularMultiplier_eq_radius_mul {δ : ℝ} (hδ : 0 < δ) {x : Plane}
    (hr : 0 < x.1) (hz : 0 < x.2) (hmin : δ ≤ meridionalRadius x) :
    angularMultiplier (x.1/x.2)/x.2^2 = x.1*greenFluxMultiplier δ x := by
  by_cases h : 2*x.2 ≤ x.1 ∧ x.1 ≤ 4*x.2
  · have hm : x ∈ greenFluxCone δ := ⟨hr,hz,h.1,h.2,by linarith⟩
    have hm' : 1 ≤ (4*meridionalRadius x^2-δ^2)/(3*δ^2) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith only [pow_le_pow_left₀ hδ.le hmin 2]
    have hleft := (le_div_iff₀ hz).mpr h.1
    have hright := (div_le_iff₀ hz).mpr h.2
    rw [greenFluxMultiplier,if_pos hm,min_eq_left (hm'.trans (le_max_right _ _)),one_mul,
      angularMultiplier,max_eq_right (mul_nonneg (sub_nonneg.mpr hleft) (sub_nonneg.mpr hright))]
    field_simp
  · have hm : x ∉ greenFluxCone δ := fun h' => h ⟨h'.2.2.1,h'.2.2.2.1⟩
    have hab : (x.1/x.2-2)*(4-x.1/x.2) ≤ 0 := by
      rcases lt_or_ge x.1 (2*x.2) with h'|h'
      · have H := (div_lt_iff₀ hz).mpr h'
        exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
      · have H := (lt_div_iff₀ hz).mpr (lt_of_not_ge (fun hu => h ⟨h',hu⟩))
        exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    simp [greenFluxMultiplier,hm,angularMultiplier,max_eq_left hab]

/-- The self-induced part of the angular derivative for the actual ring velocity.
Compactness at the fixed classical time permits removing the auxiliary cutoff
before estimating the Green potential. The constant is independent of that cutoff. -/
theorem euler_ring_angular_estimate {α B s ζ Q : ℝ} (χ : RingCutoff) (hp : 0 < α)
    (hα : α < 1/3) (n : ℕ) {I : Set ℝ} {u₀ : Space → Space} {u : Space → ℝ → Space}
    {p : Space → ℝ → ℝ} {φ : Plane → ℝ → Plane} (he : ClassicalEulerOn α I u₀ u p)
    (hn : NoSwirlOn I u) (hf : IsMeridionalFlowOn I u φ) (hI : Icc 0 B ⊆ I) (hs : s ∈ Icc 0 B)
    (hplane : ∀ t ∈ Icc 0 B, ∀ r : ℝ, u (meridionalEmbedding (r,0)) t 2 = 0)
    {q : ℝ → ℝ → ℝ} (hq : Continuous (azimuthalVorticity q)) (hsp : HasCompactSupport (azimuthalVorticity q))
    (ho : ∀ r z, q r (-z) = -q r z)
    (ht : ∀ Y ∈ upperRing α χ n, q (φ Y s).1 (φ Y s).2 = (φ Y s).1/Y.1 * initialVorticity α χ Y.1 Y.2)
    (hQ : 0 ≤ Q) (hbound : ∀ Y ∈ upperRing α χ n, -initialVorticity α χ Y.1 Y.2/Y.1 ≤ Q)
    (hζ : 0 < ζ) :
    let μ := ringMeasure α χ n
    let v := fun Y => transportedRingVelocity α χ (φ · s) q n (meridionalEmbedding (φ Y s))
    |∫ y, angularMultiplier ((φ y s).1/(φ y s).2) *
      (((φ y s).2*v y 0-(φ y s).1*v y 2)/(φ y s).2^2) ∂μ| ≤
      1400000000*(-labelStrain (ringMeasure α χ) φ n s/2)*
      (ζ^3*Q+ζ^(-(1/2:ℝ))*Real.sqrt (2*Real.pi*(∫ Y, ∫ Y', meridionalGreen (φ Y s) (φ Y' s) ∂μ ∂μ))) := by
  let A := upperRing α χ n
  let μ := ringMeasure α χ n
  letI := ringMeasure_isFiniteMeasure α χ n hp hα
  let Φ := (φ · s)
  let v := fun Y => transportedRingVelocity α χ Φ q n (meridionalEmbedding (Φ Y))
  let K := fun Y => halfAxialKernel (Φ Y)
  let P := fun Y => ∫ Y', meridionalGreen (Φ Y) (Φ Y') ∂μ
  let E := Real.sqrt (2*Real.pi*(∫ Y, P Y ∂μ))
  let H := Q*ζ^3 + ζ^(-(1/2:ℝ))*E
  have hH : 0 ≤ H := add_nonneg (by positivity) (mul_nonneg (Real.rpow_nonneg hζ.le _) (Real.sqrt_nonneg _))
  have hφ : Continuous Φ := (hf.2.1 s (hI hs)).continuous
  have hpos (y) (hy : y ∈ A) := meridionalFlow_positive_quadrant he hn hf hI hplane hs hy.1 hy.2.1
  have hb (y) (hy : y ∈ A) : 0 < meridionalRadius (Φ y) := meridionalRadius_pos
    (fun h => (hpos y hy).1.ne' (by change (Φ y).1=0; simp [h]))
  have hmem := ringMeasure_ae_mem_upperRing α χ n
  have hA := isCompact_upperRing χ n hp hα
  obtain ⟨δ,hδ,hmin⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ A, δ ≤ meridionalRadius (Φ y) := by
    by_cases ha : A.Nonempty
    · obtain ⟨z,hz,hm⟩ := hA.exists_isMinOn ha (continuous_meridionalRadius.comp hφ).continuousOn
      exact ⟨_,hb z hz,fun y hy => hm hy⟩
    · exact ⟨1,zero_lt_one,fun y hy => False.elim (ha ⟨y,hy⟩)⟩
  let C := Φ ⁻¹' greenFluxCone δ
  have hC : MeasurableSet C := (measurableSet_greenFluxCone δ).preimage hφ.measurable
  have hflux := euler_truncated_angular_flux χ hp hα he hn hf hI hplane hs hq hsp ho n ht hδ
  obtain ⟨c,hc,hsep⟩ := meridionalFlow_uniform_separation he hf hI
  obtain ⟨D,hD⟩ := ringMeasure_le_smul_volume χ n hp hα
  obtain ⟨R,hR⟩ := hA.exists_bound_of_continuousOn (continuous_fst.comp hφ).continuousOn
  have hg := integrable_meridionalGreen_of_label_separation hD hmem hφ.measurable hc hpos
    (fun y hy => (le_abs_self _).trans (hR y hy)) (fun y _ y' _ => hsep s hs y y')
  have hnnp : ∀ᵐ a ∂μ.prod μ, 0 ≤ meridionalGreen (Φ a.1) (Φ a.2) := by
    filter_upwards [quasiMeasurePreserving_fst.ae hmem,quasiMeasurePreserving_snd.ae hmem,ae_label_pair_ne hD] with a h1 h2 hne
    apply (meridionalGreen_pos (hpos _ h1).1 (hpos _ h1).2 (hpos _ h2).1 (hpos _ h2).2 ?_).le
    intro h
    have H := hsep s hs a.1 a.2
    change _ ≤ ‖Φ a.1 - Φ a.2‖ at H
    change Φ a.1 = Φ a.2 at h
    rw [h,sub_self,norm_zero] at H
    exact (mul_pos hc (norm_pos_iff.mpr (sub_ne_zero.mpr hne))).not_ge H
  have hP : ∀ᵐ y ∂μ, 0 ≤ P y := (ae_ae_of_ae_prod hnnp).mono fun _ => integral_nonneg_of_ae
  have hK : Integrable K μ := by
    simpa only [K,halfAxialKernel_eq_axialKernel,div_eq_mul_inv] using
      (transportedRing_label_kernel_integrable χ hp hα n hφ.continuousOn (fun y hy => (hpos y hy).2)).mul_const ((2:ℝ)⁻¹)
  have hK₀ : ∀ᵐ y ∂μ, 0 ≤ K y := hmem.mono fun y hy => by
    have h := (hpos y hy).2
    change 0 < (Φ y).2 at h
    unfold K halfAxialKernel; positivity [show 0 ≤ meridionalRadius (Φ y) from norm_nonneg _]
  have hi : (∫ y in C, (meridionalRadius (Φ y)^3)⁻¹*P y ∂μ) ≤
      (3*59000*H)*(∫ y, K y ∂μ) := by
    have hi' := (hK.const_mul (3*59000*H))
    rw [← integral_const_mul]
    apply le_trans _ (setIntegral_le_integral (s := C) hi' (hK₀.mono fun _ h => mul_nonneg (by positivity) h))
    apply integral_mono_of_nonneg ((ae_restrict_of_ae hP).mono fun y hy => mul_nonneg (by positivity [show 0 ≤ meridionalRadius (Φ y) from norm_nonneg _]) hy) hi'.integrableOn
    filter_upwards [ae_restrict_mem hC,ae_restrict_of_ae hmem,ae_restrict_of_ae hg.prod_right_ae] with y hy ha hint
    obtain ⟨hr,hz,hl,hu,_⟩ := show Φ y ∈ greenFluxCone δ from hy
    have hbound' := cone_potential χ hp hα n he hn hf hI hs hplane hQ hbound hr hz hl hu hζ hint
    have hpoint := one_le_halfAxialKernel_mul_sq hz hl hu
    let b := meridionalRadius (Φ y)
    have hbp : 0 < b := hb y ha
    change P y/b ≤ 59000*H at hbound'
    change 1 ≤ 3*b^2*K y at hpoint
    change (b^3)⁻¹*P y ≤ 3*59000*H*K y
    have hz' : (b^2)⁻¹ ≤ 3*K y := by
      rw [← one_div,div_le_iff₀ (sq_pos_of_pos hbp)]
      nlinarith only [hpoint]
    calc
      _ = (P y/b)*(b^2)⁻¹ := by field_simp
      _ ≤ (59000*H)*(3*K y) := mul_le_mul hbound' hz' (by positivity) (by positivity)
      _ = _ := by ring
  have heq : (∫ y, angularMultiplier ((Φ y).1/(Φ y).2) * (((Φ y).2*v y 0-(Φ y).1*v y 2)/(Φ y).2^2) ∂μ) =
      ∫ y, (Φ y).1*greenFluxMultiplier δ (Φ y)*((Φ y).2*v y 0-(Φ y).1*v y 2) ∂μ := by
    apply integral_congr_ae
    filter_upwards [hmem] with y hy
    rw [show angularMultiplier ((Φ y).1/(Φ y).2)*(((Φ y).2*v y 0-(Φ y).1*v y 2)/(Φ y).2^2) =
        (angularMultiplier ((Φ y).1/(Φ y).2)/(Φ y).2^2)*((Φ y).2*v y 0-(Φ y).1*v y 2) by ring,
      angularMultiplier_eq_radius_mul hδ (hpos y hy).1 (hpos y hy).2 (hmin y hy)]
  have hmass : (∫ y, K y ∂μ) = -labelStrain (ringMeasure α χ) φ n s/2 := by
    simp only [K,Φ,halfAxialKernel_eq_axialKernel,labelStrain,μ,neg_neg,integral_div]
  change |∫ y, angularMultiplier ((Φ y).1/(Φ y).2)*(((Φ y).2*v y 0-(Φ y).1*v y 2)/(Φ y).2^2) ∂μ| ≤ _
  rw [heq,← hmass]
  apply hflux.trans ((mul_le_mul_of_nonneg_left hi (by norm_num)).trans ?_)
  change _ ≤ 1400000000*(∫ y, K y ∂μ)*(ζ^3*Q+ζ^(-(1/2:ℝ))*E)
  rw [mul_comm (ζ^3) Q]
  change _ ≤ 1400000000*(∫ y, K y ∂μ)*H
  nlinarith only [mul_nonneg (integral_nonneg_of_ae hK₀) hH]

/-- Both ends of the closed time slab are allowed in the clock identity. -/
theorem log_adjacent_ringClock_hasDerivWithinAt_Icc {W : ℕ → ℝ → ℝ} {k : ℕ} {b s : ℝ}
    (hW : ContinuousOn (W k) (Icc 0 b)) (hs : s ∈ Icc 0 b) :
    HasDerivWithinAt (fun t => Real.log (ringClock W (k+1) t/ringClock W k t))
      (W k s/2) (Icc 0 b) s := by
  simp only [log_adjacent_ringClock]
  exact (derivative_of_primitive_on_slab hs hW).div_const 2

/-- The specific-vorticity supremum of a vortex ring and the derivative of its
adjacent clock quotient give the formulation used in Step 5a, including time zero. -/
theorem euler_ring_angular_clock_bound {α B s ζ : ℝ} (χ : RingCutoff) (hp : 0 < α)
    (hα : α < 1/3) (n : ℕ) {I : Set ℝ} {u₀ : Space → Space} {u : Space → ℝ → Space}
    {p : Space → ℝ → ℝ} {φ : Plane → ℝ → Plane} (he : ClassicalEulerOn α I u₀ u p)
    (hn : NoSwirlOn I u) (hf : IsMeridionalFlowOn I u φ) (hI : Icc 0 B ⊆ I) (hs : s ∈ Icc 0 B)
    (hB : 0 < B) (hplane : ∀ t ∈ Icc 0 B, ∀ r : ℝ, u (meridionalEmbedding (r,0)) t 2 = 0)
    {q : ℝ → ℝ → ℝ} (hq : Continuous (azimuthalVorticity q)) (hsp : HasCompactSupport (azimuthalVorticity q))
    (ho : ∀ r z, q r (-z) = -q r z)
    (ht : ∀ Y ∈ upperRing α χ n, q (φ Y s).1 (φ Y s).2 = (φ Y s).1/Y.1 * initialVorticity α χ Y.1 Y.2)
    (hζ : 0 < ζ) :
    let μ := ringMeasure α χ n
    let W := labelStrain (ringMeasure α χ) φ
    let Q := sSup ((fun Y : Plane => -initialVorticity α χ Y.1 Y.2/Y.1) '' upperRing α χ n)
    let v := fun y => transportedRingVelocity α χ (φ · s) q n (meridionalEmbedding (φ y s))
    |∫ y, angularMultiplier ((φ y s).1/(φ y s).2) * (((φ y s).2*v y 0-(φ y s).1*v y 2)/(φ y s).2^2) ∂μ| ≤
      1400000000*(-derivWithin (fun t => Real.log (ringClock W (n+1) t/ringClock W n t)) (Icc 0 B) s)*
        (ζ^3*Q+ζ^(-(1/2:ℝ))*Real.sqrt (2*Real.pi*(∫ Y, ∫ Y', meridionalGreen (φ Y s) (φ Y' s) ∂μ ∂μ))) := by
  let v := fun y : Plane => -initialVorticity α χ y.1 y.2/y.1
  let A := upperRing α χ n
  let Q := sSup (v '' A)
  have hb : BddAbove (v '' A) := ⟨initialR α n^(α-1),forall_mem_image.mpr fun y hy =>
    (div_le_iff₀ (show 0 < y.1 from hy.1)).mpr ((ringSourceDensity_eq_neg_initialVorticity hp hα hy) ▸
      ringSourceDensity_le_specific χ hp hα hy)⟩
  have hbound (y) (hy : y ∈ A) : v y ≤ Q := le_csSup hb (mem_image_of_mem _ hy)
  have hQ : 0 ≤ Q := by
    by_cases h : A.Nonempty
    · obtain ⟨y,hy⟩ := h
      apply le_trans _ (hbound y hy)
      dsimp only [v]; rw [← ringSourceDensity_eq_neg_initialVorticity hp hα hy]
      exact div_nonneg (ringSourceDensity_nonneg hy) (show 0 < y.1 from hy.1).le
    · simp [Q,not_nonempty_iff_eq_empty.mp h,Real.sSup_empty]
  have hc := (labelStrain_continuousOn_interval χ hp hα n (meridionalFlow_joint_continuous he hf hI)
      (fun y hr hz t h => (meridionalFlow_positive_quadrant he hn hf hI hplane h hr hz).2)).2
  have hd := (log_adjacent_ringClock_hasDerivWithinAt_Icc hc hs).derivWithin
    (uniqueDiffOn_Icc hB s hs)
  dsimp only
  rw [hd,← neg_div]
  exact euler_ring_angular_estimate χ hp hα n he hn hf hI hs hplane hq hsp ho ht hQ hbound hζ

end
end EulerBlowup
