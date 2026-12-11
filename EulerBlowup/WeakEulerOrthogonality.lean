import EulerBlowup.LagrangianVelocityComparison
import EulerBlowup.DivCurlSchauderInversion
import Mathlib.Analysis.Convex.Integral

/-! Orthogonality of finite-energy divergence-free fields to gradients. -/

namespace EulerBlowup
open Set MeasureTheory Filter Metric ContinuousLinearMap
open scoped Topology RealInnerProductSpace
noncomputable section

/-- A gradient pairs to zero with a divergence-free field when one factor has compact support. -/
theorem integral_fderiv_pairing_eq_zero_of_hasCompactSupport {p : Space → ℝ}
    {v : Space → Space} (hp : ContDiff ℝ 1 p) (hv : ContDiff ℝ 1 v)
    (hs : HasCompactSupport p ∨ HasCompactSupport v) (hd : ∀ x, (fderiv ℝ v x).trace ℝ Space = 0) :
    (∫ x, fderiv ℝ p x (v x)) = 0 := by
  let w (x : Space) := p x • v x
  have hw : ContDiff ℝ 1 w := hp.smul hv
  have hws : HasCompactSupport w := by
    rcases hs with hs | hs
    · exact IsCompact.of_isClosed_subset hs (isClosed_tsupport _) (tsupport_smul_subset_left p v)
    · exact IsCompact.of_isClosed_subset hs (isClosed_tsupport _) (tsupport_smul_subset_right p v)
  have hi : Integrable (fderiv ℝ w) volume :=
    (hw.continuous_fderiv one_ne_zero).integrable_of_hasCompactSupport (hws.fderiv ℝ)
  have hz := congrArg divCurlTrace (integral_fderiv_eq_zero_of_hasCompactSupport hw hws)
  rw [← divCurlTrace.integral_comp_comm hi, map_zero] at hz
  have ht (x : Space) : divCurlTrace (fderiv ℝ w x) = fderiv ℝ p x (v x) := by
    have h := ((hp.differentiable one_ne_zero x).hasFDerivAt.smul
      (hv.differentiable one_ne_zero x).hasFDerivAt).fderiv
    change fderiv ℝ w x = p x • fderiv ℝ v x + (fderiv ℝ p x).smulRight (v x) at h
    rw [h, map_add, map_smul]
    change (p x * (fderiv ℝ v x).trace ℝ Space) +
      LinearMap.trace ℝ Space ((fderiv ℝ p x).toLinearMap.smulRight (v x)) = _
    rw [hd, mul_zero, zero_add, LinearMap.trace_smulRight]
    rfl
  simpa only [ht] using hz

private theorem integrable_norm_mul_of_memLp_two {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] {f : Space → E} {g : Space → F}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    Integrable (fun x => ‖f x‖*‖g x‖) :=
  hf.norm.integrable_mul hg.norm

private theorem integrable_real_inner_of_memLp_two {f g : Space → Space}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) : Integrable (fun x => ⟪f x, g x⟫) :=
  (integrable_norm_mul_of_memLp_two hf hg).mono'
    (hf.1.inner hg.1) (Eventually.of_forall fun _ => norm_inner_le_norm ..)

private def cutoffScale (n : ℕ) : ℝ := 1/(n+1 : ℝ)

private def orthogonalityCutoff (n : ℕ) (x : Space) : ℝ :=
  schauderCutoff (cutoffScale n • x)

private theorem orthogonalityCutoff_contDiff (n : ℕ) : ContDiff ℝ 1 (orthogonalityCutoff n) :=
  (schauderCutoff_contDiff.of_le (by simp)).comp (contDiff_id.const_smul (cutoffScale n))

private theorem cutoffScale_pos (n : ℕ) : 0 < cutoffScale n := by unfold cutoffScale; positivity

private theorem orthogonalityCutoff_compactSupport (n : ℕ) : HasCompactSupport (orthogonalityCutoff n) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : Space) (2*(n+1 : ℝ))) ?_
  intro x hx
  by_contra h
  have hab : 2*(n+1 : ℝ) ≤ ‖x‖ := (not_le.mp (by simpa only [mem_closedBall_zero_iff] using h)).le
  apply hx
  apply schauderCutoff_eq_zero
  rw [norm_smul, Real.norm_of_nonneg (cutoffScale_pos n).le]
  exact ((le_div_iff₀ (by positivity : 0 < (n+1 : ℝ))).2 (by simpa [mul_comm] using hab)).trans_eq
    (by unfold cutoffScale; ring)

private theorem orthogonalityCutoff_eventually_one (x : Space) :
    ∀ᶠ n in atTop, orthogonalityCutoff n x = 1 ∧ fderiv ℝ (orthogonalityCutoff n) x = 0 := by
  have hlim : Tendsto (fun n => ‖cutoffScale n • x‖) atTop (𝓝 0) := by
    have hr : Tendsto cutoffScale atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    simpa using (hr.smul_const x).norm
  filter_upwards [hlim.eventually_lt_const zero_lt_one] with n hn
  refine ⟨schauderCutoff_eq_one hn.le, ?_⟩
  have he : orthogonalityCutoff n =ᶠ[𝓝 x] fun _ : Space => (1 : ℝ) := by
    have hc : Continuous (fun y : Space => ‖cutoffScale n • y‖) := (continuous_id.const_smul _).norm
    filter_upwards [hc.continuousAt.eventually_lt_const hn] with y hy
    exact schauderCutoff_eq_one hy.le
  rw [he.fderiv_eq]
  exact (hasFDerivAt_const (1 : ℝ) x).fderiv

private theorem orthogonalityCutoff_derivative_bound :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n x, ‖fderiv ℝ (orthogonalityCutoff n) x‖ ≤ B := by
  have hs : HasCompactSupport schauderCutoff := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Space) 2) ?_
    intro x hx
    by_contra h
    exact hx (schauderCutoff_eq_zero (not_le.mp (by simpa only [mem_closedBall_zero_iff] using h)).le)
  have hc : ContDiff ℝ 1 schauderCutoff := schauderCutoff_contDiff.of_le (by simp)
  obtain ⟨B,hB⟩ := (hs.fderiv ℝ).exists_bound_of_continuous (hc.continuous_fderiv one_ne_zero)
  have hB₀ := (norm_nonneg _).trans (hB 0)
  refine ⟨B,hB₀,fun n x => ?_⟩
  have hd : fderiv ℝ (orthogonalityCutoff n) x = cutoffScale n • fderiv ℝ schauderCutoff (cutoffScale n • x) := by
    have h := ((hc.differentiable one_ne_zero _).hasFDerivAt.comp x
      ((hasFDerivAt_id (𝕜 := ℝ) x).const_smul (cutoffScale n))).fderiv
    change fderiv ℝ (orthogonalityCutoff n) x = _ at h
    rw [h]
    ext y
    simp
  rw [hd, norm_smul, Real.norm_of_nonneg (cutoffScale_pos n).le]
  have hr : cutoffScale n ≤ 1 := by
    unfold cutoffScale
    rw [div_le_iff₀ (by positivity : 0 < (n+1 : ℝ))]
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  exact (mul_le_mul hr (hB _) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)

private theorem integral_inner_gradient_eq_zero_of_memLp_potential {v : Space → Space}
    (hv : ContDiff ℝ 1 v) (h₂v : MemLp v 2 volume)
    (hd : ∀ x, (fderiv ℝ v x).trace ℝ Space = 0) {p : Space → ℝ}
    (hp : ContDiff ℝ 1 p) (h₂p : MemLp p 2 volume) (h₂g : MemLp (gradient p) 2 volume) :
    (∫ x, ⟪gradient p x, v x⟫) = 0 := by
  let A (x : Space) := ⟪gradient p x, v x⟫
  have hA : Integrable A := integrable_real_inner_of_memLp_two h₂g h₂v
  have hB : Integrable (fun x => ‖p x‖ * ‖v x‖) := integrable_norm_mul_of_memLp_two h₂p h₂v
  obtain ⟨B,hB₀,hB'⟩ := orthogonalityCutoff_derivative_bound
  let E (n : ℕ) (x : Space) := orthogonalityCutoff n x * A x +
    p x * fderiv ℝ (orthogonalityCutoff n) x (v x)
  have hmain (n : ℕ) : (∫ x, E n x) = 0 := by
    let q (x : Space) := orthogonalityCutoff n x * p x
    have hq : ContDiff ℝ 1 q := (orthogonalityCutoff_contDiff n).mul hp
    have hqs : HasCompactSupport q := (orthogonalityCutoff_compactSupport n).mul_right
    have he (x : Space) : fderiv ℝ q x (v x) = E n x := by
      have h := (((orthogonalityCutoff_contDiff n).differentiable one_ne_zero x).hasFDerivAt.mul
        (hp.differentiable one_ne_zero x).hasFDerivAt).fderiv
      change fderiv ℝ q x = _ at h
      rw [h]
      simp only [add_apply, smul_apply, smul_eq_mul, E, A,
        inner_gradient_left (hp.differentiable one_ne_zero x)]
    simpa only [he] using integral_fderiv_pairing_eq_zero_of_hasCompactSupport hq hv (Or.inl hqs) hd
  have hdom : Integrable (fun x => ‖A x‖+B*(‖p x‖*‖v x‖)) := hA.norm.add (hB.const_mul B)
  have hgrad : Continuous (gradient p) :=
    (InnerProductSpace.toDual ℝ Space).symm.continuous.comp (hp.continuous_fderiv one_ne_zero)
  have hlim : Tendsto (fun n => ∫ x, E n x) atTop (𝓝 (∫ x, A x)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => ‖A x‖+B*(‖p x‖*‖v x‖)) ?_ hdom ?_ ?_
    · intro n
      exact (((orthogonalityCutoff_contDiff n).continuous.mul (hgrad.inner hv.continuous)).add
        (hp.continuous.mul (((orthogonalityCutoff_contDiff n).continuous_fderiv one_ne_zero).clm_apply
          hv.continuous))).aestronglyMeasurable
    · intro n
      refine Eventually.of_forall fun x => ?_
      have hc : ‖orthogonalityCutoff n x‖ ≤ 1 := by
        change ‖schauderCutoff (cutoffScale n • x)‖ ≤ 1
        rw [Real.norm_of_nonneg (schauderCutoff_nonneg _)]
        exact schauderCutoff_le_one _
      have hD := ((fderiv ℝ (orthogonalityCutoff n) x).le_opNorm (v x)).trans
        (mul_le_mul_of_nonneg_right (hB' n x) (norm_nonneg _))
      refine (norm_add_le ..).trans ?_
      rw [norm_mul, norm_mul]
      calc
        _ ≤ 1*‖A x‖+‖p x‖*(B*‖v x‖) := add_le_add
          (mul_le_mul_of_nonneg_right hc (norm_nonneg _)) (mul_le_mul_of_nonneg_left hD (norm_nonneg _))
        _ = _ := by ring
    · refine Eventually.of_forall fun x => tendsto_const_nhds.congr' ?_
      filter_upwards [orthogonalityCutoff_eventually_one x] with n hn
      simp only [E, hn.1, hn.2, zero_apply, mul_zero, one_mul, add_zero]
  exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr fun n => (hmain n).symm)

private theorem gradient_continuous_of_contDiff_one {p : Space → ℝ} (hp : ContDiff ℝ 1 p) :
    Continuous (gradient p) :=
  (InnerProductSpace.toDual ℝ Space).symm.continuous.comp (hp.continuous_fderiv one_ne_zero)

private theorem memLp_potential_difference_translate {p : Space → ℝ} (hp : ContDiff ℝ 1 p)
    (h₂g : MemLp (gradient p) 2 volume) (a : Space) :
    MemLp (fun x => p (x+a)-p x) 2 volume := by
  let μ : Measure ℝ := (volume : Measure ℝ).restrict (Ioc 0 1)
  letI : IsProbabilityMeasure μ := ⟨by simp [μ, Real.volume_Ioc]⟩
  let G (x : Space) (t : ℝ) := fderiv ℝ p (x+t • a) a
  let H (t : ℝ) (x : Space) := ‖gradient p (x+t • a)‖^2
  have hGc (x : Space) : Continuous (G x) :=
    ((hp.continuous_fderiv one_ne_zero).comp (continuous_const.add (continuous_id.smul continuous_const))).clm_apply continuous_const
  have hcont : Continuous (Function.uncurry H) := by
    have harg : Continuous (fun z : ℝ × Space => z.2 + z.1 • a) :=
      continuous_snd.add (continuous_fst.smul continuous_const)
    exact ((gradient_continuous_of_contDiff_one hp).comp harg).norm.pow 2
  have htrans (t : ℝ) : MeasurePreserving (fun x : Space => x+t • a) volume volume :=
    measurePreserving_add_right volume (t • a)
  have hq₂ : Integrable (fun x => ‖gradient p x‖^2) volume :=
    (memLp_two_iff_integrable_sq_norm h₂g.1).mp h₂g
  have hH : Integrable (Function.uncurry H) (μ.prod volume) := by
    refine (integrable_prod_iff hcont.aestronglyMeasurable).2 ⟨Eventually.of_forall ?_, ?_⟩
    · intro t
      exact (htrans t).integrable_comp_of_integrable hq₂
    · have hEq (t : ℝ) : (∫ x, ‖H t x‖) = ∫ x, ‖gradient p x‖^2 := by
        simp only [H, Real.norm_of_nonneg (sq_nonneg _)]
        exact integral_add_right_eq_self (fun x => ‖gradient p x‖^2) (t • a)
      simp only [Function.uncurry_def, hEq]
      exact integrable_const _
  have hh : Integrable (fun x => ∫ t, H t x ∂μ) volume := hH.integral_prod_right
  have hcon : Continuous (fun x => p (x+a)-p x) :=
    (hp.continuous.comp (continuous_id.add continuous_const)).sub hp.continuous
  apply (memLp_two_iff_integrable_sq hcon.aestronglyMeasurable).mpr
  refine (hh.const_mul (‖a‖^2)).mono' (hcon.pow 2).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  have hder (t : ℝ) : HasDerivAt (fun s : ℝ => p (x+s • a)) (G x t) t := by
    have hd : HasDerivAt (fun s : ℝ => x+s • a) a t := by
      simpa only [one_smul, id_eq] using ((hasDerivAt_id t).smul_const a).const_add x
    exact (hp.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t hd
  have hft : (∫ t, G x t ∂μ) = p (x+a)-p x := by
    change (∫ t in Ioc (0 : ℝ) 1, G x t) = _
    rw [← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hder t) ((hGc x).intervalIntegrable _ _)]
    simp only [zero_smul, one_smul, add_zero]
  have hGc₂ : Integrable (fun t => (G x t)^2) μ := ((hGc x).pow 2).intervalIntegrable (μ := volume) 0 1 |>.1
  have hJ := ((show Even (2 : ℕ) by decide).convexOn_pow (𝕜 := ℝ)).map_integral_le (μ := μ)
    (f := G x) (continuous_id.pow 2).continuousOn isClosed_univ (Eventually.of_forall fun _ => mem_univ _)
    ((hGc x).intervalIntegrable (μ := volume) 0 1).1 hGc₂
  rw [hft] at hJ
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  refine hJ.trans ?_
  rw [← integral_const_mul]
  apply integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
  · exact (((gradient_continuous_of_contDiff_one hp).comp
      (continuous_const.add (continuous_id.smul continuous_const))).norm.pow 2).intervalIntegrable
        (μ := volume) 0 1 |>.1.const_mul _
  · refine Eventually.of_forall fun t => ?_
    have hb : |G x t| ≤ ‖gradient p (x+t • a)‖*‖a‖ := by
      change |fderiv ℝ p (x+t • a) a| ≤ _
      rw [← inner_gradient_left (hp.differentiable one_ne_zero _)]
      exact abs_real_inner_le_norm ..
    calc
      (G x t)^2 = |G x t|^2 := (sq_abs _).symm
      _ ≤ (‖gradient p (x+t • a)‖*‖a‖)^2 := pow_le_pow_left₀ (abs_nonneg _) hb 2
      _ = ‖a‖^2*H t x := by dsimp [H]; ring

private theorem gradient_potential_difference_translate {p : Space → ℝ} (hp : ContDiff ℝ 1 p)
    (a x : Space) : gradient (fun z => p (z+a)-p z) x = gradient p (x+a)-gradient p x := by
  have hc : ContDiff ℝ 1 (fun z => p (z+a)-p z) := (hp.comp (contDiff_id.add contDiff_const)).sub hp
  have hd : fderiv ℝ (fun z => p (z+a)) x = fderiv ℝ p (x+a) := by
    have h := (hp.differentiable one_ne_zero (x+a)).hasFDerivAt.comp x
      ((hasFDerivAt_id (𝕜 := ℝ) x).add_const a)
    change HasFDerivAt (fun z => p (z+a)) _ x at h
    exact h.fderiv.trans (comp_id _)
  apply ext_inner_right ℝ
  intro y
  rw [inner_gradient_left (hc.differentiable one_ne_zero x), inner_sub_left,
    inner_gradient_left (hp.differentiable one_ne_zero (x+a)),
    inner_gradient_left (hp.differentiable one_ne_zero x)]
  rw [show fderiv ℝ (fun z => p (z+a)-p z) x = _ from
    fderiv_sub ((hp.comp (contDiff_id.add contDiff_const)).differentiable one_ne_zero x)
      (hp.differentiable one_ne_zero x), hd, sub_apply]

private theorem tendsto_integral_norm_tail {E : Type*} [NormedAddCommGroup E] {f : Space → E}
    (hc : Continuous f) (hi : Integrable (fun x => ‖f x‖^2)) :
    Tendsto (fun n : ℕ => ∫ x, if (n : ℝ) < ‖x‖ then ‖f x‖^2 else 0) atTop (𝓝 0) := by
  suffices h : Tendsto (fun n : ℕ => ∫ x, if (n : ℝ) < ‖x‖ then ‖f x‖^2 else 0) atTop
      (𝓝 (∫ _ : Space, (0 : ℝ))) by simpa only [integral_zero] using h
  refine tendsto_integral_of_dominated_convergence (fun x => ‖f x‖^2) ?_ hi ?_ ?_
  · intro n
    exact (Measurable.ite (isOpen_lt continuous_const continuous_norm).measurableSet
      (hc.norm.pow 2).measurable measurable_const).aestronglyMeasurable
  · intro n
    exact Eventually.of_forall fun x => by split <;> simp [Real.norm_of_nonneg (sq_nonneg ‖f x‖)]
  · refine Eventually.of_forall fun x => tendsto_const_nhds.congr' ?_
    obtain ⟨n, hn⟩ := exists_nat_ge ‖x‖
    filter_upwards [eventually_ge_atTop n] with m hm
    exact (if_neg (not_lt.mpr (hn.trans (Nat.cast_le.mpr hm)))).symm

private theorem integrable_norm_tail {E : Type*} [NormedAddCommGroup E] {f : Space → E}
    (hc : Continuous f) (hi : Integrable (fun x => ‖f x‖^2)) (R : ℝ) :
    Integrable (fun x => if R < ‖x‖ then ‖f x‖^2 else 0) := by
  apply hi.mono'
  · exact (Measurable.ite (isOpen_lt continuous_const continuous_norm).measurableSet
      (hc.norm.pow 2).measurable measurable_const).aestronglyMeasurable
  · exact Eventually.of_forall fun x => by split <;> simp [Real.norm_of_nonneg (sq_nonneg ‖f x‖)]

private theorem mul_le_weighted_squares {δ : ℝ} (hδ : 0 < δ) (a b : ℝ) :
    a*b ≤ δ*a^2+δ⁻¹*b^2 := by
  apply le_of_mul_le_mul_left _ hδ
  calc
    δ*(a*b) ≤ δ^2*a^2+b^2 := by nlinarith [sq_nonneg (δ*a-b)]
    _ = δ*(δ*a^2+δ⁻¹*b^2) := by field_simp

private theorem exists_small_shifted_inner {v g : Space → Space}
    (hv : Continuous v) (hg : Continuous g) (h₂v : MemLp v 2 volume) (h₂g : MemLp g 2 volume)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ a : Space, ‖∫ x, ⟪g (x+a), v x⟫‖ < ε := by
  let V (x : Space) := ‖v x‖^2
  let G (x : Space) := ‖g x‖^2
  have hV : Integrable V := (memLp_two_iff_integrable_sq_norm h₂v.1).1 h₂v
  have hG : Integrable G := (memLp_two_iff_integrable_sq_norm h₂g.1).1 h₂g
  let S := (∫ x, V x)+(∫ x, G x)
  have hS : 0 ≤ S := add_nonneg (integral_nonneg fun _ => sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _)
  let δ := ε/(2*(S+1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  let Vtail (n : ℕ) (x : Space) := if (n : ℝ) < ‖x‖ then V x else 0
  let Gtail (n : ℕ) (x : Space) := if (n : ℝ) < ‖x‖ then G x else 0
  have hT : Tendsto (fun n : ℕ => (∫ x, Vtail n x)+(∫ x, Gtail n x)) atTop (𝓝 0) := by
    simpa only [zero_add] using (tendsto_integral_norm_tail hv hV).add (tendsto_integral_norm_tail hg hG)
  obtain ⟨n, hn⟩ := (hT.eventually_lt_const (by positivity : 0 < δ*(ε/2))).exists
  let e : Space := EuclideanSpace.single (0 : Fin 3) 1
  let a : Space := (2*(n : ℝ)+1) • e
  have ha : ‖a‖ = 2*(n : ℝ)+1 := by
    have he : ‖e‖ = 1 := (PiLp.norm_single 2 (fun _ : Fin 3 => ℝ) 0 (1:ℝ)).trans norm_one
    rw [show a = (2*(n : ℝ)+1) • e from rfl, norm_smul, he, mul_one, Real.norm_of_nonneg (by positivity)]
  let B (x : Space) := δ*(V x+G (x+a)) + δ⁻¹*(Vtail n x+Gtail n (x+a))
  have hT_v : Integrable (Vtail n) := integrable_norm_tail hv hV _
  have hT_g : Integrable (Gtail n) := integrable_norm_tail hg hG _
  have htrans : MeasurePreserving (fun x : Space => x+a) volume volume := measurePreserving_add_right volume a
  have hGa : Integrable (fun x => G (x+a)) := htrans.integrable_comp_of_integrable hG
  have hT_ga : Integrable (fun x => Gtail n (x+a)) := htrans.integrable_comp_of_integrable hT_g
  have hB : Integrable B := ((hV.add hGa).const_mul δ).add ((hT_v.add hT_ga).const_mul δ⁻¹)
  have hBd (x : Space) : ‖⟪g (x+a), v x⟫‖ ≤ B x := by
    refine (norm_inner_le_norm ..).trans ?_
    by_cases hx : (n : ℝ) < ‖x‖
    · refine (mul_le_weighted_squares hδ _ _).trans ?_
      have hGt : 0 ≤ Gtail n (x+a) := by dsimp [Gtail, G]; split <;> positivity
      simp only [B, Vtail, if_pos hx, V, G]
      have h₁ := mul_nonneg hδ.le (sq_nonneg ‖v x‖)
      have h₂ := mul_nonneg (inv_nonneg.mpr hδ.le) hGt
      linarith only [h₁, h₂]
    · have hx' : (n : ℝ) < ‖x+a‖ := by
        by_contra hh
        have h := norm_sub_le (x+a) x
        rw [add_sub_cancel_left, ha] at h
        linarith [le_of_not_gt hx, le_of_not_gt hh]
      rw [mul_comm]
      refine (mul_le_weighted_squares hδ _ _).trans ?_
      simp only [B, Vtail, Gtail, if_neg hx, if_pos hx', zero_add, V, G]
      have h₁ := mul_nonneg hδ.le (sq_nonneg ‖g (x+a)‖)
      linarith only [h₁]
  have hInt : (∫ x, B x) = δ*S+δ⁻¹*((∫ x,Vtail n x)+(∫ x,Gtail n x)) := by
    have h₁ : (∫ x, V x+G (x+a)) = (∫ x, V x)+∫ x, G (x+a) := integral_add hV hGa
    have h₂ : (∫ x, Vtail n x+Gtail n (x+a)) = (∫ x, Vtail n x)+∫ x, Gtail n (x+a) :=
      integral_add hT_v hT_ga
    calc
      _ = (∫ x, δ*(V x+G (x+a))) + ∫ x, δ⁻¹*(Vtail n x+Gtail n (x+a)) :=
        integral_add ((hV.add hGa).const_mul δ) ((hT_v.add hT_ga).const_mul δ⁻¹)
      _ = _ := by
        rw [integral_const_mul, integral_const_mul, h₁, h₂, integral_add_right_eq_self G a,
          integral_add_right_eq_self (Gtail n) a]
  have hδS : δ*S ≤ ε/2 := by
    calc
      _ ≤ δ*(S+1) := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hδ.le
      _ = _ := by dsimp only [δ]; field_simp
  have hδT : δ⁻¹*((∫ x,Vtail n x)+(∫ x,Gtail n x)) < ε/2 :=
    (mul_lt_mul_of_pos_left hn (inv_pos.mpr hδ)).trans_eq (by field_simp)
  refine ⟨a, (norm_integral_le_of_norm_le hB (Eventually.of_forall hBd)).trans_lt ?_⟩
  rw [hInt]
  linarith only [hδT, hδS]

/-- A continuously differentiable divergence-free field in L² pairs to zero
with the gradient of any continuously differentiable scalar with finite gradient energy. -/
theorem integral_inner_gradient_eq_zero_of_divergence_free {v : Space → Space}
    (hv : ContDiff ℝ 1 v) (h₂v : MemLp v 2 volume)
    (hd : ∀ x, (fderiv ℝ v x).trace ℝ Space = 0) {p : Space → ℝ}
    (hp : ContDiff ℝ 1 p) (h₂g : MemLp (gradient p) 2 volume) :
    (∫ x, ⟪gradient p x, v x⟫) = 0 := by
  have hc := gradient_continuous_of_contDiff_one hp
  let I (a : Space) := ∫ x, ⟪gradient p (x+a), v x⟫
  have hconst (a : Space) : I a = (∫ x, ⟪gradient p x, v x⟫) := by
    let q (x : Space) := p (x+a)-p x
    have hq : ContDiff ℝ 1 q := (hp.comp (contDiff_id.add contDiff_const)).sub hp
    have h₂q : MemLp q 2 volume := memLp_potential_difference_translate hp h₂g a
    have hshift : MemLp (fun x : Space => gradient p (x+a)) 2 volume :=
      h₂g.comp_measurePreserving (measurePreserving_add_right volume a)
    have hgq : gradient q = fun x => gradient p (x+a)-gradient p x :=
      funext (gradient_potential_difference_translate hp a)
    have h₂gq : MemLp (gradient q) 2 volume := hgq.symm ▸ hshift.sub h₂g
    have he := integral_inner_gradient_eq_zero_of_memLp_potential hv h₂v hd hq h₂q h₂gq
    simp only [hgq, inner_sub_left] at he
    rw [integral_sub (integrable_real_inner_of_memLp_two hshift h₂v)
      (integrable_real_inner_of_memLp_two h₂g h₂v)] at he
    exact sub_eq_zero.mp he
  by_contra hne
  have hε : 0 < ‖∫ x, ⟪gradient p x, v x⟫‖ := norm_pos_iff.mpr hne
  obtain ⟨a,ha⟩ := exists_small_shifted_inner hv.continuous hc h₂v h₂g hε
  change ‖I a‖ < _ at ha
  exact (lt_irrefl _) ((hconst a) ▸ ha)

/-- The Leray projection fixes every continuously differentiable divergence-free field in L². -/
theorem lerayProjectionL2_eq_self_of_divergence_free {v : Space → Space}
    (hv : ContDiff ℝ 1 v) (h₂v : MemLp v 2 volume)
    (hd : ∀ x, (fderiv ℝ v x).trace ℝ Space = 0) :
    lerayProjectionL2 (h₂v.toLp v) = h₂v.toLp v := by
  let S : Set (Lp Space 2 (volume : Measure Space)) := {g | ∃ f : Space → ℝ,
    ContDiff ℝ 1 f ∧ ∃ h : MemLp (gradient f) 2 volume, g = h.toLp (gradient f)}
  change (Submodule.span ℝ S)ᗮ.starProjection (h₂v.toLp v) = h₂v.toLp v
  apply (Submodule.starProjection_eq_self_iff).mpr
  rw [Submodule.mem_orthogonal]
  intro g hg
  induction hg using Submodule.span_induction with
  | mem g hg =>
      obtain ⟨f,hf,h₂f,rfl⟩ := hg
      rw [L2.inner_def]
      have h := integral_inner_gradient_eq_zero_of_divergence_free hv h₂v hd hf h₂f
      refine (integral_congr_ae ?_).trans h
      filter_upwards [h₂f.coeFn_toLp, h₂v.coeFn_toLp] with x hfx hvx
      rw [hfx, hvx]
  | zero => simp
  | add f g hf hg ihf ihg => rw [inner_add_left, ihf, ihg, add_zero]
  | smul c f hf ih => rw [real_inner_smul_left, ih, mul_zero]

end
end EulerBlowup
