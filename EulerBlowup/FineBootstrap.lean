import EulerBlowup.FineFlow
import EulerBlowup.GreenDilation
import EulerBlowup.RingAxialComponent

/-! Both bootstrap inequalities on the fine vortex rings of a compact classical time interval. -/
namespace EulerBlowup
open Set Filter MeasureTheory
open scoped Topology
noncomputable section
local notation "Plane" => ℝ × ℝ

private theorem decayingScale {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ => Real.exp (-c*((2:ℝ)^n-1))) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => (2:ℝ)^n-1) atTop atTop := by
    simpa only [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-1:ℝ) (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2))
  exact Real.tendsto_exp_atBot.comp ((tendsto_neg_atTop_atBot.comp (h.const_mul_atTop hc)).congr (fun n => by simp))

private theorem fine_initial_scales {α L c : ℝ} (hp : 0 < α) (hα : α < 1/3)
    (hL : 0 < L) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop,
      let F := Real.exp (-2*(1-3*beta α)*lambda α*((2:ℝ)^n-1))
      2*L*initialR α n ≤ F*initialZ α n ∧ F ≤ c^2 := by
  have hl := lambda_pos α hp hα
  have hb := beta_pos α hα
  have hb' : 0 < 1-3*beta α := by unfold beta; linarith
  have hLambda : 1 ≤ lambda α := by
    have h := mul_le_of_le_one_left hl.le (show beta α ≤ 1 by unfold beta; linarith)
    linarith [beta_mul_lambda_ge α hp hα]
  have h₁ := (decayingScale hl).eventually_lt_const (by positivity : (0:ℝ)<1/(2*L))
  have h₂ := (decayingScale (mul_pos (mul_pos (by norm_num : (0:ℝ)<2) hb') hl)).eventually_lt_const
    (sq_pos_of_pos hc)
  filter_upwards [h₁,h₂] with n h₁ h₂
  dsimp only
  constructor
  · let E := lambda α*((2:ℝ)^n-1)
    have hE : 0 ≤ E := mul_nonneg hl.le (sub_nonneg.mpr (one_le_pow₀ (by norm_num)))
    have hP : 1 ≤ (2:ℝ)^(n+1)-1 := by rw [pow_succ]; linarith [one_le_pow₀ (by norm_num : (1:ℝ)≤2) (n := n)]
    have hd := one_le_pow₀ (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num : (1:ℝ)≤10^22) hLambda) hP) (n := 2)
    have hR := div_le_self (mul_nonneg (initialZ_pos α n).le (Real.exp_pos (-3*E)).le) hd
    have h₃ : Real.exp (-3*E) ≤ Real.exp (-2*(1-3*beta α)*E)*Real.exp (-E) := by
      rw [←Real.exp_add,Real.exp_le_exp]; nlinarith [mul_nonneg hb.le hE]
    have h₄ : Real.exp (-E)*(2*L) ≤ 1 := by
      apply le_of_lt
      apply (lt_div_iff₀ (by positivity : 0<2*L)).mp
      simpa [E] using h₁
    have h₅ : 2*L*initialR α n ≤ 2*L*(initialZ α n*Real.exp (-3*E)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      unfold initialR
      convert hR using 1; simp [E,neg_mul,mul_assoc]
    calc
      _ ≤ _ := h₅
      _ ≤ 2*L*(initialZ α n*(Real.exp (-2*(1-3*beta α)*E)*Real.exp (-E))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₃ (initialZ_pos α n).le) (by positivity)
      _ = (Real.exp (-2*(1-3*beta α)*E)*initialZ α n)*(Real.exp (-E)*(2*L)) := by ring
      _ ≤ _ := by
        have H := mul_le_mul_of_nonneg_left h₄ (mul_nonneg (Real.exp_pos (-2*(1-3*beta α)*E)).le (initialZ_pos α n).le)
        simpa only [E,mul_assoc,mul_one] using H
  · simpa only [neg_mul] using h₂.le

private theorem fine_clock_from_comparison {J L r R : ℝ} (hR : 0 < R) (hJ : 0 < J)
    (hL : 0 < L) (h : |J*(r/R)-1| < 1/1000) (hr : r ≤ L*R) : 1/(2*L) ≤ J := by
  have h₁ := (abs_lt.mp h).1
  have h₂ := mul_le_mul_of_nonneg_left ((div_le_iff₀ hR).mpr hr) hJ.le
  apply (div_le_iff₀ (by positivity : 0 < 2*L)).mpr
  nlinarith

private theorem upperRing_nonempty' {α : ℝ} (χ : RingCutoff) (hp : 0 < α) (hα : α < 1/3) (n : ℕ) :
    (upperRing α χ n).Nonempty := by
  have hr := initialR_pos α hp hα n
  have hz := initialZ_pos α n
  have hmid : (3/2:ℝ) ∈ tsupport χ.toFun := subset_tsupport _ (by
    rw [Function.mem_support,χ.eq_one_on_core (by norm_num [mem_Icc] : (3/2:ℝ) ∈ Icc (5/4:ℝ) (7/4))]; norm_num)
  refine ⟨(3/2*initialR α n,3/2*initialZ α n),by positivity,by positivity,?_,?_⟩
  · simpa [hr.ne'] using hmid
  · simpa [hz.ne'] using hmid

/-- On every compact interval of the classical solution, one index suffices
for both strict improvements, at every time and at every label of every finer ring. -/
theorem euler_fine_bootstrap {α b : ℝ} (χ : RingCutoff) (hp : 0 < α) (hα : α < 1/3)
    {I : Set ℝ} {u₀ : Space → Space} {u : Space → ℝ → Space} {p : Space → ℝ → ℝ}
    {φ : Plane → ℝ → Plane} {q : ℝ → ℝ → ℝ → ℝ}
    (he : ClassicalEulerOn α I u₀ u p) (hn : NoSwirlOn I u) (hf : IsMeridionalFlowOn I u φ)
    (hI : Icc 0 b ⊆ I)
    (hrep : ∀ t ∈ Icc 0 b, (u · t) = fun x => (4*Real.pi)⁻¹ • ∫ y, biotIntegrand (azimuthalVorticity (q t)) x y)
    (hq : ∀ t ∈ Icc 0 b, Measurable (Function.uncurry (q t)) ∧ Continuous (azimuthalVorticity (q t)) ∧
      HasCompactSupport (azimuthalVorticity (q t)) ∧ (∀ r z, q t r (-z) = -q t r z) ∧
      ∃ H : ℝ, 0 ≤ H ∧ ∀ x y, ‖azimuthalVorticity (q t) x-azimuthalVorticity (q t) y‖ ≤ H*‖x-y‖^α)
    (ht : ∀ t ∈ Icc 0 b, ∀ y ∈ Ioi (0:ℝ) ×ˢ Ioi (0:ℝ), q t (φ y t).1 (φ y t).2 =
      (φ y t).1/y.1 * initialVorticity α χ y.1 y.2) :
    ∀ᶠ n in atTop, ∀ s ∈ Icc 0 b,
      let J := ringClock (labelStrain (ringMeasure α χ) φ) n
      let μ := ringMeasure α χ n
      let F := Real.exp (-2*(1-3*beta α)*lambda α*((2:ℝ)^n-1))
      let v := fun t y => transportedRingVelocity α χ (φ · t) (q t) n (meridionalEmbedding (φ y t))
      IntervalIntegrable (fun t => (∫ y, v t y 2 ∂μ)/(J t)^2) volume 0 s ∧
      (∫ y, (φ y s).2 ∂μ)/(J s)^2 - (∫ t in (0:ℝ)..s, (∫ y, v t y 2 ∂μ)/(J t)^2)
          ≤ (1002/1000)*(∫ y : Plane, y.2 ∂μ) ∧
      ∀ y ∈ upperRing α χ n,
        (J s)^2*(φ y s).1 ≤ 3*initialR α n ∧ (φ y s).1 ≤ F*initialZ α n ∧
        meridionalRadius (φ y s) < 3*(J s)^2*initialZ α n ∧
        (J s)^2*initialZ α n/3 ≤ (φ y s).2 := by
  let W := labelStrain (ringMeasure α χ) φ
  have plane (t : ℝ) (hst : t ∈ Icc 0 b) (r : ℝ) : u (meridionalEmbedding (r,0)) t 2 = 0 := by
    change (u · t) _ 2 = 0
    rw [hrep t hst]
    exact biotSavart_equatorial_zero (hq t hst).2.1 (hq t hst).2.2.1 (hq t hst).2.2.2.1 r
  obtain ⟨L,hL,hgrowth⟩ := radial_growth_on_slab he hn hf hI plane
  let c := 1/(2*L)
  have hc : 0 < c := by dsimp [c]; positivity
  have K := euler_fine_indexed_flow_comparison χ hp hα he hn hf hI hrep hq ht (by norm_num : (0:ℝ)<1/1000)
  have lim : Tendsto (fun n => (initialR α n)^α) atTop (𝓝 0) := by
    simpa [Real.zero_rpow hp.ne'] using (Real.continuous_rpow_const hp.le).continuousAt.tendsto.comp
      (initialR_tendsto_zero α hp hα)
  have small := (lim.const_mul (6*L/c^2*max b 0)).eventually_lt_const (by norm_num : (6*L/c^2*max b 0)*0 < 1/1000)
  filter_upwards [K,fine_initial_scales hp hα hL hc,small] with n hcomp hscale hsmall
  let J := ringClock W n
  let μ := ringMeasure α χ n
  let R := initialR α n
  let Z := initialZ α n
  let F := Real.exp (-2*(1-3*beta α)*lambda α*((2:ℝ)^n-1))
  let v := fun t y => transportedRingVelocity α χ (φ · t) (q t) n (meridionalEmbedding (φ y t))
  have hR : 0 < R := initialR_pos α hp hα n
  have hZ : 0 < Z := initialZ_pos α n
  letI := ringMeasure_isFiniteMeasure α χ n hp hα
  have pos (t : ℝ) (hst : t ∈ Icc 0 b) (y : Plane) (hy : y ∈ upperRing α χ n) :=
    meridionalFlow_positive_quadrant he hn hf hI plane hst hy.1 hy.2.1
  have growth (t : ℝ) (hst : t ∈ Icc 0 b) (y : Plane) (hy : y ∈ upperRing α χ n) :
      (φ y t).1 ≤ L*y.1 := (le_abs_self _).trans (by simpa only [Real.norm_eq_abs,abs_of_pos hy.1] using hgrowth t hst y)
  have cj (t : ℝ) (hst : t ∈ Icc 0 b) : c ≤ J t := by
    obtain ⟨y,hy⟩ := upperRing_nonempty' χ hp hα n
    exact fine_clock_from_comparison hy.1 (ringClock_pos ..) hL (hcomp t hst y hy).1 (growth t hst y hy)
  have coarse (t : ℝ) (hst : t ∈ Icc 0 b) : J t ≤ 1 := by
    have wneg (i : ℕ) (r : ℝ) (hr : r ∈ Icc 0 t) : W i r ≤ 0 := by
      apply neg_nonpos.mpr
      apply integral_nonneg_of_ae
      filter_upwards [ringMeasure_ae_mem_upperRing α χ i] with y hy
      have hyz := (meridionalFlow_positive_quadrant he hn hf hI plane ((Icc_subset_Icc_right hst.2) hr) hy.1 hy.2.1).2
      dsimp [axialKernel]; positivity
    have H (m : ℕ) : ringClock W m t ≤ 1 := by
      induction m with
      | zero => simp
      | succ m ih => exact (ringClock_succ_le hst.1 (wneg m)).trans ih
    exact H n
  have axial (t : ℝ) (hst : t ∈ Icc 0 b) (y : Plane) (hy : y ∈ upperRing α χ n) :
      (999/1000)*(J t)^2*y.2 ≤ (φ y t).2 ∧ (φ y t).2 ≤ (1001/1000)*(J t)^2*y.2 := by
    have A := abs_lt.mp (hcomp t hst y hy).2
    have hz := hy.2.1
    have Jp : 0 < J t := ringClock_pos ..
    have AA : (999/1000 : ℝ) ≤ ((φ y t).2/y.2)/(J t)^2 := by linarith [A.1]
    have BB : ((φ y t).2/y.2)/(J t)^2 ≤ 1001/1000 := by linarith [A.2]
    exact ⟨(le_div_iff₀ hz).mp ((le_div_iff₀ (sq_pos_of_pos Jp)).mp AA),
      (div_le_iff₀ hz).mp ((div_le_iff₀ (sq_pos_of_pos Jp)).mp BB)⟩
  have rad (t : ℝ) (hst : t ∈ Icc 0 b) (y : Plane) (hy : y ∈ upperRing α χ n) : (φ y t).1 ≤ L*(2*R) :=
    (growth t hst y hy).trans (mul_le_mul_of_nonneg_left (upperRing_radial_bounds hp hα hy).2.le hL.le)
  have self (t : ℝ) (hst : t ∈ Icc 0 b) (y : Plane) : ‖v t y 2‖ ≤ 6*L*R^α*Z := by
    have G := meridionalFlow_image he hn hf hst.1 ((Icc_subset_Icc_right hst.2).trans hI)
      (fun r hr => plane r ((Icc_subset_Icc_right hst.2) hr))
    have H := transportedRingVelocity_bound χ hp hα (hq t hst).2.1 (hq t hst).2.2.1 (hq t hst).2.2.2.1 n
      (fun y _ => (hf.2.1 t (hI hst)).differentiable one_ne_zero y) G.2.1.injOn (pos t hst)
      (fun y _ => euler_meridional_volume he hn hf hI y hst) (fun y hy => ht t hst y ⟨hy.1,hy.2.1⟩) (rad t hst) (meridionalEmbedding (φ y t))
    have hpow := Real.rpow_pos_of_pos hR α
    calc
      _ ≤ _ := (PiLp.norm_apply_le (v t y) 2).trans H
      _ = (2*L*R^α)*transportedRingVolumeRadius α χ n := by
        change R^(α-1)*(L*(2*R))*_ = _
        rw [Real.rpow_sub_one hR.ne']; field_simp [hR.ne']
      _ ≤ (2*L*R^α)*(3*Z) := mul_le_mul_of_nonneg_left (transportedRingVolumeRadius_le χ hp hα n) (by positivity)
      _ = _ := by ring
  intro s hs
  let M := ∫ y : Plane, y.2 ∂μ
  have iZ : Integrable (fun y : Plane => y.2) μ := integrable_continuous_ringMeasure χ hp hα n continuous_snd
  have mass : Z*μ.real univ ≤ M := by
    have H := integral_mono_ae (integrable_const (μ := μ) Z) iZ
      ((ringMeasure_ae_mem_upperRing α χ n).mono (fun y hy => (upperRing_axial_bounds hy).1.le))
    simpa [M,smul_eq_mul,mul_comm] using H
  have hJ : 0 < J s := ringClock_pos ..
  have hM : (∫ y, (φ y s).2 ∂μ)/(J s)^2 ≤ 1001/1000*M := by
    have H := integral_mono_ae (integrable_continuous_ringMeasure χ hp hα n (hf.2.1 s (hI hs)).continuous.snd)
      (iZ.const_mul (1001/1000*(J s)^2)) ((ringMeasure_ae_mem_upperRing α χ n).mono (fun y hy => (axial s hs y hy).2))
    rw [integral_const_mul] at H
    apply (div_le_iff₀ (sq_pos_of_pos hJ)).mpr
    calc _ ≤ _ := H
         _ = _ := by dsimp [M]; ring
  have hV (t : ℝ) (hst : t ∈ Icc 0 b) : ‖(∫ y, v t y 2 ∂μ)/(J t)^2‖ ≤ 6*L*R^α/c^2*M := by
    have H := norm_integral_le_of_norm_le_const (μ := μ) (Eventually.of_forall (self t hst))
    have hpow := Real.rpow_pos_of_pos hR α
    have hJt : 0 < J t := ringClock_pos ..
    rw [norm_div,show ‖(J t)^2‖=(J t)^2 from Real.norm_of_nonneg (sq_nonneg _)]
    apply (div_le_div_of_nonneg_right H (sq_nonneg _)).trans
    apply (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hc) (pow_le_pow_left₀ hc.le (cj t hst) 2)).trans
    calc _ = 6*L*R^α/c^2*(Z*μ.real univ) := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_left mass (by positivity)
  have htime := intervalIntegral.norm_integral_le_of_norm_le_const
    (fun t hst => hV t ((Icc_subset_Icc_right hs.2) (Ioc_subset_Icc_self ((uIoc_of_le hs.1) ▸ hst))))
  have hMpos : 0 ≤ M := (mul_nonneg hZ.le measureReal_nonneg).trans mass
  have iSelf : IntervalIntegrable (fun t => (∫ y, v t y 2 ∂μ)/(J t)^2) volume 0 s := by
    have hφ := meridionalFlow_joint_continuous he hf hI
    obtain ⟨d,hd,hsep⟩ := meridionalFlow_uniform_separation he hf hI
    have hw (i : ℕ) := labelStrain_continuousOn_interval χ hp hα i hφ
      (fun y hr hz t hat => (meridionalFlow_positive_quadrant he hn hf hI plane hat hr hz).2)
    have hmean := clockWeightedVerticalPairMean_continuousOn χ hp hα n hφ pos hd
      (fun t hat x _ y _ => hsep t hat x y) (W := W) (fun i _ => (hw i).2)
    apply ContinuousOn.intervalIntegrable_of_Icc hs.1
    apply (hmean.mono (Icc_subset_Icc_right hs.2)).congr
    intro t hat
    have hst := (Icc_subset_Icc_right hs.2) hat
    have G := meridionalFlow_image he hn hf hst.1 ((Icc_subset_Icc_right hst.2).trans hI)
      (fun r hr => plane r ((Icc_subset_Icc_right hst.2) hr))
    apply congrArg (· / (J t)^2)
    apply integral_congr_ae
    filter_upwards [ringMeasure_ae_mem_upperRing α χ n] with y hy
    exact transportedRingVelocity_vertical_eq χ hp hα n (hq t hst).2.1 (hq t hst).2.2.1 (hq t hst).2.2.2.1
      (fun y _ => (hf.2.1 t (hI hst)).differentiable one_ne_zero y) G.2.1.injOn (pos t hst)
      (fun y _ => euler_meridional_volume he hn hf hI y hst) (fun y hy => ht t hst y ⟨hy.1,hy.2.1⟩) hy
  refine ⟨iSelf,?_,?_⟩
  · change (∫ y, (φ y s).2 ∂μ)/(J s)^2 - (∫ t in (0:ℝ)..s, (∫ y, v t y 2 ∂μ)/(J t)^2) ≤ 1002/1000*M
    rw [Real.norm_eq_abs,sub_zero,abs_of_nonneg hs.1] at htime
    have hk : 6*L*R^α/c^2*s ≤ 1/1000 := by
      calc _ = (6*L/c^2*s)*R^α := by ring
           _ ≤ _ := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
              (hs.2.trans (le_max_left b 0)) (by positivity : 0≤6*L/c^2)) (Real.rpow_nonneg hR.le _)).trans hsmall.le
    have H := mul_le_mul_of_nonneg_right hk hMpos
    linarith [neg_le_abs (∫ t in (0:ℝ)..s, (∫ y, v t y 2 ∂μ)/(J t)^2),
      show 6*L*R^α/c^2*M*s = (6*L*R^α/c^2*s)*M by ring]
  · intro y hy
    have rpos := (pos s hs y hy).1
    have zpos := (pos s hs y hy).2
    have hscale₁ : (φ y s).1 ≤ F*Z := (rad s hs y hy).trans (by simpa only [R,Z,F,mul_left_comm,mul_assoc,mul_comm] using hscale.1)
    have hscale₂ : F ≤ (J s)^2 := hscale.2.trans (pow_le_pow_left₀ hc.le (cj s hs) 2)
    have rupper := hscale₁.trans (mul_le_mul_of_nonneg_right hscale₂ hZ.le)
    have zupper : (φ y s).2 ≤ (1001/500)*((J s)^2*Z) := by
      have H := mul_le_mul_of_nonneg_left (upperRing_axial_bounds hy).2.le
        (by positivity : 0≤1001/1000*(J s)^2)
      linarith [(axial s hs y hy).2,H]
    refine ⟨?_,hscale₁,?_,?_⟩
    · have H := (abs_lt.mp (hcomp s hs y hy).1).2
      have jr : J s*(φ y s).1 ≤ 1001/1000*y.1 := by
        apply (div_le_iff₀ hy.1).mp
        rw [mul_div_assoc]; linarith
      have H' := mul_le_mul_of_nonneg_right (coarse s hs) (mul_nonneg hJ.le rpos.le)
      have A := mul_le_mul_of_nonneg_left (upperRing_radial_bounds hp hα hy).2.le (by norm_num : (0:ℝ) ≤ 1001/1000)
      change (J s)^2*(φ y s).1 ≤ 3*R
      change (1001/1000)*y.1 ≤ (1001/1000)*(2*R) at A
      nlinarith
    · have hv := meridionalRadius_sq (φ y s)
      have hB : 0 < (J s)^2*Z := by positivity
      have h₁ := pow_le_pow_left₀ rpos.le rupper 2
      have h₂ := pow_le_pow_left₀ zpos.le zupper 2
      change meridionalRadius (φ y s) < 3*(J s)^2*Z
      nlinarith [sq_pos_of_pos hB]
    · have H := mul_le_mul_of_nonneg_left (upperRing_axial_bounds hy).1.le (by positivity : 0≤999/1000*(J s)^2)
      change (999/1000)*(J s)^2*Z ≤ _ at H
      change (J s)^2*Z/3 ≤ _
      nlinarith [(axial s hs y hy).1,mul_pos (sq_pos_of_pos hJ) hZ]
end
end EulerBlowup
