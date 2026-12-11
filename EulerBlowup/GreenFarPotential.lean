import EulerBlowup.GreenTailStrain

/-! The exterior part of the ring Green potential in Step 2 of the angular estimate. -/
namespace EulerBlowup
open Set Filter MeasureTheory MeasureTheory.Measure
noncomputable section
local notation "Plane" => ℝ × ℝ

private theorem continuous_meridionalCoordinates :
    Continuous (fun x : Plane => (![x.1,x.2] : Fin 2 → ℝ)) := by
  refine continuous_pi fun i => ?_
  fin_cases i <;> simp [continuous_fst, continuous_snd]

private theorem continuous_radius : Continuous meridionalRadius :=
  ((PiLp.continuous_toLp _ _).comp continuous_meridionalCoordinates).norm

theorem radius_le_add_distance (x y : Plane) :
    meridionalRadius y ≤ meridionalRadius x + meridionalRadius (x-y) := by
  let e (a : Plane) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![a.1,a.2]
  have hsub : e (x-y) = e x - e y := by
    dsimp only [e]
    rw [← WithLp.toLp_sub]
    congr 1
    ext i
    fin_cases i <;> rfl
  change ‖e y‖ ≤ ‖e x‖ + ‖e (x-y)‖
  rw [hsub, norm_sub_rev]
  calc
    ‖e y‖ = ‖e x + (e y - e x)‖ := by congr 1; abel
    _ ≤ _ := norm_add_le _ _

private theorem cone_cubic {x : Plane} (hz : 0 < x.2) (hcone : 2*x.2 ≤ x.1) :
    x.1^2*x.2 ≤ (3/8:ℝ)*meridionalRadius x^3 := by
  let b := meridionalRadius x
  have hb : 0 ≤ b := norm_nonneg _
  have hsq : b^2 = x.1^2+x.2^2 := meridionalRadius_sq _
  have h2 : 2*x.2 ≤ b := (sq_le_sq₀ (by positivity) hb).mp (by
    rw [hsq]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hcone) (show 0 ≤ x.1+2*x.2 by linarith),
      sq_nonneg x.2])
  calc
    x.1^2*x.2 = b^2*x.2-x.2^3 := by rw [hsq]; ring
    _ ≤ (3/8:ℝ)*b^3 := by
      nlinarith only [mul_nonneg (sq_nonneg (x.2-b/2)) (show 0 ≤ x.2+b by positivity),
        mul_nonneg (sq_nonneg b) (show 0 ≤ b/2-x.2 by linarith)]

/-- The fifth-power upper bound in Euclidean distance from the positive Green formula. -/
theorem meridionalGreen_le_distance_pow {x y : Plane}
    (hr : 0 < x.1) (hz : 0 < x.2) (hr' : 0 < y.1) (hz' : 0 < y.2) (hne : x ≠ y) :
    meridionalGreen x y ≤ (3/2:ℝ)*x.1^2*x.2*y.1^2*y.2/(meridionalRadius (x-y))^5 := by
  let d := meridionalRadius (x-y)
  let S : Set Plane := Icc 0 Real.pi ×ˢ Icc 0 1
  let f (a : Plane) := Real.sin a.1^2 * greenDenominator x y a.1 a.2 ^ (-(5/2:ℝ))
  let g (a : Plane) := Real.sin a.1^2 * (d^5)⁻¹
  have hd : 0 < d := meridionalRadius_pos (sub_ne_zero.mpr hne)
  have hD (a : Plane) (ha : a ∈ S) : d^2 ≤ greenDenominator x y a.1 a.2 :=
    greenDenominator_ge_distance_sq hr.le hz.le hr'.le hz'.le _ ha.2.1
  have hcD : Continuous (fun a : Plane => greenDenominator x y a.1 a.2) := by
    unfold greenDenominator verticalPairDenominator verticalPairHorizontal
    fun_prop
  have hcf : ContinuousOn f S := by
    apply ((Real.continuous_sin.comp continuous_fst).pow 2).continuousOn.mul
    exact hcD.continuousOn.rpow_const fun a ha => Or.inl (((sq_pos_of_pos hd).trans_le (hD a ha)).ne')
  have hcg : Continuous g := ((Real.continuous_sin.comp continuous_fst).pow 2).mul continuous_const
  have hdpow : (d^2)^(-(5/2:ℝ)) = (d^5)⁻¹ := by
    rw [← Real.rpow_natCast_mul hd.le]
    norm_num
    rfl
  let T := Ioc (0:ℝ) Real.pi ×ˢ Ioc (0:ℝ) 1
  have hTS : T ⊆ S := prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self
  have hcompact : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have hle : (∫ a in T, f a) ≤ ∫ a in T, g a := by
    apply setIntegral_mono_on ((hcf.integrableOn_compact hcompact).mono_set hTS)
      ((hcg.continuousOn.integrableOn_compact hcompact).mono_set hTS)
      (measurableSet_Ioc.prod measurableSet_Ioc)
    intro a ha
    dsimp [f,g]
    rw [← hdpow]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hd) (hD a (hTS ha)) (by norm_num)) (sq_nonneg _)
  have hfi : IntegrableOn f T := (hcf.integrableOn_compact hcompact).mono_set hTS
  change Integrable f (volume.restrict T) at hfi
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict] at hfi
  change (∫ a, f a ∂volume.restrict T) ≤ ∫ a, g a ∂volume.restrict T at hle
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod _ hfi] at hle
  have hint : (∫ a, g a ∂(volume.restrict (Ioc (0:ℝ) Real.pi)).prod
      (volume.restrict (Ioc (0:ℝ) 1))) = (Real.pi/2)*(d^5)⁻¹ := by
    change (∫ a : Plane, (fun θ => Real.sin θ^2*(d^5)⁻¹) a.1 ∂_) = _
    rw [integral_fun_fst (fun θ : ℝ => Real.sin θ^2*(d^5)⁻¹),
      measureReal_restrict_apply_univ, Real.volume_real_Ioc, sub_zero, max_eq_left zero_le_one, one_smul,
      ← intervalIntegral.integral_of_le Real.pi_pos.le, intervalIntegral.integral_mul_const, integral_sin_sq]
    simp
  rw [hint, ← intervalIntegral.integral_of_le Real.pi_pos.le] at hle
  simp_rw [← intervalIntegral.integral_of_le zero_le_one] at hle
  rw [meridionalGreen_eq_positive_integral hr hz hr' hz' hne]
  refine (mul_le_mul_of_nonneg_left hle (by positivity)).trans_eq ?_
  change (3/Real.pi)*x.1^2*y.1^2*x.2*y.2*((Real.pi/2)*(d^5)⁻¹) = _ / d^5
  field_simp [Real.pi_ne_zero, hd.ne']

private theorem layer_mass (b q : ℝ) (hb : 0 < b) (hq : 0 ≤ q) :
    (∫ τ in Ioc (0:ℝ) b, ({τ : ℝ | τ ≤ q}).indicator (fun τ => 5*τ^4) τ) =
      b^5 * min 1 ((q/b)^5) := by
  have hmeas : MeasurableSet {τ : ℝ | τ ≤ q} := measurableSet_Iic
  rw [integral_indicator hmeas, restrict_restrict hmeas]
  have hset : {τ : ℝ | τ ≤ q} ∩ Ioc 0 b = Ioc 0 (min b q) := by
    ext τ
    simp only [mem_inter_iff, mem_setOf_eq, mem_Ioc, le_min_iff]
    tauto
  rw [hset, ← intervalIntegral.integral_of_le (le_min hb.le hq),
    intervalIntegral.integral_const_mul, integral_pow]
  by_cases h : b ≤ q
  · rw [min_eq_left h, min_eq_left (by
      have ht : 1 ≤ q/b := (le_div_iff₀ hb).mpr (by simpa using h)
      simpa using pow_le_pow_left₀ zero_le_one ht 5)]
    ring
  · have h' := le_of_not_ge h
    rw [min_eq_right h', min_eq_right (by
      have ht : q/b ≤ 1 := (div_le_iff₀ hb).mpr (by simpa using h')
      simpa using pow_le_pow_left₀ (div_nonneg hq hb.le) ht 5), div_pow]
    field_simp [hb.ne']
    norm_num

private theorem weighted_layer_le {μ : Measure Plane} [IsFiniteMeasure μ] {R w : Plane → ℝ}
    (hR : Measurable R) (hRpos : ∀ Y, 0 ≤ R Y) (hw : Measurable w) (hwi : Integrable w μ)
    {b C : ℝ} (hb : 0 < b)
    (htail : ∀ τ > 0, (∫ Y in {Y | τ ≤ R Y}, w Y ∂μ) ≤ 7*τ^(-(5/2:ℝ))*C) :
    (∫ Y, w Y * min 1 ((R Y/b)^5) ∂μ) ≤ 14*b^(-(5/2:ℝ))*C := by
  let ν := volume.restrict (Ioc (0:ℝ) b)
  let f (Y : Plane) (τ : ℝ) := ({τ : ℝ | τ ≤ R Y}).indicator (fun τ => 5*τ^4) τ * w Y
  have hfm : Measurable (Function.uncurry f) := by
    change Measurable (fun p : Plane × ℝ =>
      ({τ : ℝ | τ ≤ R p.1}).indicator (fun τ => 5*τ^4) p.2 * w p.1)
    have hs : MeasurableSet {p : Plane × ℝ | p.2 ≤ R p.1} :=
      measurableSet_le measurable_snd (hR.comp measurable_fst)
    have he (p : Plane × ℝ) : ({τ : ℝ | τ ≤ R p.1}).indicator (fun τ => 5*τ^4) p.2 =
        ({p : Plane × ℝ | p.2 ≤ R p.1}).indicator (fun p => 5*p.2^4) p := by
      by_cases h : p.2 ≤ R p.1 <;> simp [h]
    simp_rw [he]
    exact ((measurable_const.mul (measurable_snd.pow_const 4)).indicator hs).mul (hw.comp measurable_fst)
  have hτi : Integrable (fun τ : ℝ => 5*τ^4) ν :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hb.le).mp
      ((continuous_const.mul (continuous_id.pow 4)).intervalIntegrable _ _)
  have hfi : Integrable (Function.uncurry f) (μ.prod ν) := by
    refine (hwi.mul_prod hτi).mono hfm.aestronglyMeasurable ?_
    filter_upwards with p
    by_cases h : p.2 ≤ R p.1
    · simp [Function.uncurry, f, indicator_of_mem (show p.2 ∈ {τ : ℝ | τ ≤ R p.1} from h), mul_comm]
    · simp [Function.uncurry, f, indicator_of_notMem (show p.2 ∉ {τ : ℝ | τ ≤ R p.1} from h)]
      positivity
  have hwgt (Y : Plane) : (∫ τ, f Y τ ∂ν) = b^5*(w Y*min 1 ((R Y/b)^5)) := by
    dsimp [f, ν]
    rw [integral_mul_const, layer_mass b (R Y) hb (hRpos Y)]
    ring
  have hext (τ : ℝ) : (∫ Y, f Y τ ∂μ) = (5*τ^4)*(∫ Y in {Y | τ ≤ R Y}, w Y ∂μ) := by
    have he : (fun Y => f Y τ) =
        fun Y => (5*τ^4)*({Y | τ ≤ R Y}).indicator w Y := by
      funext Y
      by_cases h : τ ≤ R Y <;> simp [f,h]
    have hs : MeasurableSet {Y | τ ≤ R Y} := measurableSet_le measurable_const hR
    rw [he, integral_const_mul, integral_indicator hs]
  have hswap := integral_integral_swap hfi
  simp_rw [hwgt, hext] at hswap
  rw [integral_const_mul] at hswap
  have houter : Integrable (fun τ => (5*τ^4)*(∫ Y in {Y | τ ≤ R Y}, w Y ∂μ)) ν := by
    have hh := hfi.swap.integral_prod_left
    change Integrable (fun τ => ∫ Y, f Y τ ∂μ) ν at hh
    simpa only [hext] using hh
  have hcomp : Integrable (fun τ : ℝ => 35*C*τ^(3/2:ℝ)) ν :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hb.le).mp
      ((continuous_const.mul (Real.continuous_rpow_const (by norm_num))).intervalIntegrable _ _)
  have hbound := integral_mono_ae houter hcomp (show
      ∀ᵐ τ ∂ν, (5*τ^4)*(∫ Y in {Y | τ ≤ R Y}, w Y ∂μ) ≤ 35*C*τ^(3/2:ℝ) from by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioc (a := (0:ℝ)) (b := b))]
      with τ hτ
    refine (mul_le_mul_of_nonneg_left (htail τ hτ.1) (by positivity)).trans_eq ?_
    have hre : τ^(4:ℕ)*τ^(-(5/2:ℝ)) = τ^(3/2:ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hτ.1]
      norm_num
    linear_combination 35*C*hre)
  rw [← hswap] at hbound
  have hcalc : (∫ τ : ℝ, 35*C*τ^(3/2:ℝ) ∂ν) = 14*b^(5/2:ℝ)*C := by
    rw [show ν = volume.restrict (Ioc (0:ℝ) b) from rfl, ← intervalIntegral.integral_of_le hb.le,
      intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by norm_num : -1 < (3/2:ℝ))),
      show (3/2:ℝ)+1 = 5/2 by norm_num, Real.zero_rpow (by norm_num : (5/2:ℝ) ≠ 0)]
    ring
  rw [hcalc] at hbound
  have hpow : b^(5:ℕ)*b^(-(5/2:ℝ)) = b^(5/2:ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hb]
    norm_num
  apply (le_of_mul_le_mul_left ?_ (pow_pos hb 5))
  convert hbound using 1
  linear_combination 14*C*hpow

theorem green_div_radius_le {x y : Plane} (hr : 0 < x.1) (hz : 0 < x.2)
    (hr' : 0 < y.1) (hz' : 0 < y.2) (hcone : 2*x.2 ≤ x.1)
    (hfar : meridionalRadius x/5 ≤ meridionalRadius (x-y)) :
    meridionalGreen x y / meridionalRadius x ≤
      ((3/8:ℝ)*6^5*meridionalRadius x^2) *
        (halfAxialKernel y * min 1 ((meridionalRadius y / meridionalRadius x)^5)) := by
  let b := meridionalRadius x
  let q := meridionalRadius y
  let d := meridionalRadius (x-y)
  let m := max b q
  have hb : 0 < b := meridionalRadius_pos (by intro he; simpa [he] using hr.ne')
  have hq : 0 < q := meridionalRadius_pos (by intro he; simpa [he] using hr'.ne')
  have hd : 0 < d := (by positivity : 0 < b/5).trans_le hfar
  have hm : 0 < m := hb.trans_le (le_max_left _ _)
  have hne : x ≠ y := by
    intro he
    simp [d, he, meridionalRadius] at hd
  have hmd : m/6 ≤ d := by
    have hqbd : q ≤ b+d := radius_le_add_distance x y
    have hbd : b/5 ≤ d := hfar
    exact (div_le_iff₀ (by norm_num)).mpr (max_le (by linarith) (by linarith))
  have hinv : (d^5)⁻¹ ≤ (6:ℝ)^5 * (m^5)⁻¹ := by
    have hh := (inv_le_inv₀ (pow_pos hd 5) (pow_pos (by positivity : 0 < m/6) 5)).mpr
      (pow_le_pow_left₀ (by positivity) hmd 5)
    rwa [div_pow, inv_div, div_eq_mul_inv] at hh
  have hmin : q^5 * (m^5)⁻¹ = min 1 ((q/b)^5) := by
    dsimp only [m]
    rw [div_pow, ← div_eq_mul_inv]
    rcases le_total b q with h | h
    · rw [max_eq_right h, div_self (pow_ne_zero _ hq.ne'), min_eq_left]
      apply (le_div_iff₀ (pow_pos hb _)).mpr
      simpa using pow_le_pow_left₀ hb.le h 5
    · rw [max_eq_left h, min_eq_right]
      apply (div_le_iff₀ (pow_pos hb _)).mpr
      simpa using pow_le_pow_left₀ hq.le h 5
  have hnum : x.1^2*x.2 / b ≤ (3/8:ℝ)*b^2 := by
    apply (div_le_iff₀ hb).mpr
    convert cone_cubic hz hcone using 1
    dsimp [b]
    ring
  change meridionalGreen x y / b ≤ ((3/8:ℝ)*6^5*b^2) *
    (halfAxialKernel y * min 1 ((q/b)^5))
  calc
    _ ≤ ((3/2:ℝ)*y.1^2*y.2) * ((x.1^2*x.2/b)*(d^5)⁻¹) := by
      convert div_le_div_of_nonneg_right (meridionalGreen_le_distance_pow hr hz hr' hz' hne) hb.le
        using 1
      dsimp [d]
      simp only [div_eq_mul_inv]
      ring
    _ ≤ ((3/2:ℝ)*y.1^2*y.2) * (((3/8:ℝ)*b^2)*((6:ℝ)^5*(m^5)⁻¹)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hnum hinv (by positivity) (by positivity)) (by positivity)
    _ = _ := by
      rw [← hmin]
      change _ = _ * ((((3/2:ℝ)*y.1^2*y.2)/q^5) * (q^5*(m^5)⁻¹))
      field_simp [hq.ne']

theorem measurable_green_at (x : Plane) : Measurable (meridionalGreen x) := by
  have hm (a : Bool) : Measurable (fun p : Plane × ℝ =>
      Real.cos p.2 * verticalPairDenominator a x p.1 p.2 ^ (-(1/2:ℝ))) := by
    cases a <;> simp [verticalPairDenominator, verticalPairHorizontal] <;> fun_prop
  have hi (a : Bool) : Measurable (fun y : Plane => ∫ θ in (0:ℝ)..Real.pi,
      Real.cos θ * verticalPairDenominator a x y θ ^ (-(1/2:ℝ))) := by
    simp_rw [intervalIntegral.integral_of_le Real.pi_pos.le]
    exact ((hm a).stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (Ioc (0:ℝ) Real.pi))).measurable
  exact ((measurable_const.mul measurable_fst).div_const _).mul ((hi false).sub (hi true))

/-- The distant Green potential of a transported Euler ring, with a coefficient
smaller than the one in Step 2. The lower edge of the observation cone suffices. -/
theorem euler_ring_far_potential_strong_le {α B s ζ : ℝ} (χ : RingCutoff) (hp : 0 < α)
    (hα : α < 1/3) (n : ℕ) {I : Set ℝ} {u₀ : Space → Space} {u : Space → ℝ → Space}
    {p : Space → ℝ → ℝ} {φ : Plane → ℝ → Plane} (he : ClassicalEulerOn α I u₀ u p)
    (hn : NoSwirlOn I u) (hf : IsMeridionalFlowOn I u φ) (hI : Icc 0 B ⊆ I) (hs : s ∈ Icc 0 B)
    (hplane : ∀ t ∈ Icc 0 B, ∀ r : ℝ, u (meridionalEmbedding (r,0)) t 2 = 0)
    {x : Plane} (hz : 0 < x.2) (hcone : 2*x.2 ≤ x.1) (hζ : 0 < ζ)
    (hcut : ζ/2 ≤ meridionalRadius x) :
    let μ := ringMeasure α χ n
    let b := meridionalRadius x
    b⁻¹ * (∫ Y in {Y | b/5 ≤ meridionalRadius (x-φ Y s)}, meridionalGreen x (φ Y s) ∂μ) ≤
      (21/4:ℝ)*6^5*Real.sqrt 2*ζ^(-(1/2:ℝ)) *
        Real.sqrt (2*Real.pi*(∫ Y, ∫ Y', meridionalGreen (φ Y s) (φ Y' s) ∂μ ∂μ)) := by
  let μ := ringMeasure α χ n
  letI := ringMeasure_isFiniteMeasure α χ n hp hα
  let b := meridionalRadius x
  let R (Y : Plane) := meridionalRadius (φ Y s)
  let w (Y : Plane) := halfAxialKernel (φ Y s)
  let S := {Y | b/5 ≤ meridionalRadius (x-φ Y s)}
  let C := Real.sqrt (2*Real.pi*(∫ Y, ∫ Y', meridionalGreen (φ Y s) (φ Y' s) ∂μ ∂μ))
  let g (Y : Plane) := S.indicator (fun Y => meridionalGreen x (φ Y s) / b) Y
  let f (Y : Plane) := w Y*min 1 ((R Y/b)^5)
  have hb : 0 < b := (by positivity : 0 < ζ/2).trans_le hcut
  have hr : 0 < x.1 := by linarith
  have hφ := (hf.2.1 s (hI hs)).continuous
  have hS : MeasurableSet S := measurableSet_le measurable_const
    (continuous_radius.comp (continuous_const.sub hφ)).measurable
  have hpos (Y : Plane) (hY : Y ∈ upperRing α χ n) : 0 < (φ Y s).1 ∧ 0 < (φ Y s).2 :=
    meridionalFlow_positive_quadrant he hn hf hI hplane hs hY.1 hY.2.1
  have hmem := ringMeasure_ae_mem_upperRing α χ n
  have hR : Measurable R := (continuous_radius.comp hφ).measurable
  have hw : Measurable w := by
    change Measurable (fun Y => (3/2:ℝ)*(φ Y s).1^2*(φ Y s).2/(R Y)^5)
    exact ((measurable_const.mul (hφ.measurable.fst.pow_const 2)).mul hφ.measurable.snd).div (hR.pow_const 5)
  have hwi : Integrable w μ := by
    simpa only [w, halfAxialKernel_eq_axialKernel, div_eq_mul_inv] using
      (transportedRing_label_kernel_integrable χ hp hα n hφ.continuousOn
        (fun Y hY => (hpos Y hY).2)).mul_const ((2:ℝ)⁻¹)
  have hfi : Integrable f μ := by
    refine hwi.mono (hw.mul (measurable_const.min ((hR.div_const b).pow_const 5))).aestronglyMeasurable ?_
    filter_upwards with Y
    have hmin : 0 ≤ min 1 ((R Y/b)^5) := le_min zero_le_one (by
      exact pow_nonneg (div_nonneg (norm_nonneg _) hb.le) _)
    change ‖w Y * min 1 ((R Y/b)^5)‖ ≤ ‖w Y‖
    rw [norm_mul, Real.norm_eq_abs (min 1 ((R Y/b)^5)), abs_of_nonneg hmin]
    exact mul_le_of_le_one_right (norm_nonneg _) (min_le_left _ _)
  have hbound : ∀ᵐ Y ∂μ, 0 ≤ g Y ∧ g Y ≤ ((3/8:ℝ)*6^5*b^2)*f Y := by
    filter_upwards [hmem] with Y hY
    obtain ⟨hr',hz'⟩ := hpos Y hY
    by_cases hfar : Y ∈ S
    · have hd : 0 < meridionalRadius (x-φ Y s) := (by positivity : 0 < b/5).trans_le hfar
      have hne : x ≠ φ Y s := by
        intro heq
        simp [heq, meridionalRadius] at hd
      rw [show g Y = meridionalGreen x (φ Y s)/b from indicator_of_mem hfar _]
      exact ⟨div_nonneg (meridionalGreen_pos hr hz hr' hz' hne).le hb.le,
        green_div_radius_le hr hz hr' hz' hcone hfar⟩
    · rw [show g Y = 0 from indicator_of_notMem hfar _]
      have hRpos : 0 ≤ R Y := norm_nonneg _
      have hwpos : 0 ≤ w Y := by
        change 0 ≤ (3/2:ℝ)*(φ Y s).1^2*(φ Y s).2/(R Y)^5
        positivity
      refine ⟨le_rfl, ?_⟩
      dsimp [f]
      positivity
  have hgi : Integrable g μ := by
    refine (hfi.const_mul ((3/8:ℝ)*6^5*b^2)).mono'
      (((measurable_green_at x).comp hφ.measurable).div_const b |>.indicator hS).aestronglyMeasurable ?_
    filter_upwards [hbound] with Y hY
    simpa only [Real.norm_eq_abs, abs_of_nonneg hY.1] using hY.2
  have hi := integral_mono_ae hgi (hfi.const_mul ((3/8:ℝ)*6^5*b^2)) (hbound.mono fun _ hY => hY.2)
  rw [integral_const_mul] at hi
  have hlayer : (∫ Y, f Y ∂μ) ≤ 14*b^(-(5/2:ℝ))*C :=
    weighted_layer_le hR (fun _ => norm_nonneg _) hw hwi hb
      (fun τ hτ => euler_ring_tail_strain_le χ hp hα n he hn hf hI hs hplane hτ)
  have hsimpl : b^(2:ℕ)*b^(-(5/2:ℝ)) = b^(-(1/2:ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hb]
    norm_num
  have hbr : b^(-(1/2:ℝ)) ≤ Real.sqrt 2 * ζ^(-(1/2:ℝ)) := by
    refine (Real.rpow_le_rpow_of_nonpos (by positivity : 0 < ζ/2) hcut (by norm_num)).trans_eq ?_
    rw [Real.div_rpow hζ.le (by norm_num), Real.sqrt_eq_rpow, Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
    rw [div_inv_eq_mul, mul_comm]
  change b⁻¹*(∫ Y in S, meridionalGreen x (φ Y s) ∂μ) ≤ _ * C
  calc
    _ = ∫ Y, g Y ∂μ := by rw [show (∫ Y, g Y ∂μ) = _ from integral_indicator hS, integral_div]; ring
    _ ≤ ((3/8:ℝ)*6^5*b^2)*(∫ Y, f Y ∂μ) := hi
    _ ≤ ((3/8:ℝ)*6^5*b^2)*(14*b^(-(5/2:ℝ))*C) := mul_le_mul_of_nonneg_left hlayer (by positivity)
    _ = ((21/4:ℝ)*6^5)*b^(-(1/2:ℝ))*C := by linear_combination ((21/4:ℝ)*6^5*C)*hsimpl
    _ ≤ _ := by
      simpa only [mul_assoc] using
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbr
          (by positivity : 0 ≤ (21/4:ℝ)*6^5)) (show 0 ≤ C from Real.sqrt_nonneg _)

/-- Far-field bound for the Green potential. -/
theorem euler_ring_far_potential_le {α B s ζ : ℝ} (χ : RingCutoff) (hp : 0 < α)
    (hα : α < 1/3) (n : ℕ) {I : Set ℝ} {u₀ : Space → Space} {u : Space → ℝ → Space}
    {p : Space → ℝ → ℝ} {φ : Plane → ℝ → Plane} (he : ClassicalEulerOn α I u₀ u p)
    (hn : NoSwirlOn I u) (hf : IsMeridionalFlowOn I u φ) (hI : Icc 0 B ⊆ I) (hs : s ∈ Icc 0 B)
    (hplane : ∀ t ∈ Icc 0 B, ∀ r : ℝ, u (meridionalEmbedding (r,0)) t 2 = 0)
    {x : Plane} (hz : 0 < x.2) (hcone : 2*x.2 ≤ x.1) (hζ : 0 < ζ)
    (hcut : ζ/2 ≤ meridionalRadius x) :
    let μ := ringMeasure α χ n
    let b := meridionalRadius x
    b⁻¹ * (∫ Y in {Y | b/5 ≤ meridionalRadius (x-φ Y s)}, meridionalGreen x (φ Y s) ∂μ) ≤
      (28/5:ℝ)*6^5*Real.sqrt 2*ζ^(-(1/2:ℝ)) *
        Real.sqrt (2*Real.pi*(∫ Y, ∫ Y', meridionalGreen (φ Y s) (φ Y' s) ∂μ ∂μ)) := by
  refine (euler_ring_far_potential_strong_le χ hp hα n he hn hf hI hs hplane hz hcone hζ hcut).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by norm_num : (21/4:ℝ) ≤ 28/5) (by positivity : 0 ≤ (6:ℝ)^5)) (Real.sqrt_nonneg _))
      (Real.rpow_nonneg hζ.le _)) (Real.sqrt_nonneg _)

/-- The improved far coefficient and the manuscript's near coefficient add to
less than 59000, uniformly in the threshold. -/
theorem green_far_potential_step_two_margin : (21/4:ℝ)*6^5*Real.sqrt 2 + 1100 < 59000 := by
  have hs : Real.sqrt 2 < (99/70:ℝ) := (sq_lt_sq₀ (Real.sqrt_nonneg _) (by norm_num)).mp (by
    rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    norm_num)
  nlinarith only [hs]

end
end EulerBlowup
