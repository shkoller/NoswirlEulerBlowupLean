import EulerBlowup.GreenScaling
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! The one-endpoint dilation derivative of the meridional Green function. -/
namespace EulerBlowup
open Set Filter MeasureTheory
open scoped Topology
noncomputable section
local notation "Plane" => ℝ × ℝ

/-- The Euclidean length of a meridional point. -/
def meridionalRadius (x : Plane) : ℝ :=
  ‖(WithLp.toLp 2 ![x.1, x.2] : EuclideanSpace ℝ (Fin 2))‖

theorem meridionalRadius_sq (x : Plane) : meridionalRadius x ^ 2 = x.1^2 + x.2^2 := by
  simp [meridionalRadius, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

theorem meridionalRadius_pos {x : Plane} (hx : x ≠ 0) : 0 < meridionalRadius x := by
  have h₀ : 0 ≤ meridionalRadius x := norm_nonneg _
  by_contra! h
  have hzero := le_antisymm h h₀
  have hs := meridionalRadius_sq x
  rw [hzero] at hs
  apply hx
  apply Prod.ext
  · change x.1 = 0
    nlinarith [sq_nonneg x.2]
  · change x.2 = 0
    nlinarith [sq_nonneg x.1]

/-- The positive double integral with the indicated power of the denominator. -/
def greenPowerIntegral (p : ℝ) (x y : Plane) : ℝ :=
  ∫ θ in (0:ℝ)..Real.pi, ∫ τ in (0:ℝ)..1, Real.sin θ^2 * greenDenominator x y θ τ ^ p

private def greenDenominatorSlope (x y : Plane) (c θ τ : ℝ) : ℝ :=
  2*c*(meridionalRadius x)^2 +
    (greenDenominator x y θ τ - (meridionalRadius x)^2 - (meridionalRadius y)^2)

theorem greenDenominator_eq_height_interpolation (x y : Plane) (θ τ : ℝ) :
    greenDenominator x y θ τ =
      (x.1-y.1)^2 + 2*x.1*y.1*(1-Real.cos θ) +
        (1-τ)*(x.2-y.2)^2 + τ*(x.2+y.2)^2 := by
  simp [greenDenominator, verticalPairDenominator, verticalPairHorizontal]
  ring

theorem greenDenominator_ge_distance_sq {x y : Plane} (hr : 0 ≤ x.1) (hz : 0 ≤ x.2)
    (hr' : 0 ≤ y.1) (hz' : 0 ≤ y.2) (θ : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) :
    meridionalRadius (x-y)^2 ≤ greenDenominator x y θ τ := by
  have hab := sub_nonneg.mpr (Real.cos_le_one θ)
  rw [meridionalRadius_sq]
  simp only [greenDenominator, verticalPairDenominator, verticalPairHorizontal, Bool.false_eq_true, if_false,
    Prod.fst_sub, Prod.snd_sub]
  nlinarith only [show 0 ≤ 2*x.1*y.1*(1-Real.cos θ) by positivity, show 0 ≤ 4*τ*x.2*y.2 by positivity]

private theorem greenDenominator_scale_expansion (x y : Plane) (c θ τ : ℝ) :
    greenDenominator (c • x) y θ τ =
      c^2*(meridionalRadius x)^2 + (meridionalRadius y)^2 +
        c*(greenDenominator x y θ τ - (meridionalRadius x)^2 - (meridionalRadius y)^2) := by
  simp [greenDenominator, verticalPairDenominator, verticalPairHorizontal, meridionalRadius_sq]
  ring

private theorem greenDenominator_hasDerivAt_scale (x y : Plane) (c θ τ : ℝ) :
    HasDerivAt (fun t : ℝ => greenDenominator (t • x) y θ τ) (greenDenominatorSlope x y c θ τ) c := by
  simp_rw [greenDenominator_scale_expansion x y _ θ τ]
  let a := (meridionalRadius x)^2
  let b := (meridionalRadius y)^2
  let k := greenDenominator x y θ τ - a - b
  have hp := ((((hasDerivAt_id c).pow 2).mul_const a).add_const b).add
    ((hasDerivAt_id c).mul_const k)
  convert hp using 1
  simp [greenDenominatorSlope, a, b, k]

theorem greenDenominator_hasDerivAt_dilate_left (x y : Plane) (θ τ : ℝ) :
    HasDerivAt (fun t : ℝ => greenDenominator (t • x) y θ τ)
      (greenDenominator x y θ τ + (meridionalRadius x)^2 - (meridionalRadius y)^2) 1 := by
  convert greenDenominator_hasDerivAt_scale x y 1 θ τ using 1
  unfold greenDenominatorSlope
  ring

def greenAngularHeight : Set Plane := Icc 0 Real.pi ×ˢ Icc 0 1

private theorem greenAngularHeight_compact : IsCompact greenAngularHeight := isCompact_Icc.prod isCompact_Icc

theorem integrableOn_greenPower {x y : Plane} (p : ℝ)
    (hr : 0 ≤ x.1) (hz : 0 ≤ x.2) (hr' : 0 ≤ y.1) (hz' : 0 ≤ y.2) (hxy : x ≠ y) :
    IntegrableOn (fun a : Plane => Real.sin a.1^2 * greenDenominator x y a.1 a.2 ^ p)
      greenAngularHeight := by
  let f := fun a : Plane => Real.sin a.1^2 * greenDenominator x y a.1 a.2 ^ p
  have hb : Continuous (fun a : Plane => greenDenominator x y a.1 a.2) := by
    unfold greenDenominator verticalPairDenominator verticalPairHorizontal
    fun_prop
  have hcont : ContinuousOn f greenAngularHeight := by
    apply (Real.continuous_sin.comp continuous_fst).pow 2 |>.continuousOn.mul
    apply hb.continuousOn.rpow_const
    intro a ha
    have hτ : 0 ≤ a.2 := ha.2.1
    exact Or.inl ((sq_pos_of_pos (meridionalRadius_pos (sub_ne_zero.mpr hxy))).trans_le
      (greenDenominator_ge_distance_sq hr hz hr' hz' a.1 hτ)).ne'
  exact hcont.integrableOn_compact greenAngularHeight_compact

theorem greenPowerIntegral_eq_setIntegral {x y : Plane} (p : ℝ)
    (hr : 0 ≤ x.1) (hz : 0 ≤ x.2) (hr' : 0 ≤ y.1) (hz' : 0 ≤ y.2) (hxy : x ≠ y) :
    greenPowerIntegral p x y =
      ∫ a in greenAngularHeight, Real.sin a.1^2 * greenDenominator x y a.1 a.2 ^ p := by
  let f := fun a : Plane => Real.sin a.1^2 * greenDenominator x y a.1 a.2 ^ p
  have hi : IntegrableOn f greenAngularHeight := integrableOn_greenPower p hr hz hr' hz' hxy
  unfold greenAngularHeight at hi ⊢
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hi
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod f hi]
  simp only [greenPowerIntegral, intervalIntegral.integral_of_le Real.pi_pos.le,
    intervalIntegral.integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc]
  rfl

private theorem greenScale_nhds {x y : Plane} (hxy : x ≠ y) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Metric.closedBall (1:ℝ) ε, 0 < t ∧ t • x ≠ y := by
  have hm : (Ioi (0:ℝ) ∩ (fun t : ℝ => t • x) ⁻¹' ({y}ᶜ : Set Plane)) ∈ 𝓝 (1:ℝ) := by
    refine inter_mem (Ioi_mem_nhds zero_lt_one) ?_
    exact (((isClosed_singleton (x := y)).isOpen_compl.preimage
      (continuous_id.smul continuous_const))).mem_nhds (by simpa)
  obtain ⟨δ, hd, hsub⟩ := Metric.mem_nhds_iff.mp hm
  refine ⟨δ/2, by positivity, fun t ht => ?_⟩
  have h := hsub (Metric.closedBall_subset_ball (by linarith) ht)
  exact ⟨h.1, fun he => h.2 (by simpa using he)⟩

private theorem hasDerivAt_greenPowerIntegral_scale {x y : Plane}
    (hr : 0 < x.1) (hz : 0 < x.2) (hr' : 0 < y.1) (hz' : 0 < y.2) (hxy : x ≠ y) :
    HasDerivAt (fun t : ℝ => greenPowerIntegral (-(5/2:ℝ)) (t • x) y)
      ((-(5/2:ℝ)) * greenPowerIntegral (-(5/2:ℝ)) x y +
        (5/2:ℝ) * ((meridionalRadius y)^2 - (meridionalRadius x)^2) *
          greenPowerIntegral (-(7/2:ℝ)) x y) 1 := by
  obtain ⟨ε,hε,hball⟩ := greenScale_nhds hxy
  let K := Metric.closedBall (1:ℝ) ε
  let S := greenAngularHeight
  let D := fun (t : ℝ) (a : Plane) => greenDenominator (t • x) y a.1 a.2
  let F := fun (t : ℝ) (a : Plane) => Real.sin a.1^2 * (D t a)^(-(5/2:ℝ))
  let F' := fun (t : ℝ) (a : Plane) => Real.sin a.1^2 *
    ((-(5/2:ℝ)) * (D t a)^(-(7/2:ℝ)) * greenDenominatorSlope x y t a.1 a.2)
  have hpos (t : ℝ) (ht : t ∈ K) (a : Plane) (ha : a ∈ S) : 0 < D t a := by
    have htxr : 0 ≤ (t • x).1 := mul_nonneg (hball t ht).1.le hr.le
    have htxz : 0 ≤ (t • x).2 := mul_nonneg (hball t ht).1.le hz.le
    exact (sq_pos_of_pos (meridionalRadius_pos (sub_ne_zero.mpr (hball t ht).2))).trans_le
      (greenDenominator_ge_distance_sq htxr htxz hr'.le hz'.le _ ha.2.1)
  have hDc : Continuous (fun p : ℝ × Plane => D p.1 p.2) := by
    simp only [D, greenDenominator, verticalPairDenominator, verticalPairHorizontal,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Bool.false_eq_true, if_false]
    fun_prop
  have hsc : Continuous (fun p : ℝ × Plane => greenDenominatorSlope x y p.1 p.2.1 p.2.2) := by
    unfold greenDenominatorSlope greenDenominator verticalPairDenominator verticalPairHorizontal
    fun_prop
  have hFc : ContinuousOn (fun p : ℝ × Plane => F p.1 p.2) (K ×ˢ S) :=
    (Real.continuous_sin.comp (continuous_fst.comp continuous_snd)).pow 2 |>.continuousOn.mul
      (hDc.continuousOn.rpow_const fun p hp => Or.inl (hpos p.1 hp.1 p.2 hp.2).ne')
  have hF'c : ContinuousOn (fun p : ℝ × Plane => F' p.1 p.2) (K ×ˢ S) :=
    (Real.continuous_sin.comp (continuous_fst.comp continuous_snd)).pow 2 |>.continuousOn.mul
      ((continuousOn_const.mul (hDc.continuousOn.rpow_const
        fun p hp => Or.inl (hpos p.1 hp.1 p.2 hp.2).ne')).mul hsc.continuousOn)
  have hS : IsCompact S := greenAngularHeight_compact
  have hKm : IsCompact K := isCompact_closedBall _ _
  have h₁ : (1:ℝ) ∈ K := Metric.mem_closedBall_self hε.le
  have hsec {g : ℝ → Plane → ℝ}
      (hg : ContinuousOn (fun p : ℝ × Plane => g p.1 p.2) (K ×ˢ S)) {t : ℝ} (ht : t ∈ K) :
      ContinuousOn (g t) S :=
    hg.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ ha => ⟨ht,ha⟩)
  obtain ⟨C,hC⟩ := (hKm.prod hS).exists_bound_of_continuousOn hF'c
  let μ := (volume : Measure Plane).restrict S
  letI : IsFiniteMeasure μ := ⟨by rw [Measure.restrict_apply_univ]; exact hS.measure_lt_top⟩
  let U := Metric.ball (1:ℝ) ε
  have hU : U ∈ 𝓝 (1:ℝ) := Metric.ball_mem_nhds _ hε
  have hUK : U ⊆ K := Metric.ball_subset_closedBall
  have hae : ∀ᵐ a ∂μ, a ∈ S := ae_restrict_mem hS.measurableSet
  have hd : HasDerivAt (fun t => ∫ a, F t a ∂μ) (∫ a, F' 1 a ∂μ) 1 := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (s := U)
      (F := F) (F' := F') (bound := fun _ => C) hU
      (Filter.Eventually.mono hU (fun _ ht => (hsec hFc (hUK ht)).aestronglyMeasurable hS.measurableSet))
      ((hsec hFc h₁).integrableOn_compact hS) ((hsec hF'c h₁).aestronglyMeasurable hS.measurableSet)
      (hae.mono (fun a ha t ht => hC (t,a) ⟨hUK ht,ha⟩)) (integrable_const C) ?_).2
    apply hae.mono
    intro a ha t ht
    have hb := (greenDenominator_hasDerivAt_scale x y t a.1 a.2).rpow_const (p := -(5/2:ℝ))
      (Or.inl (hpos t (hUK ht) a ha).ne')
    convert hb.const_mul (Real.sin a.1^2) using 1
    simp only [F', D, show (-(5/2:ℝ))-1 = -(7/2) by norm_num]
    ring
  have hval (p : ℝ) : Integrable (fun a : Plane => Real.sin a.1^2 * greenDenominator x y a.1 a.2 ^ p) μ :=
    integrableOn_greenPower p hr.le hz.le hr'.le hz'.le hxy
  have heval :
      (∫ a, F' 1 a ∂μ) = (-(5/2:ℝ))*greenPowerIntegral (-(5/2:ℝ)) x y +
        (5/2:ℝ)*((meridionalRadius y)^2-(meridionalRadius x)^2)*greenPowerIntegral (-(7/2:ℝ)) x y := by
    rw [greenPowerIntegral_eq_setIntegral _ hr.le hz.le hr'.le hz'.le hxy,
      greenPowerIntegral_eq_setIntegral _ hr.le hz.le hr'.le hz'.le hxy]
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add
      ((hval _).const_mul (-(5/2:ℝ))) ((hval _).const_mul ((5/2:ℝ)*((meridionalRadius y)^2-(meridionalRadius x)^2)))]
    apply integral_congr_ae
    filter_upwards [hae] with a ha
    let B := greenDenominator x y a.1 a.2
    have hB : 0 < B := by simpa [B,D] using hpos 1 h₁ a ha
    have hpow : B^(-(7/2:ℝ))*B = B^(-(5/2:ℝ)) := by
      calc
        B^(-(7/2:ℝ))*B = B^(-(7/2:ℝ))*B^(1:ℝ) := by rw [Real.rpow_one]
        _ = B^(-(5/2:ℝ)) := by rw [← Real.rpow_add hB]; norm_num
    simp only [F',D, one_smul, greenDenominatorSlope]
    change Real.sin a.1^2 * ((-(5/2:ℝ))*B^(-(7/2:ℝ)) *
      (2*1*(meridionalRadius x)^2+(B-(meridionalRadius x)^2-(meridionalRadius y)^2))) =
      (-(5/2:ℝ))*(Real.sin a.1^2 * B^(-(5/2:ℝ))) +
        (5/2:ℝ)*((meridionalRadius y)^2-(meridionalRadius x)^2)*(Real.sin a.1^2 * B^(-(7/2:ℝ)))
    rw [← hpow]
    ring
  rw [heval] at hd
  apply hd.congr_of_eventuallyEq
  filter_upwards [hU] with t ht
  have h := hball t (hUK ht)
  exact greenPowerIntegral_eq_setIntegral _ (mul_nonneg h.1.le hr.le) (mul_nonneg h.1.le hz.le) hr'.le hz'.le h.2

/-- The signed correction to one half of the Green function under endpoint dilation. -/
def greenDilationCorrection (x y : Plane) : ℝ :=
  ((meridionalRadius y)^2 - (meridionalRadius x)^2) * (15/(2*Real.pi)) *
    x.1^2*y.1^2*x.2*y.2 * greenPowerIntegral (-(7/2:ℝ)) x y

theorem greenDilationCorrection_swap (x y : Plane) :
    greenDilationCorrection y x = -greenDilationCorrection x y := by
  have hB (θ τ : ℝ) : greenDenominator y x θ τ = greenDenominator x y θ τ := by
    rw [greenDenominator, greenDenominator, verticalPairDenominator_comm]
    ring
  unfold greenDilationCorrection
  simp_rw [show greenPowerIntegral (-(7/2:ℝ)) y x = greenPowerIntegral (-(7/2:ℝ)) x y by
    simp only [greenPowerIntegral, hB]]
  ring

/-- Dilation of the first endpoint differentiates the positive compact integral
with the coefficient `15 / (2 * Real.pi)` in the antisymmetric term. -/
theorem meridionalGreen_hasDerivAt_dilate_left {x y : Plane}
    (hr : 0 < x.1) (hz : 0 < x.2) (hr' : 0 < y.1) (hz' : 0 < y.2) (hxy : x ≠ y) :
    HasDerivAt (fun t : ℝ => meridionalGreen (t • x) y)
      (meridionalGreen x y/2 + greenDilationCorrection x y) 1 := by
  let A := (3/Real.pi)*x.1^2*y.1^2*x.2*y.2
  have h := ((((hasDerivAt_id (1:ℝ)).pow 3).mul_const A).mul
    (hasDerivAt_greenPowerIntegral_scale hr hz hr' hz' hxy))
  have hder : HasDerivAt (fun t : ℝ => (t^3*A)*greenPowerIntegral (-(5/2:ℝ)) (t • x) y)
      (meridionalGreen x y/2 + greenDilationCorrection x y) 1 := by
    convert h using 1
    rw [meridionalGreen_eq_positive_integral hr hz hr' hz' hxy]
    simp only [greenDilationCorrection, A, one_pow, mul_one, Nat.cast_ofNat, one_smul,
      Pi.pow_apply, id_eq, one_mul, greenPowerIntegral]
    field_simp
    ring
  apply hder.congr_of_eventuallyEq
  obtain ⟨ε,hε,hball⟩ := greenScale_nhds hxy
  filter_upwards [Metric.ball_mem_nhds (1:ℝ) hε] with t ht
  have hpos := hball t (Metric.ball_subset_closedBall ht)
  have htr : 0 < (t • x).1 := mul_pos hpos.1 hr
  have htz : 0 < (t • x).2 := mul_pos hpos.1 hz
  rw [meridionalGreen_eq_positive_integral htr htz hr' hz' hpos.2]
  simp only [A, greenPowerIntegral, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

private theorem meridionalRadius_abs_sq_sub_le (x y : Plane) :
    |(meridionalRadius y)^2 - (meridionalRadius x)^2| ≤
      (2 * max (meridionalRadius x) (meridionalRadius y)) * meridionalRadius (x-y) := by
  let e := fun p : Plane => (WithLp.toLp 2 ![p.1, p.2] : EuclideanSpace ℝ (Fin 2))
  have he : e (x-y) = -(e y - e x) := by
    ext i
    fin_cases i <;> simp [e, PiLp.sub_apply]
  have hdist : |meridionalRadius y - meridionalRadius x| ≤ meridionalRadius (x-y) := by
    change |‖e y‖ - ‖e x‖| ≤ ‖e (x-y)‖
    rw [he,norm_neg]
    exact abs_norm_sub_norm_le _ _
  have hn (p : Plane) : 0 ≤ meridionalRadius p := norm_nonneg _
  have hsum : meridionalRadius y + meridionalRadius x ≤
      2*max (meridionalRadius x) (meridionalRadius y) := by
    linarith only [le_max_left (meridionalRadius x) (meridionalRadius y),
      le_max_right (meridionalRadius x) (meridionalRadius y)]
  rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg (hn y) (hn x))]
  exact mul_le_mul hsum hdist (abs_nonneg _)
    ((add_nonneg (hn y) (hn x)).trans hsum)

theorem greenPowerIntegral_nonneg {x y : Plane} (p : ℝ)
    (hr : 0 ≤ x.1) (hz : 0 ≤ x.2) (hr' : 0 ≤ y.1) (hz' : 0 ≤ y.2) (hxy : x ≠ y) :
    0 ≤ greenPowerIntegral p x y := by
  rw [greenPowerIntegral_eq_setIntegral _ hr hz hr' hz' hxy]
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem (μ := (volume : Measure Plane)) greenAngularHeight_compact.measurableSet] with a ha
  exact mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (le_trans (sq_nonneg _)
    (greenDenominator_ge_distance_sq hr hz hr' hz' _ ha.2.1)) _)

private theorem greenPowerIntegral_seven_le {x y : Plane}
    (hr : 0 ≤ x.1) (hz : 0 ≤ x.2) (hr' : 0 ≤ y.1) (hz' : 0 ≤ y.2) (hxy : x ≠ y) :
    meridionalRadius (x-y)^2 * greenPowerIntegral (-(7/2:ℝ)) x y ≤
      greenPowerIntegral (-(5/2:ℝ)) x y := by
  rw [greenPowerIntegral_eq_setIntegral _ hr hz hr' hz' hxy,
    greenPowerIntegral_eq_setIntegral _ hr hz hr' hz' hxy, ← integral_const_mul]
  apply integral_mono_ae ((integrableOn_greenPower _ hr hz hr' hz' hxy).const_mul _)
    (integrableOn_greenPower _ hr hz hr' hz' hxy)
  filter_upwards [ae_restrict_mem (μ := (volume : Measure Plane)) greenAngularHeight_compact.measurableSet] with a ha
  let B := greenDenominator x y a.1 a.2
  have hD : meridionalRadius (x-y)^2 ≤ B := greenDenominator_ge_distance_sq hr hz hr' hz' a.1 ha.2.1
  have hb : 0 < B := (sq_pos_of_pos (meridionalRadius_pos (sub_ne_zero.mpr hxy))).trans_le hD
  have he : B * B^(-(7/2:ℝ)) = B^(-(5/2:ℝ)) := by
    calc
      B * B^(-(7/2:ℝ)) = B^(1:ℝ) * B^(-(7/2:ℝ)) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hb]; norm_num
  change _ * (Real.sin a.1^2 * B^(-(7/2:ℝ))) ≤ Real.sin a.1^2 * B^(-(5/2:ℝ))
  rw [← he]
  nlinarith only [mul_le_mul_of_nonneg_right hD
    (mul_nonneg (sq_nonneg (Real.sin a.1)) (Real.rpow_nonneg hb.le (-(7/2:ℝ))))]

/-- The correction is bounded by the Green function times the ratio of the
larger Euclidean radius to the Euclidean separation, with coefficient five. -/
theorem abs_greenDilationCorrection_le {x y : Plane}
    (hr : 0 < x.1) (hz : 0 < x.2) (hr' : 0 < y.1) (hz' : 0 < y.2) (hxy : x ≠ y) :
    |greenDilationCorrection x y| ≤
      (5*max (meridionalRadius x) (meridionalRadius y)/meridionalRadius (x-y)) * meridionalGreen x y := by
  let A := (3/Real.pi)*x.1^2*y.1^2*x.2*y.2
  let M := max (meridionalRadius x) (meridionalRadius y)
  let d := meridionalRadius (x-y)
  have hd : 0 < d := meridionalRadius_pos (sub_ne_zero.mpr hxy)
  have hM : 0 ≤ M := (norm_nonneg _ : 0 ≤ meridionalRadius x).trans (le_max_left _ _)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hI := greenPowerIntegral_nonneg (-(7/2:ℝ)) hr.le hz.le hr'.le hz'.le hxy
  have hG : meridionalGreen x y = A * greenPowerIntegral (-(5/2:ℝ)) x y :=
    meridionalGreen_eq_positive_integral hr hz hr' hz' hxy
  have hC : |greenDilationCorrection x y| =
      ((5/2:ℝ)*A*greenPowerIntegral (-(7/2:ℝ)) x y) *
        |(meridionalRadius y)^2-(meridionalRadius x)^2| := by
    have he : greenDilationCorrection x y =
        ((5/2:ℝ)*A*greenPowerIntegral (-(7/2:ℝ)) x y) *
          ((meridionalRadius y)^2-(meridionalRadius x)^2) := by
      unfold greenDilationCorrection A
      field_simp
      ring
    rw [he, abs_mul, abs_of_nonneg (by positivity)]
  change |greenDilationCorrection x y| ≤ (5*M/d) * meridionalGreen x y
  rw [hC, show (5*M/d)*meridionalGreen x y = (5*M*meridionalGreen x y)/d by ring,
    le_div_iff₀ hd, hG]
  calc
    _ ≤ (((5/2:ℝ)*A*greenPowerIntegral (-(7/2:ℝ)) x y) * (2*M*d))*d :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (meridionalRadius_abs_sq_sub_le x y) (by positivity)) hd.le
    _ = (5*M*A)*(d^2*greenPowerIntegral (-(7/2:ℝ)) x y) := by ring
    _ ≤ (5*M*A)*greenPowerIntegral (-(5/2:ℝ)) x y :=
      mul_le_mul_of_nonneg_left (greenPowerIntegral_seven_le hr.le hz.le hr'.le hz'.le hxy) (by positivity)
    _ = _ := by ring

theorem abs_deriv_meridionalGreen_dilate_left_sub_half_le {x y : Plane}
    (hr : 0 < x.1) (hz : 0 < x.2) (hr' : 0 < y.1) (hz' : 0 < y.2) (hxy : x ≠ y) :
    |deriv (fun t : ℝ => meridionalGreen (t • x) y) 1 - meridionalGreen x y/2| ≤
      (5*max (meridionalRadius x) (meridionalRadius y)/meridionalRadius (x-y)) * meridionalGreen x y := by
  rw [(meridionalGreen_hasDerivAt_dilate_left hr hz hr' hz' hxy).deriv, add_sub_cancel_left]
  exact abs_greenDilationCorrection_le hr hz hr' hz' hxy

end
end EulerBlowup
