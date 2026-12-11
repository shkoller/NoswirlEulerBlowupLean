import EulerBlowup.GreenDilation
import EulerBlowup.VerticalBiotSavart
import EulerBlowup.VelocitySeries

/-! The signed symmetrization of the truncated cone flux. -/
namespace EulerBlowup
open Set MeasureTheory MeasureTheory.Measure Filter
open scoped ENNReal NNReal Topology
noncomputable section
local notation "Plane" => ℝ × ℝ

/-- The cone with the radial truncation of its pair-flux bound. -/
def greenFluxCone (ζ : ℝ) : Set Plane :=
  {x | 0 < x.1 ∧ 0 < x.2 ∧ 2*x.2 ≤ x.1 ∧ x.1 ≤ 4*x.2 ∧ ζ/2 ≤ meridionalRadius x}

/-- The multiplier in the signed pair flux, extended by zero off the truncated cone. -/
def greenFluxMultiplier (ζ : ℝ) (x : Plane) : ℝ := by
  classical
  exact if x ∈ greenFluxCone ζ then
    min 1 (max 0 ((4*meridionalRadius x^2-ζ^2)/(3*ζ^2))) *
      (3*(x.1-2*x.2)*(4*x.2-x.1)/(4*x.1*x.2^4))
  else 0

/-- The weight on an endpoint in the localized pair bound. -/
def greenFluxWeight (ζ : ℝ) (x : Plane) : ℝ :=
  (greenFluxCone ζ).indicator (fun u => (meridionalRadius u ^ 3)⁻¹) x

private theorem meridionalRadius_nonneg' (x : Plane) : 0 ≤ meridionalRadius x := norm_nonneg _

private theorem greenFluxWeight_nonneg (ζ : ℝ) (x : Plane) : 0 ≤ greenFluxWeight ζ x := by
  exact Set.indicator_nonneg (fun u _ => inv_nonneg.mpr (pow_nonneg (meridionalRadius_nonneg' u) _)) _

/-- The angular polynomial and radius truncation bound the multiplier by 27 times the endpoint weight. -/
theorem greenFluxMultiplier_bounds (ζ : ℝ) (x : Plane) :
    0 ≤ greenFluxMultiplier ζ x ∧ greenFluxMultiplier ζ x ≤ 27*greenFluxWeight ζ x := by
  by_cases hx : x ∈ greenFluxCone ζ
  · obtain ⟨hr,hz,hl,hu,hb⟩ := show x ∈ greenFluxCone ζ from hx
    have hd : 0 < meridionalRadius x := meridionalRadius_pos (fun h => hr.ne' (by simp [h]))
    have hpoly : (x.1-2*x.2)*(4*x.2-x.1) ≤ x.2^2 := by nlinarith [sq_nonneg (x.1-3*x.2)]
    have hpoly0 : 0 ≤ (x.1-2*x.2)*(4*x.2-x.1) := mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)
    have hbase : 0 ≤ 3*(x.1-2*x.2)*(4*x.2-x.1)/(4*x.1*x.2^4) := by
      exact div_nonneg (by nlinarith only [hpoly0]) (by positivity)
    have hcut : 0 ≤ min 1 (max 0 ((4*meridionalRadius x^2-ζ^2)/(3*ζ^2))) :=
      le_min zero_le_one (le_max_left _ _)
    have hcut' : min 1 (max 0 ((4*meridionalRadius x^2-ζ^2)/(3*ζ^2))) ≤ 1 := min_le_left _ _
    have hbase' : 3*(x.1-2*x.2)*(4*x.2-x.1)/(4*x.1*x.2^4) ≤ 3/(8*x.2^3) := by
      have he : 3*(x.1-2*x.2)*(4*x.2-x.1)/(4*x.1*x.2^4) ≤ 3*x.2^2/(4*x.1*x.2^4) :=
        div_le_div_of_nonneg_right (by nlinarith only [hpoly]) (by positivity)
      apply he.trans
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      have h := mul_le_mul_of_nonneg_left hl (show 0 ≤ 12*x.2^4 by positivity)
      nlinarith only [h]
    have hsq : meridionalRadius x ^ 2 ≤ 17*x.2^2 := by
      rw [meridionalRadius_sq]
      have h := pow_le_pow_left₀ hr.le hu 2
      nlinarith only [h]
    have hlen : meridionalRadius x ≤ (33/8)*x.2 := by
      apply nonneg_le_nonneg_of_sq_le_sq (by positivity)
      nlinarith only [hsq, sq_nonneg x.2]
    have hcube := pow_le_pow_left₀ hd.le hlen 3
    constructor
    · simpa only [greenFluxMultiplier, if_pos hx] using mul_nonneg hcut hbase
    · simp only [greenFluxMultiplier, if_pos hx, greenFluxWeight, indicator_of_mem hx]
      calc
        _ ≤ 3*(x.1-2*x.2)*(4*x.2-x.1)/(4*x.1*x.2^4) := mul_le_of_le_one_left hbase hcut'
        _ ≤ 3/(8*x.2^3) := hbase'
        _ ≤ _ := by
          rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith only [hcube, pow_nonneg hz.le 3]
  · simp [greenFluxMultiplier, greenFluxWeight, hx]

/-- The signed identity before integrating over the label pair. -/
theorem meridionalGreen_pair_flux_identity (ζ : ℝ) {x y : Plane}
    (hr : 0 < x.1) (hz : 0 < x.2) (hr' : 0 < y.1) (hz' : 0 < y.2) (hxy : x ≠ y) :
    (greenFluxMultiplier ζ x * deriv (fun t : ℝ => meridionalGreen (t • x) y) 1 +
      greenFluxMultiplier ζ y * deriv (fun t : ℝ => meridionalGreen (t • y) x) 1)/2 =
    (greenFluxMultiplier ζ x + greenFluxMultiplier ζ y) * meridionalGreen x y/4 +
      (greenFluxMultiplier ζ x - greenFluxMultiplier ζ y) * greenDilationCorrection x y/2 := by
  rw [(meridionalGreen_hasDerivAt_dilate_left hr hz hr' hz' hxy).deriv,
    (meridionalGreen_hasDerivAt_dilate_left hr' hz' hr hz hxy.symm).deriv,
    meridionalGreen_comm y x, greenDilationCorrection_swap x y]
  ring

private theorem greenFluxCorrection_near (ζ : ℝ) {x y : Plane}
    (hr : 0 < x.1) (hz : 0 < x.2) (hr' : 0 < y.1) (hz' : 0 < y.2) (hxy : x ≠ y)
    (hLip : |greenFluxMultiplier ζ x-greenFluxMultiplier ζ y| ≤
      1300 * (50/49:ℝ)^4 * meridionalRadius (x-y) /
        (max (meridionalRadius x) (meridionalRadius y))^4) :
    |(greenFluxMultiplier ζ x - greenFluxMultiplier ζ y) * greenDilationCorrection x y/2| ≤
      (3250*(50/49:ℝ)^4) *
        ((greenFluxWeight ζ x+greenFluxWeight ζ y) * meridionalGreen x y) := by
  let b := max (meridionalRadius x) (meridionalRadius y)
  let d := meridionalRadius (x-y)
  let g := meridionalGreen x y
  let c := 3250*(50/49:ℝ)^4
  have hb : 0 < b := (meridionalRadius_pos (fun h => hr.ne' (by simp [h]))).trans_le (le_max_left _ _)
  have hd : 0 < d := meridionalRadius_pos (sub_ne_zero.mpr hxy)
  have hg : 0 ≤ g := (meridionalGreen_pos hr hz hr' hz' hxy).le
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hw : 0 ≤ greenFluxWeight ζ x+greenFluxWeight ζ y :=
    add_nonneg (greenFluxWeight_nonneg _ _) (greenFluxWeight_nonneg _ _)
  by_cases hcone : x ∈ greenFluxCone ζ ∨ y ∈ greenFluxCone ζ
  · have hb3 : (b^3)⁻¹ ≤ greenFluxWeight ζ x+greenFluxWeight ζ y := by
      rcases hcone with h | h
      · rw [greenFluxWeight, indicator_of_mem h]
        exact (((inv_le_inv₀ (pow_pos hb _) (pow_pos (meridionalRadius_pos (fun e => hr.ne' (by simp [e]))) _)).mpr
          (pow_le_pow_left₀ (meridionalRadius_nonneg' x) (le_max_left _ _) _))).trans
          (le_add_of_nonneg_right (greenFluxWeight_nonneg ζ y))
      · rw [show greenFluxWeight ζ y = (meridionalRadius y ^ 3)⁻¹ from indicator_of_mem h _]
        exact (((inv_le_inv₀ (pow_pos hb _) (pow_pos (meridionalRadius_pos (fun e => hr'.ne' (by simp [e]))) _)).mpr
          (pow_le_pow_left₀ (meridionalRadius_nonneg' y) (le_max_right _ _) _))).trans
          (le_add_of_nonneg_left (greenFluxWeight_nonneg ζ x))
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    calc
      _ ≤ ((1300*(50/49:ℝ)^4*d/b^4) * ((5*b/d)*g))/2 :=
        div_le_div_of_nonneg_right (mul_le_mul hLip
          (abs_greenDilationCorrection_le hr hz hr' hz' hxy) (abs_nonneg _) (by positivity)) (by norm_num)
      _ = c*((b^3)⁻¹*g) := by dsimp only [c]; field_simp [hb.ne',hd.ne']; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hb3 hg) hc
  · push Not at hcone
    simp only [greenFluxMultiplier, if_neg hcone.1, if_neg hcone.2, sub_self, zero_mul, zero_div, abs_zero]
    positivity

private theorem greenFluxCorrection_far (ζ : ℝ) {x y : Plane}
    (hr : 0 < x.1) (hz : 0 < x.2) (hr' : 0 < y.1) (hz' : 0 < y.2) (hxy : x ≠ y)
    (hfar : max (meridionalRadius x) (meridionalRadius y)/50 ≤ meridionalRadius (x-y)) :
    |(greenFluxMultiplier ζ x - greenFluxMultiplier ζ y) * greenDilationCorrection x y/2| ≤
      (3375:ℝ) * ((greenFluxWeight ζ x+greenFluxWeight ζ y) * meridionalGreen x y) := by
  have hd := meridionalRadius_pos (sub_ne_zero.mpr hxy)
  have hg := (meridionalGreen_pos hr hz hr' hz' hxy).le
  have hratio : 5*max (meridionalRadius x) (meridionalRadius y)/meridionalRadius (x-y) ≤ 250 := by
    rw [div_le_iff₀ hd]
    linarith only [hfar]
  obtain ⟨hx, hx'⟩ := greenFluxMultiplier_bounds ζ x
  obtain ⟨hy, hy'⟩ := greenFluxMultiplier_bounds ζ y
  have hdiff : |greenFluxMultiplier ζ x - greenFluxMultiplier ζ y| ≤
      27 * (greenFluxWeight ζ x+greenFluxWeight ζ y) := by
    rw [abs_le]
    constructor <;> linarith only [hx,hx',hy,hy']
  have hcorr : |greenDilationCorrection x y| ≤ 250*meridionalGreen x y :=
    (abs_greenDilationCorrection_le hr hz hr' hz' hxy).trans (mul_le_mul_of_nonneg_right hratio hg)
  have hnonneg := (abs_nonneg _).trans hdiff
  rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  calc
    _ ≤ ((27 * (greenFluxWeight ζ x+greenFluxWeight ζ y)) * (250*meridionalGreen x y))/2 :=
      div_le_div_of_nonneg_right (mul_le_mul hdiff hcorr (abs_nonneg _) hnonneg) (by norm_num)
    _ = _ := by ring

/-- Both distance regimes satisfy a common pointwise bound with coefficient
`7100 / 2`. The two endpoint weights become one upon integration. -/
theorem abs_meridionalGreen_pair_flux_le (ζ : ℝ) {x y : Plane}
    (hr : 0 < x.1) (hz : 0 < x.2) (hr' : 0 < y.1) (hz' : 0 < y.2) (hxy : x ≠ y)
    (hLip : meridionalRadius (x-y) < max (meridionalRadius x) (meridionalRadius y)/50 →
      |greenFluxMultiplier ζ x-greenFluxMultiplier ζ y| ≤
      1300 * (50/49:ℝ)^4 * meridionalRadius (x-y) /
        (max (meridionalRadius x) (meridionalRadius y))^4) :
    |(greenFluxMultiplier ζ x * deriv (fun t : ℝ => meridionalGreen (t • x) y) 1 +
      greenFluxMultiplier ζ y * deriv (fun t : ℝ => meridionalGreen (t • y) x) 1)/2| ≤
    (7100/2:ℝ) * ((greenFluxWeight ζ x+greenFluxWeight ζ y) * meridionalGreen x y) := by
  let B := (greenFluxWeight ζ x+greenFluxWeight ζ y) * meridionalGreen x y
  have hg := (meridionalGreen_pos hr hz hr' hz' hxy).le
  have hB : 0 ≤ B := mul_nonneg (add_nonneg (greenFluxWeight_nonneg _ _) (greenFluxWeight_nonneg _ _)) hg
  obtain ⟨hx,hx'⟩ := greenFluxMultiplier_bounds ζ x
  obtain ⟨hy,hy'⟩ := greenFluxMultiplier_bounds ζ y
  have hmain : |(greenFluxMultiplier ζ x + greenFluxMultiplier ζ y) * meridionalGreen x y/4| ≤ (27/4:ℝ)*B := by
    rw [abs_of_nonneg (by positivity)]
    calc
      _ ≤ (27*(greenFluxWeight ζ x+greenFluxWeight ζ y)) * meridionalGreen x y/4 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith only [hx',hy']) hg) (by norm_num)
      _ = _ := by dsimp only [B]; ring
  rw [meridionalGreen_pair_flux_identity ζ hr hz hr' hz' hxy]
  apply (abs_add_le ..).trans
  by_cases h : meridionalRadius (x-y) < max (meridionalRadius x) (meridionalRadius y)/50
  · calc
      _ ≤ (27/4:ℝ)*B + (3250*(50/49:ℝ)^4)*B := add_le_add hmain
        (greenFluxCorrection_near ζ hr hz hr' hz' hxy (hLip h))
      _ = ((27/4:ℝ) + 3250*(50/49:ℝ)^4)*B := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) hB
  · calc
      _ ≤ (27/4:ℝ)*B + (3375:ℝ)*B := add_le_add hmain
        (greenFluxCorrection_far ζ hr hz hr' hz' hxy (le_of_not_gt h))
      _ = ((27/4:ℝ) + 3375)*B := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) hB

private theorem measurable_meridionalRadius : Measurable meridionalRadius := by
  have he : Continuous (fun x : Plane => (![x.1, x.2] : Fin 2 → ℝ)) := by
    refine continuous_pi fun i => ?_
    fin_cases i <;> simp [continuous_fst, continuous_snd]
  exact ((PiLp.continuous_toLp _ _).comp he).norm.measurable

/-- The endpoint set used for the localized pair integral is measurable. -/
theorem measurableSet_greenFluxCone (ζ : ℝ) : MeasurableSet (greenFluxCone ζ) :=
  (measurableSet_lt measurable_const measurable_fst).inter
    ((measurableSet_lt measurable_const measurable_snd).inter
      ((measurableSet_le (measurable_const.mul measurable_snd) measurable_fst).inter
        ((measurableSet_le measurable_fst (measurable_const.mul measurable_snd)).inter
          (measurableSet_le measurable_const measurable_meridionalRadius))))

private theorem measurable_greenFluxWeight (ζ : ℝ) : Measurable (greenFluxWeight ζ) :=
  ((measurable_meridionalRadius.pow_const 3).inv).indicator (measurableSet_greenFluxCone ζ)

private theorem measurable_meridionalGreen : Measurable (fun p : Plane × Plane => meridionalGreen p.1 p.2) := by
  have hθ (b : Bool) : Measurable (fun q : (Plane × Plane) × ℝ =>
      Real.cos q.2 * verticalPairDenominator b q.1.1 q.1.2 q.2 ^ (-(1/2:ℝ))) := by
    cases b <;> simp [verticalPairDenominator, verticalPairHorizontal] <;> fun_prop
  have hpart (b : Bool) : Measurable (fun p : Plane × Plane =>
      ∫ θ in (0:ℝ)..Real.pi, Real.cos θ * verticalPairDenominator b p.1 p.2 θ ^ (-(1/2:ℝ))) := by
    simp_rw [intervalIntegral.integral_of_le Real.pi_pos.le]
    exact ((hθ b).stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (Ioc (0:ℝ) Real.pi))).measurable
  exact ((measurable_fst.fst.mul measurable_snd.fst).div_const _).mul ((hpart false).sub (hpart true))

private theorem greenFluxWeight_le (ζ : ℝ) (hζ : 0 < ζ) (x : Plane) :
    greenFluxWeight ζ x ≤ ((ζ/2)^3)⁻¹ := by
  by_cases hx : x ∈ greenFluxCone ζ
  · have hpos : 0 < ζ/2 := by positivity
    rw [greenFluxWeight, indicator_of_mem hx]
    exact (inv_le_inv₀ (pow_pos (hpos.trans_le hx.2.2.2.2) _) (pow_pos hpos _)).2
      (pow_le_pow_left₀ hpos.le hx.2.2.2.2 3)
  · simp only [greenFluxWeight, indicator_of_notMem hx]
    positivity

private theorem abs_meridionalGreen_le_inverseRadius {x y : Plane}
    (hr : 0 < x.1) (hz : 0 ≤ x.2) (hr' : 0 < y.1) (hz' : 0 ≤ y.2) (hxy : x ≠ y) :
    |meridionalGreen x y| ≤ x.1*y.1 * (meridionalRadius (x-y))⁻¹ := by
  let d := meridionalRadius (x-y)
  have hd : 0 < d := meridionalRadius_pos (sub_ne_zero.mpr hxy)
  let F := fun b => ∫ θ in (0:ℝ)..Real.pi, Real.cos θ * verticalPairDenominator b x y θ ^ (-(1/2:ℝ))
  have hi (b : Bool) : |F b| ≤ d⁻¹*Real.pi := by
    have hpoint (θ : ℝ) (_ : θ ∈ uIoc 0 Real.pi) :
        ‖Real.cos θ * verticalPairDenominator b x y θ ^ (-(1/2:ℝ))‖ ≤ d⁻¹ := by
      have hdb : d^2 ≤ verticalPairDenominator b x y θ := by
        have h := greenDenominator_ge_distance_sq hr.le hz hr'.le hz' θ (τ := 0) le_rfl
        simp only [greenDenominator, mul_zero, zero_mul, add_zero] at h
        cases b
        · exact h
        · rw [verticalPairDenominator_reflected]
          exact h.trans (le_add_of_nonneg_right (by positivity))
      have hp := Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hd) hdb (by norm_num : (-(1/2:ℝ)) ≤ 0)
      have he : (d^2)^(-(1/2:ℝ)) = d⁻¹ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hd.le]
        norm_num [Real.rpow_neg_one]
      rw [he] at hp
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (le_trans (sq_nonneg _) hdb) _)]
      exact (mul_le_of_le_one_left (Real.rpow_nonneg (le_trans (sq_nonneg _) hdb) _) (Real.abs_cos_le_one _)).trans hp
    have h := intervalIntegral.norm_integral_le_of_norm_le_const hpoint
    simpa only [F, Real.norm_eq_abs, sub_zero, abs_of_nonneg Real.pi_pos.le] using h
  have hc : 0 ≤ x.1*y.1/(2*Real.pi) := by positivity
  change |x.1*y.1/(2*Real.pi) * (F false - F true)| ≤ _
  rw [abs_mul, abs_of_nonneg hc]
  calc
    _ ≤ x.1*y.1/(2*Real.pi) * (|F false| + |F true|) :=
      mul_le_mul_of_nonneg_left (abs_sub _ _) hc
    _ ≤ x.1*y.1/(2*Real.pi) * (d⁻¹*Real.pi+d⁻¹*Real.pi) :=
      mul_le_mul_of_nonneg_left (add_le_add (hi false) (hi true)) hc
    _ = _ := by change _ = x.1*y.1*d⁻¹; field_simp; ring

/-- A bounded transported radial coordinate and an inverse Lipschitz bound on
labels ensure integrability of the localized Green weight. -/
theorem integrable_greenFluxWeight_mul_green_of_label_separation {μ : Measure Plane} [IsFiniteMeasure μ]
    {C : ℝ≥0} (hμ : μ ≤ (C : ℝ≥0∞) • volume) {A : Set Plane} (hA : ∀ᵐ Y ∂μ, Y ∈ A)
    {φ : Plane → Plane} (hφ : Measurable φ) {ζ R c : ℝ} (hζ : 0 < ζ) (hc : 0 < c)
    (hpos : ∀ Y ∈ A, 0 < (φ Y).1 ∧ 0 ≤ (φ Y).2)
    (hR : ∀ Y ∈ A, (φ Y).1 ≤ R)
    (hsep : ∀ Y ∈ A, ∀ Y' ∈ A, c*‖Y-Y'‖ ≤ ‖φ Y-φ Y'‖) :
    Integrable (fun p : Plane × Plane => greenFluxWeight ζ (φ p.1) *
      meridionalGreen (φ p.1) (φ p.2)) (μ.prod μ) := by
  let K := ((ζ/2)^3)⁻¹ * (R^2/c)
  let F := fun p : Plane × Plane => greenFluxWeight ζ (φ p.1) * meridionalGreen (φ p.1) (φ p.2)
  have hF : Measurable F := ((measurable_greenFluxWeight ζ).comp (hφ.comp measurable_fst)).mul
    (measurable_meridionalGreen.comp ((hφ.comp measurable_fst).prodMk (hφ.comp measurable_snd)))
  apply ((integrable_inverseLabelDistance hμ).const_mul K).mono' hF.aestronglyMeasurable
  filter_upwards [quasiMeasurePreserving_fst.ae hA,quasiMeasurePreserving_snd.ae hA,ae_label_pair_ne hμ]
    with p hp hq hpq
  let x := φ p.1
  let y := φ p.2
  have hlabel : 0 < ‖p.1-p.2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hpq)
  have hsep' : 0 < c*‖p.1-p.2‖ := mul_pos hc hlabel
  have hdist := hsep p.1 hp p.2 hq
  have hxy : x ≠ y := by intro h; simp [show φ p.1 = φ p.2 from h] at hdist; linarith
  have hdist' : c*‖p.1-p.2‖ ≤ meridionalRadius (x-y) := by
    apply hdist.trans (nonneg_le_nonneg_of_sq_le_sq (meridionalRadius_nonneg' _ ) _)
    rw [← pow_two, ← pow_two, meridionalRadius_sq]
    exact norm_plane_sq_le _
  have hp₀ := hpos p.1 hp
  have hq₀ := hpos p.2 hq
  have hRR : x.1*y.1 ≤ R^2 := by
    change (φ p.1).1*(φ p.2).1 ≤ R^2
    rw [pow_two]
    exact mul_le_mul (hR _ hp) (hR _ hq) hq₀.1.le (hp₀.1.le.trans (hR _ hp))
  have hG : |meridionalGreen x y| ≤ R^2 * (c*‖p.1-p.2‖)⁻¹ := by
    refine (abs_meridionalGreen_le_inverseRadius hp₀.1 hp₀.2 hq₀.1 hq₀.2 hxy).trans ?_
    exact mul_le_mul hRR ((inv_le_inv₀ (hsep'.trans_le hdist') hsep').2 hdist')
      (inv_nonneg.mpr (meridionalRadius_nonneg' _)) (sq_nonneg _)
  change |greenFluxWeight ζ x * meridionalGreen x y| ≤ K*‖p.1-p.2‖⁻¹
  rw [abs_mul, abs_of_nonneg (greenFluxWeight_nonneg _ _)]
  calc
    _ ≤ ((ζ/2)^3)⁻¹ * (R^2 * (c*‖p.1-p.2‖)⁻¹) := mul_le_mul (greenFluxWeight_le _ hζ _) hG
      (abs_nonneg _) (by positivity)
    _ = _ := by dsimp [K]; rw [mul_inv, div_eq_mul_inv]; ring

private theorem greenFlux_height_integral {D a : ℝ} (hD : 0 < D) (ha : 0 < a) :
    ((5/2:ℝ)*a) * (∫ τ in (0:ℝ)..1, (D+τ*a)^(-(7/2:ℝ))) =
      D^(-(5/2:ℝ)) - (D+a)^(-(5/2:ℝ)) := by
  have hpos (τ : ℝ) (h : τ ∈ uIcc (0:ℝ) 1) : 0 < D+τ*a := by
    rw [uIcc_of_le zero_le_one] at h
    exact add_pos_of_pos_of_nonneg hD (mul_nonneg h.1 ha.le)
  let g := fun τ => (D+τ*a)^(-(5/2:ℝ))
  let dg := fun τ => (-(5/2:ℝ)*a) * ((D+τ*a)^(-(7/2:ℝ)))
  have hdg (τ : ℝ) (ht : τ ∈ uIcc 0 1) : HasDerivAt g (dg τ) τ := by
    convert (((hasDerivAt_id τ).mul_const a).const_add D).rpow_const (p := -(5/2:ℝ))
      (Or.inl (hpos τ ht).ne') using 1
    dsimp [g,dg]
    ring_nf
  have hcont : ContinuousOn (fun τ => (D+τ*a)^(-(7/2:ℝ))) (uIcc (0:ℝ) 1) :=
    (continuous_const.add (continuous_id.mul continuous_const)).continuousOn.rpow_const (fun τ h => Or.inl (hpos τ h).ne')
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hdg (continuousOn_const.mul hcont |>.intervalIntegrable)
  dsimp [g,dg] at h
  rw [intervalIntegral.integral_const_mul] at h
  simp only [zero_mul,one_mul,add_zero] at h
  linarith

private theorem abs_greenDilationCorrection_le_directAngular {x y : Plane} {R : ℝ}
    (hr : 0 < x.1) (hz : 0 < x.2) (hr' : 0 < y.1) (hz' : 0 < y.2) (hxy : x ≠ y)
    (hRr : x.1 ≤ R) (hRz : x.2 ≤ R) (hRr' : y.1 ≤ R) (hRz' : y.2 ≤ R) :
    |greenDilationCorrection x y| ≤ (3*R^3/Real.pi) *
      (∫ θ in (0:ℝ)..Real.pi, (verticalPairDenominator false x y θ)⁻¹) := by
  let d := meridionalRadius (x-y)
  let D := verticalPairDenominator false x y
  let E := verticalPairDenominator true x y
  let a := 4*x.2*y.2
  let Δ := (meridionalRadius y)^2 - (meridionalRadius x)^2
  have hRp : 0 < R := hr.trans_le hRr
  have hd : 0 < d := meridionalRadius_pos (sub_ne_zero.mpr hxy)
  have hD (θ : ℝ) : d^2 ≤ D θ := by
    simpa [D, greenDenominator] using greenDenominator_ge_distance_sq hr.le hz.le hr'.le hz'.le θ (τ := 0) le_rfl
  have hDp (θ : ℝ) : 0 < D θ := (sq_pos_of_pos hd).trans_le (hD θ)
  have hED (θ : ℝ) : D θ ≤ E θ := by
    dsimp [D,E]
    rw [verticalPairDenominator_reflected]
    exact le_add_of_nonneg_right (by positivity)
  have hcoord : |y.1-x.1| ≤ d ∧ |y.2-x.2| ≤ d := by
    have hs : d^2 = (x.1-y.1)^2 + (x.2-y.2)^2 := meridionalRadius_sq (x-y)
    constructor <;> (apply nonneg_le_nonneg_of_sq_le_sq hd.le; rw [← pow_two, ← pow_two, sq_abs]; nlinarith only [hs, sq_nonneg (x.1-y.1), sq_nonneg (x.2-y.2)])
  have hΔ : |Δ| ≤ 4*R*d := by
    have h1 : y.1+x.1 ≤ 2*R := by linarith only [hRr,hRr']
    have h2 : y.2+x.2 ≤ 2*R := by linarith only [hRz,hRz']
    dsimp only [Δ]
    rw [meridionalRadius_sq, meridionalRadius_sq,
      show y.1^2+y.2^2-(x.1^2+x.2^2) = (y.1-x.1)*(y.1+x.1)+(y.2-x.2)*(y.2+x.2) by ring]
    apply (abs_add_le ..).trans
    rw [abs_mul, abs_mul, abs_of_nonneg (add_nonneg hr'.le hr.le), abs_of_nonneg (add_nonneg hz'.le hz.le)]
    have hp := mul_le_mul hcoord.1 h1 (add_nonneg hr'.le hr.le) hd.le
    have hq := mul_le_mul hcoord.2 h2 (add_nonneg hz'.le hz.le) hd.le
    nlinarith only [hp,hq]
  let J := fun θ => Real.sin θ^2 * ((D θ)^(-(5/2:ℝ))-(E θ)^(-(5/2:ℝ)))
  have hform : greenDilationCorrection x y = Δ*(3/(4*Real.pi))*x.1^2*y.1^2 *
      ∫ θ in (0:ℝ)..Real.pi, J θ := by
    have hheight (θ : ℝ) : J θ = (10*x.2*y.2) *
        ∫ τ in (0:ℝ)..1, Real.sin θ^2 * greenDenominator x y θ τ ^ (-(7/2:ℝ)) := by
      have ha : 0 < a := by dsimp [a]; positivity
      have h := greenFlux_height_integral (hDp θ) ha
      have hE : E θ = D θ + a := verticalPairDenominator_reflected x y θ
      have hg (τ : ℝ) : greenDenominator x y θ τ = D θ + τ*a := by dsimp [D,a,greenDenominator]; ring
      dsimp only [J]
      rw [hE, ← h, intervalIntegral.integral_const_mul]
      simp_rw [hg]
      dsimp only [a]
      ring
    simp_rw [hheight]
    rw [intervalIntegral.integral_const_mul]
    unfold greenDilationCorrection greenPowerIntegral Δ
    ring
  have hJ (θ : ℝ) : 0 ≤ J θ := by
    apply mul_nonneg (sq_nonneg _)
    apply sub_nonneg.mpr
    exact Real.rpow_le_rpow_of_nonpos (hDp θ) (hED θ) (by norm_num)
  have hJb (θ : ℝ) : d*J θ ≤ (x.1*y.1)⁻¹*(D θ)⁻¹ := by
    have hsin : Real.sin θ^2 ≤ 2*(1-Real.cos θ) := by
      nlinarith only [Real.sin_sq_add_cos_sq θ, sq_nonneg (1-Real.cos θ)]
    have hsinD : x.1*y.1*Real.sin θ^2 ≤ D θ := by
      dsimp [D,verticalPairDenominator,verticalPairHorizontal]
      nlinarith only [mul_le_mul_of_nonneg_left hsin (mul_pos hr hr').le,
        sq_nonneg (x.1-y.1), sq_nonneg (x.2-y.2)]
    have hsin' : Real.sin θ^2 ≤ (x.1*y.1)⁻¹*D θ := by
      rw [← div_eq_inv_mul, le_div_iff₀ (mul_pos hr hr')]
      simpa only [mul_comm] using hsinD
    have hd' : d ≤ (D θ)^(1/2:ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      exact (Real.le_sqrt hd.le (hDp θ).le).2 (hD θ)
    have hG : J θ ≤ Real.sin θ^2*(D θ)^(-(5/2:ℝ)) := by
      exact mul_le_mul_of_nonneg_left (sub_le_self _ (Real.rpow_nonneg ((hDp θ).le.trans (hED θ)) _)) (sq_nonneg _)
    calc
      _ ≤ d*(Real.sin θ^2*(D θ)^(-(5/2:ℝ))) := mul_le_mul_of_nonneg_left hG hd.le
      _ ≤ (D θ)^(1/2:ℝ)*(((x.1*y.1)⁻¹*D θ)*(D θ)^(-(5/2:ℝ))) := by
        exact mul_le_mul hd'
          (mul_le_mul_of_nonneg_right hsin' (Real.rpow_nonneg (hDp θ).le _))
          (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (hDp θ).le _)) (Real.rpow_nonneg (hDp θ).le _)
      _ = _ := by
        rw [show (D θ)^(1/2:ℝ)*(((x.1*y.1)⁻¹*D θ)*(D θ)^(-(5/2:ℝ))) =
          (x.1*y.1)⁻¹*(D θ*((D θ)^(1/2:ℝ)*(D θ)^(-(5/2:ℝ)))) by ring,
          ← Real.rpow_add (hDp θ), show (1/2:ℝ)+ -(5/2) = -2 by norm_num]
        nth_rw 1 [← Real.rpow_one (D θ)]
        rw [← Real.rpow_add (hDp θ)]
        norm_num [Real.rpow_neg_one]
  have hcont (b : Bool) : Continuous (verticalPairDenominator b x y) := by
    change Continuous (fun θ => (x.1-y.1)^2+2*x.1*y.1*(1-Real.cos θ)+(x.2-(if b then -y.2 else y.2))^2)
    fun_prop
  have hDc : Continuous D := hcont false
  have hEc : Continuous E := hcont true
  have hJc : Continuous J := (Real.continuous_sin.pow 2).mul
    ((hDc.rpow_const fun θ => Or.inl (hDp θ).ne').sub
      (hEc.rpow_const fun θ => Or.inl ((hDp θ).trans_le (hED θ)).ne'))
  have hJint : 0 ≤ ∫ θ in (0:ℝ)..Real.pi, J θ := intervalIntegral.integral_nonneg Real.pi_pos.le fun θ _ => hJ θ
  have hInt : d*(∫ θ in (0:ℝ)..Real.pi, J θ) ≤
      (x.1*y.1)⁻¹*(∫ θ in (0:ℝ)..Real.pi, (D θ)⁻¹) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on Real.pi_pos.le ((continuous_const.mul hJc).intervalIntegrable _ _)
    · exact (continuous_const.mul (hDc.inv₀ fun θ => (hDp θ).ne')).intervalIntegrable _ _
    · exact fun θ _ => hJb θ
  have hA : 0 ≤ (3/(4*Real.pi))*x.1^2*y.1^2 := by positivity
  have hB : 0 ≤ ∫ θ in (0:ℝ)..Real.pi, (D θ)⁻¹ := by
    exact intervalIntegral.integral_nonneg Real.pi_pos.le (fun θ _ => inv_nonneg.mpr (hDp θ).le)
  have hrr : x.1*y.1 ≤ R^2 := by simpa only [pow_two] using mul_le_mul hRr hRr' hr'.le hRp.le
  rw [hform, show Δ*(3/(4*Real.pi))*x.1^2*y.1^2*(∫ θ in (0:ℝ)..Real.pi, J θ) =
    ((3/(4*Real.pi))*x.1^2*y.1^2)*Δ*(∫ θ in (0:ℝ)..Real.pi, J θ) by ring,
    abs_mul, abs_mul, abs_of_nonneg hA, abs_of_nonneg hJint]
  calc
    _ ≤ ((3/(4*Real.pi))*x.1^2*y.1^2)*(4*R*d)*(∫ θ in (0:ℝ)..Real.pi, J θ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hΔ hA) hJint
    _ = (((3/(4*Real.pi))*x.1^2*y.1^2)*(4*R))*(d*(∫ θ in (0:ℝ)..Real.pi, J θ)) := by ring
    _ ≤ (((3/(4*Real.pi))*x.1^2*y.1^2)*(4*R))*
        ((x.1*y.1)⁻¹*(∫ θ in (0:ℝ)..Real.pi, (D θ)⁻¹)) := mul_le_mul_of_nonneg_left hInt (by positivity)
    _ = (3*R/Real.pi)*(x.1*y.1)*(∫ θ in (0:ℝ)..Real.pi, (D θ)⁻¹) := by field_simp [hr.ne',hr'.ne']
    _ ≤ _ := by
      change _ ≤ (3*R^3/Real.pi)*(∫ θ in (0:ℝ)..Real.pi, (D θ)⁻¹)
      apply mul_le_mul_of_nonneg_right _ hB
      calc
        _ ≤ (3*R/Real.pi)*R^2 := mul_le_mul_of_nonneg_left hrr (by positivity)
        _ = _ := by ring

private theorem measurable_greenFluxMultiplier (ζ : ℝ) : Measurable (greenFluxMultiplier ζ) := by
  unfold greenFluxMultiplier
  refine Measurable.ite (measurableSet_greenFluxCone ζ) ?_ measurable_const
  have hm := measurable_meridionalRadius
  fun_prop

private theorem measurable_greenDilationCorrection :
    Measurable (fun p : Plane × Plane => greenDilationCorrection p.1 p.2) := by
  have hg : Measurable (fun q : ((Plane × Plane) × ℝ) × ℝ =>
      Real.sin q.1.2^2 * greenDenominator q.1.1.1 q.1.1.2 q.1.2 q.2 ^ (-(7/2:ℝ))) := by
    simp [greenDenominator, verticalPairDenominator, verticalPairHorizontal]
    fun_prop
  have hτ : Measurable (fun p : (Plane × Plane) × ℝ =>
      ∫ τ in (0:ℝ)..1, Real.sin p.2^2 * greenDenominator p.1.1 p.1.2 p.2 τ ^ (-(7/2:ℝ))) := by
    simp_rw [intervalIntegral.integral_of_le zero_le_one]
    exact (hg.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioc (0:ℝ) 1))).measurable
  have hθ : Measurable (fun p : Plane × Plane => greenPowerIntegral (-(7/2:ℝ)) p.1 p.2) := by
    simp_rw [greenPowerIntegral, intervalIntegral.integral_of_le Real.pi_pos.le]
    exact (hτ.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioc (0:ℝ) Real.pi))).measurable
  have hR₁ := (measurable_meridionalRadius.comp (measurable_fst : Measurable (Prod.fst : Plane × Plane → Plane))).pow_const 2
  have hR₂ := (measurable_meridionalRadius.comp (measurable_snd : Measurable (Prod.snd : Plane × Plane → Plane))).pow_const 2
  exact ((((((hR₂.sub hR₁).mul_const _).mul (measurable_fst.fst.pow_const 2)).mul
    (measurable_snd.fst.pow_const 2)).mul measurable_fst.snd).mul measurable_snd.snd).mul hθ

set_option maxHeartbeats 400000 in
/-- An inverse Lipschitz transport, a positive cylindrical radius floor and
bounded transported coordinates ensure absolute convergence of the signed derivative. -/
theorem integrable_greenFluxMultiplier_mul_deriv_of_label_separation {μ : Measure Plane} [IsFiniteMeasure μ]
    {C : ℝ≥0} (hμ : μ ≤ (C : ℝ≥0∞) • volume) {A : Set Plane} (hA : ∀ᵐ Y ∂μ, Y ∈ A)
    {φ : Plane → Plane} (hφ : Measurable φ) {ζ R e c : ℝ} (hζ : 0 < ζ) (he : 0 < e) (hc : 0 < c)
    (hr : ∀ Y ∈ A, e ≤ (φ Y).1) (hz : ∀ Y ∈ A, 0 < (φ Y).2)
    (hR : ∀ Y ∈ A, (φ Y).1 ≤ R ∧ (φ Y).2 ≤ R)
    (hsep : ∀ Y ∈ A, ∀ Y' ∈ A, c*‖Y-Y'‖ ≤ ‖φ Y-φ Y'‖) :
    Integrable (fun p : Plane × Plane => greenFluxMultiplier ζ (φ p.1) *
      deriv (fun t : ℝ => meridionalGreen (t • φ p.1) (φ p.2)) 1) (μ.prod μ) := by
  let M := fun p : Plane × Plane => greenFluxMultiplier ζ (φ p.1)
  let W := fun p : Plane × Plane => greenFluxWeight ζ (φ p.1)
  let G := fun p : Plane × Plane => meridionalGreen (φ p.1) (φ p.2)
  let F := fun p : Plane × Plane => greenDilationCorrection (φ p.1) (φ p.2)
  let U := fun p : (Plane × Plane) × ℝ => (verticalPairDenominator false (φ p.1.1) (φ p.1.2) p.2)⁻¹
  have hf₁ : Measurable (fun p : Plane × Plane => φ p.1) := hφ.comp measurable_fst
  have hf₂ : Measurable (fun p : Plane × Plane => φ p.2) := hφ.comp measurable_snd
  have hpair := hf₁.prodMk hf₂
  have hM : Measurable M := (measurable_greenFluxMultiplier ζ).comp hf₁
  have hG : Measurable G := measurable_meridionalGreen.comp hpair
  have hF : Measurable F := by
    have hm := measurable_greenDilationCorrection.comp hpair
    simpa only [F, Function.comp_apply] using hm
  have hMP (p : Plane × Plane) : 0 ≤ M p := (greenFluxMultiplier_bounds ζ (φ p.1)).1
  have hMW (p : Plane × Plane) : M p ≤ 27*W p := (greenFluxMultiplier_bounds ζ (φ p.1)).2
  have hMG : Integrable (fun p => M p*G p) (μ.prod μ) := by
    have hWG := integrable_greenFluxWeight_mul_green_of_label_separation hμ hA hφ hζ hc
      (fun Y hY => ⟨he.trans_le (hr Y hY),(hz Y hY).le⟩) (fun Y hY => (hR Y hY).1) hsep
    apply (hWG.abs.const_mul 27).mono' (hM.mul hG).aestronglyMeasurable
    apply Eventually.of_forall
    intro p
    change ‖M p * G p‖ ≤ 27*|W p*G p|
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hMP p), abs_of_nonneg (greenFluxWeight_nonneg _ _)]
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hMW p) (abs_nonneg _)
  have hi : Integrable U ((μ.prod μ).prod verticalPairAngleMeasure) :=
    verticalPair_inverseDenominator_integrable hμ hA hφ he hc hr hsep
  have hFi : Integrable F (μ.prod μ) := by
    apply (hi.integral_prod_left.const_mul (3*R^3/Real.pi)).mono' hF.aestronglyMeasurable
    filter_upwards [quasiMeasurePreserving_fst.ae hA,quasiMeasurePreserving_snd.ae hA,ae_label_pair_ne hμ,
      hi.prod_right_ae] with p hA1 hA2 hne hUi
    have hdist := hsep p.1 hA1 p.2 hA2
    have hd := mul_pos hc (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
    have hne' : φ p.1 ≠ φ p.2 := by intro h; simp [h] at hdist; linarith
    have h1 := he.trans_le (hr _ hA1)
    have h2 := he.trans_le (hr _ hA2)
    obtain ⟨hRr,hRz⟩ := hR _ hA1
    obtain ⟨hRr',hRz'⟩ := hR _ hA2
    rw [Real.norm_eq_abs]
    refine (abs_greenDilationCorrection_le_directAngular h1 (hz _ hA1) h2 (hz _ hA2) hne'
      hRr hRz hRr' hRz').trans ?_
    rw [intervalIntegral.integral_of_le Real.pi_pos.le]
    apply mul_le_mul_of_nonneg_left _ (by positivity [h1.trans_le hRr])
    have hν : (volume : Measure ℝ).restrict (Ioc 0 Real.pi) ≤ verticalPairAngleMeasure :=
      restrict_mono_set _ (Ioc_subset_Ioc_right (by linarith [Real.pi_pos]))
    exact integral_mono_measure hν (.of_forall fun θ => inv_nonneg.mpr
      (verticalPairDenominator_nonneg false h1.le h2.le θ)) hUi
  have hMF : Integrable (fun p => M p*F p) (μ.prod μ) := by
    apply hFi.bdd_mul (c := 27*((ζ/2)^3)⁻¹) hM.aestronglyMeasurable
    exact .of_forall fun p => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hMP p)]
      exact (hMW p).trans (mul_le_mul_of_nonneg_left (greenFluxWeight_le _ hζ _) (by norm_num))
  refine ((hMG.div_const 2).add hMF).congr ?_
  filter_upwards [quasiMeasurePreserving_fst.ae hA,quasiMeasurePreserving_snd.ae hA,ae_label_pair_ne hμ]
    with p hA1 hA2 hne
  have hdist := hsep p.1 hA1 p.2 hA2
  have hd := mul_pos hc (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
  have hne' : φ p.1 ≠ φ p.2 := by intro h; simp [h] at hdist; linarith
  change M p*G p/2 + M p*F p = M p*deriv (fun t : ℝ => meridionalGreen (t • φ p.1) (φ p.2)) 1
  rw [(meridionalGreen_hasDerivAt_dilate_left (he.trans_le (hr _ hA1)) (hz _ hA1)
    (he.trans_le (hr _ hA2)) (hz _ hA2) hne').deriv]
  simp only [G,F]
  ring

/-- The contracted cylindrical Biot–Savart kernel divided by `r*r'`. -/
private def greenFluxAngularKernel (b : Bool) (x y : Plane) (θ : ℝ) : ℝ :=
  let D := verticalPairDenominator b x y θ
  (x.1*y.1-Real.cos θ*(x.1^2+x.2^2-x.2*(if b then -y.2 else y.2))) * (D*Real.sqrt D)⁻¹

private theorem greenFlux_denominator_pos (b : Bool) {x y : Plane}
    (hr : 0 < x.1) (hz : 0 < x.2) (hr' : 0 < y.1) (hz' : 0 < y.2) (hxy : x ≠ y) (θ : ℝ) :
    0 < verticalPairDenominator b x y θ := by
  have hp := (sq_pos_of_pos (meridionalRadius_pos (sub_ne_zero.mpr hxy))).trans_le
    (greenDenominator_ge_distance_sq hr.le hz.le hr'.le hz'.le θ (τ := 0) le_rfl)
  simp only [greenDenominator,mul_zero,zero_mul,add_zero] at hp
  cases b
  · exact hp
  · rw [verticalPairDenominator_reflected]
    exact lt_of_lt_of_le hp (le_add_of_nonneg_right (by positivity))

private theorem greenFlux_scale_closedBall {x y : Plane} (hxy : x ≠ y) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Metric.closedBall (1:ℝ) ε, 0 < t ∧ t • x ≠ y := by
  have h : (Ioi (0:ℝ) ∩ (fun t : ℝ => t • x) ⁻¹' ({y}ᶜ : Set Plane)) ∈ 𝓝 (1:ℝ) := by
    refine inter_mem (Ioi_mem_nhds zero_lt_one) ?_
    exact (((isClosed_singleton (x := y)).isOpen_compl.preimage
      (continuous_id.smul continuous_const))).mem_nhds (by simpa)
  obtain ⟨δ,hδ,hsub⟩ := Metric.mem_nhds_iff.mp h
  refine ⟨δ/2, by positivity, fun t ht => ?_⟩
  have hp := hsub (Metric.closedBall_subset_ball (by linarith) ht)
  exact ⟨hp.1, fun he => hp.2 (by simpa using he)⟩

private theorem greenFlux_continuous_denominator (b : Bool) (x y : Plane) :
    Continuous (fun p : ℝ × ℝ => verticalPairDenominator b (p.1 • x) y p.2) := by
  simp only [verticalPairDenominator,verticalPairHorizontal,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  fun_prop

private theorem greenFlux_cylindricalAngular_hasDerivAt (b : Bool) {x y : Plane}
    (hr : 0 < x.1) (hz : 0 < x.2) (hr' : 0 < y.1) (hz' : 0 < y.2) (hxy : x ≠ y) :
    HasDerivAt (fun t : ℝ => t * ∫ θ in (0:ℝ)..Real.pi,
      Real.cos θ * verticalPairDenominator b (t • x) y θ ^ (-(1/2:ℝ)))
      (∫ θ in (0:ℝ)..Real.pi, greenFluxAngularKernel b x y θ) 1 := by
  obtain ⟨ε,hε,hbox⟩ := greenFlux_scale_closedBall hxy
  let K := Metric.closedBall (1:ℝ) ε
  let S := Icc (0:ℝ) Real.pi
  let D := fun (t θ : ℝ) => verticalPairDenominator b (t • x) y θ
  let q := if b then -y.2 else y.2
  let P := fun θ => x.1*y.1*Real.cos θ + x.2*q
  let A := x.1^2+x.2^2
  let L := fun (t θ : ℝ) => t*A-P θ
  let F := fun (t θ : ℝ) => t*(Real.cos θ*(D t θ)^(-(1/2:ℝ)))
  let F' := fun (t θ : ℝ) => Real.cos θ * (D t θ)^(-(1/2:ℝ)) -
    t*(Real.cos θ*(L t θ*(D t θ)^(-(3/2:ℝ))))
  have hD (t : ℝ) (ht : t ∈ K) (θ : ℝ) : 0 < D t θ :=
    greenFlux_denominator_pos b (mul_pos (hbox t ht).1 hr) (mul_pos (hbox t ht).1 hz) hr' hz' (hbox t ht).2 θ
  have hDderiv (t θ : ℝ) : HasDerivAt (fun u : ℝ => D u θ) (2*L t θ) t := by
    have hform (u : ℝ) : D u θ = u^2*A-2*u*P θ+y.1^2+q^2 := by
      cases b <;> simp [D,verticalPairDenominator,verticalPairHorizontal,A,P,q] <;> ring
    simp_rw [hform]
    convert ((((((hasDerivAt_id t).pow 2).mul_const A).sub ((hasDerivAt_id t).const_mul (2*P θ))).add_const
      (y.1^2)).add_const (q^2)) using 1
    · ext u; simp; ring
    · simp [L]; ring
  have hDc : Continuous (fun p : ℝ × ℝ => D p.1 p.2) := greenFlux_continuous_denominator b x y
  have hLc : Continuous (fun p : ℝ × ℝ => L p.1 p.2) := by dsimp [L,P]; fun_prop
  have hCos : Continuous (fun p : ℝ × ℝ => Real.cos p.2) := Real.continuous_cos.comp continuous_snd
  have hDpow (a : ℝ) : ContinuousOn (fun p : ℝ × ℝ => (D p.1 p.2)^a) (K ×ˢ S) :=
    hDc.continuousOn.rpow_const fun p hp => Or.inl (hD p.1 hp.1 p.2).ne'
  have hFc : ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2) (K ×ˢ S) :=
    continuous_fst.continuousOn.mul (hCos.continuousOn.mul (hDpow _))
  have hF'c : ContinuousOn (fun p : ℝ × ℝ => F' p.1 p.2) (K ×ˢ S) :=
    (hCos.continuousOn.mul (hDpow _)).sub (continuous_fst.continuousOn.mul
      (hCos.continuousOn.mul (hLc.continuousOn.mul (hDpow _))))
  have hsec {g : ℝ → ℝ → ℝ} (hg : ContinuousOn (fun p : ℝ × ℝ => g p.1 p.2) (K ×ˢ S))
      {t : ℝ} (ht : t ∈ K) : ContinuousOn (g t) S :=
    hg.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hs => ⟨ht,hs⟩)
  obtain ⟨C,hC⟩ := ((isCompact_closedBall (1:ℝ) ε).prod (isCompact_Icc : IsCompact S)).exists_bound_of_continuousOn hF'c
  let μ := (volume : Measure ℝ).restrict S
  let U := Metric.ball (1:ℝ) ε
  have hU : U ∈ 𝓝 (1:ℝ) := Metric.ball_mem_nhds _ hε
  have h1 : (1:ℝ) ∈ K := Metric.mem_closedBall_self hε.le
  have hS : IsCompact S := isCompact_Icc
  have hae : ∀ᵐ θ ∂μ, θ ∈ S := ae_restrict_mem hS.measurableSet
  have hd : HasDerivAt (fun t => ∫ θ, F t θ ∂μ) (∫ θ, F' 1 θ ∂μ) 1 := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (s := U) (F := F) (F' := F')
      (bound := fun _ => C) hU
      (Filter.Eventually.mono hU (fun _ ht => (hsec hFc (Metric.ball_subset_closedBall ht)).aestronglyMeasurable hS.measurableSet))
      ((hsec hFc h1).integrableOn_compact hS) ((hsec hF'c h1).aestronglyMeasurable hS.measurableSet)
      (hae.mono (fun θ hθ t ht => hC (t,θ) ⟨Metric.ball_subset_closedBall ht,hθ⟩)) (integrable_const C) ?_).2
    apply hae.mono
    intro θ _ t ht
    have hp := (hDderiv t θ).rpow_const (p := -(1/2:ℝ)) (Or.inl (hD t (Metric.ball_subset_closedBall ht) θ).ne')
    convert (hasDerivAt_id t).mul (hp.const_mul (Real.cos θ)) using 1
    simp [F']
    ring_nf
  have hderivInt : (∫ θ, F' 1 θ ∂μ) = ∫ θ in (0:ℝ)..Real.pi, greenFluxAngularKernel b x y θ := by
    let D₁ := fun θ => verticalPairDenominator b x y θ
    have hDp (θ : ℝ) : 0 < D₁ θ := greenFlux_denominator_pos b hr hz hr' hz' hxy θ
    let J := fun θ => Real.sin θ * (D₁ θ)^(-(1/2:ℝ))
    let J' := fun θ => (Real.cos θ*D₁ θ-x.1*y.1*Real.sin θ^2)*(D₁ θ)^(-(3/2:ℝ))
    have hDθ (θ : ℝ) : HasDerivAt D₁ (2*x.1*y.1*Real.sin θ) θ := by
      have h := ((((Real.hasDerivAt_cos θ).const_sub 1).const_mul (2*x.1*y.1)).const_add ((x.1-y.1)^2)).add_const ((x.2-q)^2)
      convert h using 1
      ring
    have hpow (θ : ℝ) : (D₁ θ)^(-(1/2:ℝ)) = D₁ θ*(D₁ θ)^(-(3/2:ℝ)) := by
      nth_rw 2 [← Real.rpow_one (D₁ θ)]
      rw [← Real.rpow_add (hDp θ)]
      norm_num
    have hdj (θ : ℝ) : HasDerivAt J (J' θ) θ := by
      have hp := (hDθ θ).rpow_const (p := -(1/2:ℝ)) (Or.inl (hDp θ).ne')
      convert (Real.hasDerivAt_sin θ).mul hp using 1
      simp only [J',show (-(1/2:ℝ))-1 = -(3/2) by norm_num,hpow θ]
      ring
    have hJ' : Continuous J' := by
      have hD₁c : Continuous D₁ := continuous_iff_continuousAt.mpr fun θ => (hDθ θ).continuousAt
      exact ((Real.continuous_cos.mul hD₁c).sub (continuous_const.mul (Real.continuous_sin.pow 2))).mul
        (hD₁c.rpow_const fun θ => Or.inl (hDp θ).ne')
    have hE : (∫ θ in (0:ℝ)..Real.pi, J' θ) = 0 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hdj θ) (hJ'.intervalIntegrable _ _)]
      simp [J]
    simp only [μ,S,integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le Real.pi_pos.le]
    have hpoint (θ : ℝ) : F' 1 θ = greenFluxAngularKernel b x y θ + J' θ := by
      simp only [F',D,one_smul,one_mul,greenFluxAngularKernel,J',L,A,P]
      rw [show (verticalPairDenominator b x y θ * Real.sqrt (verticalPairDenominator b x y θ))⁻¹ =
        (D₁ θ)^(-(3/2:ℝ)) from verticalPair_weight_eq_rpow (hDp θ).le,
        show verticalPairDenominator b x y θ ^ (-(1/2:ℝ)) = D₁ θ*D₁ θ^(-(3/2:ℝ)) from hpow θ]
      let W := (D₁ θ)^(-(3/2:ℝ))
      change Real.cos θ*(D₁ θ*W) - Real.cos θ*((x.1^2+x.2^2-(x.1*y.1*Real.cos θ+x.2*q))*W) =
        (x.1*y.1-Real.cos θ*(x.1^2+x.2^2-x.2*q))*W +
          (Real.cos θ*D₁ θ-x.1*y.1*Real.sin θ^2)*W
      linear_combination x.1 * y.1 * W * Real.sin_sq_add_cos_sq θ
    have hiF' : IntervalIntegrable (F' 1) volume 0 Real.pi := (hsec hF'c h1).intervalIntegrable_of_Icc Real.pi_pos.le
    have hKi : IntervalIntegrable (greenFluxAngularKernel b x y) volume 0 Real.pi := by
      have he : greenFluxAngularKernel b x y = fun θ => F' 1 θ-J' θ := by
        funext θ; rw [hpoint]; ring
      rw [he]
      exact hiF'.sub (hJ'.intervalIntegrable _ _)
    simp_rw [hpoint]
    rw [intervalIntegral.integral_add hKi (hJ'.intervalIntegrable _ _),hE,add_zero]
  rw [hderivInt] at hd
  convert hd using 1
  funext t
  simp [F,D,μ,S,integral_Icc_eq_integral_Ioc,intervalIntegral.integral_of_le Real.pi_pos.le,integral_const_mul]

private theorem continuous_greenFluxAngularKernel (b : Bool) {x y : Plane}
    (hr : 0 < x.1) (hz : 0 < x.2) (hr' : 0 < y.1) (hz' : 0 < y.2) (hxy : x ≠ y) :
    Continuous (greenFluxAngularKernel b x y) := by
  have hDc : Continuous (verticalPairDenominator b x y) := by
    change Continuous (fun θ => (x.1-y.1)^2+2*x.1*y.1*(1-Real.cos θ)+(x.2-(if b then -y.2 else y.2))^2)
    fun_prop
  unfold greenFluxAngularKernel
  exact (continuous_const.sub (Real.continuous_cos.mul continuous_const)).mul
    ((hDc.mul hDc.sqrt).inv₀ fun θ => (mul_pos (greenFlux_denominator_pos b hr hz hr' hz' hxy θ)
      (Real.sqrt_pos.mpr (greenFlux_denominator_pos b hr hz hr' hz' hxy θ))).ne')

private theorem greenFluxAngularKernel_full_angle (b : Bool) {x y : Plane}
    (hr : 0 < x.1) (hz : 0 < x.2) (hr' : 0 < y.1) (hz' : 0 < y.2) (hxy : x ≠ y) :
    (∫ θ in (0:ℝ)..(2*Real.pi), greenFluxAngularKernel b x y θ) =
      2 * ∫ θ in (0:ℝ)..Real.pi, greenFluxAngularKernel b x y θ := by
  let f := greenFluxAngularKernel b x y
  have hf : Continuous f := continuous_greenFluxAngularKernel b hr hz hr' hz' hxy
  have hreflect (θ : ℝ) : f (2*Real.pi-θ) = f θ := by
    simp [f,greenFluxAngularKernel,verticalPairDenominator,verticalPairHorizontal,
      Real.cos_sub,Real.cos_two_pi,Real.sin_two_pi]
  have hcomp := intervalIntegral.integral_comp_sub_left (a := Real.pi) (b := 2*Real.pi) f (2*Real.pi)
  simp_rw [hreflect, sub_self, show 2*Real.pi-Real.pi = Real.pi by ring] at hcomp
  change (∫ θ in (0:ℝ)..(2*Real.pi), f θ) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable 0 Real.pi)
    (hf.intervalIntegrable Real.pi (2*Real.pi)),hcomp]
  ring

private theorem meridionalGreen_deriv_eq_greenFluxAngularKernel {x y : Plane}
    (hr : 0 < x.1) (hz : 0 < x.2) (hr' : 0 < y.1) (hz' : 0 < y.2) (hxy : x ≠ y) :
    deriv (fun t : ℝ => meridionalGreen (t • x) y) 1 =
      (4*Real.pi)⁻¹ * (x.1*y.1 * ∫ θ, (greenFluxAngularKernel false x y θ - greenFluxAngularKernel true x y θ)
        ∂verticalPairAngleMeasure) := by
  have h := ((greenFlux_cylindricalAngular_hasDerivAt false hr hz hr' hz' hxy).sub
    (greenFlux_cylindricalAngular_hasDerivAt true hr hz hr' hz' hxy)).const_mul (x.1*y.1/(2*Real.pi))
  have hG : HasDerivAt (fun t : ℝ => meridionalGreen (t • x) y)
      (x.1*y.1/(2*Real.pi)*((∫ θ in (0:ℝ)..Real.pi, greenFluxAngularKernel false x y θ)-
        (∫ θ in (0:ℝ)..Real.pi, greenFluxAngularKernel true x y θ))) 1 := by
    convert h using 1
    ext t
    simp [meridionalGreen]
    ring
  rw [hG.deriv]
  have hi (b : Bool) : Integrable (greenFluxAngularKernel b x y) verticalPairAngleMeasure :=
    (continuous_greenFluxAngularKernel b hr hz hr' hz' hxy).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  rw [integral_sub (hi false) (hi true)]
  simp only [verticalPairAngleMeasure,← intervalIntegral.integral_of_le (by positivity : (0:ℝ) ≤ 2*Real.pi),
    greenFluxAngularKernel_full_angle _ hr hz hr' hz' hxy]
  ring

private theorem greenFlux_cylindrical_coords (y : Plane) (θ : ℝ) :
    cylindricalPoint y θ = WithLp.toLp 2 ![y.1*Real.cos θ,y.1*Real.sin θ,y.2] := by
  ext i
  fin_cases i <;> simp [cylindricalPoint,PiLp.add_apply,PiLp.smul_apply]

private theorem greenFlux_embedding_coords (x : Plane) :
    meridionalEmbedding x = WithLp.toLp 2 ![x.1,0,x.2] := by
  ext i
  fin_cases i <;> simp [meridionalEmbedding,PiLp.add_apply,PiLp.smul_apply]

private theorem greenFlux_cylindrical_radius (y : Plane) (hy : 0 < y.1) (θ : ℝ) :
    cylindricalRadius (cylindricalPoint y θ) = y.1 := by
  simp [cylindricalRadius,greenFlux_cylindrical_coords]
  rw [show (y.1*Real.cos θ)^2 + (y.1*Real.sin θ)^2 = y.1^2 by
    linear_combination y.1^2 * Real.sin_sq_add_cos_sq θ, Real.sqrt_sq hy.le]

private def greenFluxContraction (x : Plane) : Space →L[ℝ] ℝ :=
  x.1 • (x.2 • EuclideanSpace.proj (𝕜 := ℝ) (0:Fin 3) - x.1 • EuclideanSpace.proj (𝕜 := ℝ) (2:Fin 3))

private theorem greenFluxContraction_apply (x : Plane) (u : Space) :
    greenFluxContraction x u = x.1*(x.2*u 0-x.1*u 2) := by
  simp [greenFluxContraction,smul_eq_mul]

private theorem greenFlux_biot_integrand_in_angle (q : ℝ → ℝ → ℝ) (x y : Plane) (hy : 0 < y.1) (θ : ℝ) :
    y.1 * greenFluxContraction x (biotIntegrand (azimuthalVorticity q) (meridionalEmbedding x) (cylindricalPoint y θ)) =
      -q y.1 y.2 * (x.1*y.1 * greenFluxAngularKernel false x y θ) := by
  let X := meridionalEmbedding x
  let Y := cylindricalPoint y θ
  let v := biotIntegrand (azimuthalVorticity q) X Y
  have hrad : cylindricalRadius Y = y.1 := greenFlux_cylindrical_radius y hy θ
  have hden : verticalPairDenominator false x y θ = ‖X-Y‖^2 := by
    simp [X,Y,greenFlux_embedding_coords,greenFlux_cylindrical_coords,verticalPairDenominator,verticalPairHorizontal,
      EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three,PiLp.sub_apply]
    linear_combination -y.1^2 * Real.sin_sq_add_cos_sq θ
  have hcross : cartesianCross (azimuthalVorticity q Y) (X-Y) 0 =
      q y.1 y.2 * Real.cos θ * (x.2-y.2) := by
    change (azimuthalVorticity q Y) 1 * (X-Y) 2 - (azimuthalVorticity q Y) 2 * (X-Y) 1 = _
    simp only [azimuthalVorticity,hrad,PiLp.smul_apply,smul_eq_mul]
    simp [X,Y,greenFlux_embedding_coords,greenFlux_cylindrical_coords,PiLp.sub_apply]
    field_simp [hy.ne']; simp
  have hv : y.1*v 0 = y.1 * ((verticalPairDenominator false x y θ *
      Real.sqrt (verticalPairDenominator false x y θ))⁻¹ * (q y.1 y.2 * Real.cos θ * (x.2-y.2))) := by
    change y.1 * ((‖X-Y‖ ^ 3)⁻¹ * cartesianCross (azimuthalVorticity q Y) (X-Y) 0) = _
    rw [hcross,hden,Real.sqrt_sq (norm_nonneg _), ← pow_succ]
  have hzv : y.1*v 2 = -q y.1 y.2 * verticalPairKernel false x y θ :=
    vertical_biot_integrand_in_angle q x y hy θ
  rw [greenFluxContraction_apply]
  change y.1*(x.1*(x.2*v 0-x.1*v 2)) = _
  rw [show y.1*(x.1*(x.2*v 0-x.1*v 2)) = x.1*(x.2*(y.1*v 0)-x.1*(y.1*v 2)) by ring, hv,hzv]
  simp only [verticalPairKernel,verticalPairNumerator,greenFluxAngularKernel,Bool.false_eq_true,if_false]
  ring

/-- The exact contraction of the actual transported-ring velocity equals the
integral of the Green derivative at the same observation label. -/
theorem transportedRingVelocity_greenFlux_eq {α : ℝ} (χ : RingCutoff) (hp : 0 < α) (hα : α < 1/3)
    (n : ℕ) {φ : Plane → Plane} {q : ℝ → ℝ → ℝ} (hc : Continuous (azimuthalVorticity q))
    (hsp : HasCompactSupport (azimuthalVorticity q)) (ho : ∀ r z, q r (-z) = -q r z)
    (hd : ∀ Y ∈ upperRing α χ n, DifferentiableAt ℝ φ Y) (hi : InjOn φ (upperRing α χ n))
    (hpos : ∀ Y ∈ upperRing α χ n, 0 < (φ Y).1 ∧ 0 < (φ Y).2)
    (hj : ∀ Y ∈ upperRing α χ n, (φ Y).1 * LinearMap.det (fderiv ℝ φ Y).toLinearMap = Y.1)
    (ht : ∀ Y ∈ upperRing α χ n, q (φ Y).1 (φ Y).2 = (φ Y).1/Y.1 * initialVorticity α χ Y.1 Y.2)
    {Y : Plane} (hY : Y ∈ upperRing α χ n) :
    let u := transportedRingVelocity α χ φ q n (meridionalEmbedding (φ Y))
    (φ Y).1*((φ Y).2*u 0-(φ Y).1*u 2) =
      ∫ Y', deriv (fun t : ℝ => meridionalGreen (t • φ Y) (φ Y')) 1 ∂ringMeasure α χ n := by
  let x := φ Y
  let B := φ '' upperRing α χ n
  let S := reflectedCylindricalRing B
  let U := Ioi (0:ℝ) ×ˢ Ioi (0:ℝ)
  let v := biotIntegrand (azimuthalVorticity q) (meridionalEmbedding x)
  let f := S.indicator (fun z => greenFluxContraction x (v z))
  let g := fun p : Plane => ∫ θ in (0:ℝ)..(2*Real.pi), p.1 * f (cylindricalPoint p θ)
  let k := fun p : Plane => deriv (fun t : ℝ => meridionalGreen (t • x) p) 1
  let κ := fun p : Plane => -q p.1 p.2*k p
  have hB : IsCompact B := (isCompact_upperRing χ n hp hα).image_of_continuousOn
    (fun P hP => (hd P hP).continuousAt.continuousWithinAt)
  have hS : IsCompact S := isCompact_reflectedCylindricalRing hB
  have hU : MeasurableSet U := measurableSet_Ioi.prod measurableSet_Ioi
  have hsub : B ⊆ U := by rintro _ ⟨P,hP,rfl⟩; exact hpos P hP
  have hv : Integrable v := biotIntegrand_integrable hc hsp _
  have hfi : Integrable f := ((greenFluxContraction x).integrable_comp hv).indicator hS.measurableSet
  have hfm : Measurable f := ((greenFluxContraction x).continuous.measurable.comp
    ((biotIntegrand_measurable hc).comp (measurable_const.prodMk measurable_id))).indicator hS.measurableSet
  have hgi : Integrable g ((volume.restrict (Ioi (0:ℝ))).prod volume) :=
    integrable_cylindrical_angular_mean hfm hfi
  have hne : ∀ᵐ p ∂(volume : Measure Plane).restrict U, p ≠ x :=
    (volume.ae_ne x).filter_mono (ae_mono Measure.restrict_le_self)
  have hfold : (4*Real.pi)⁻¹ * (∫ z, f z) = ∫ p in U, (4*Real.pi)⁻¹ * (g p + g (p.1,-p.2)) := by
    rw [integral_const_mul, integral_cylindrical_coordinates hfi, integral_fold_meridional_height hgi]
  have horbit (p : Plane) (hp : 0 < p.1) (θ : ℝ) :
      cylindricalPoint p θ ∈ S ↔ (p.1,|p.2|) ∈ B := by
    change (cylindricalRadius (cylindricalPoint p θ), |cylindricalPoint p θ 2|) ∈ B ↔ _
    rw [greenFlux_cylindrical_radius p hp θ]
    simp [greenFlux_cylindrical_coords]
  have hpoint : ∀ᵐ p ∂(volume : Measure Plane).restrict U,
      (4*Real.pi)⁻¹ * (g p + g (p.1,-p.2)) = B.indicator κ p := by
    filter_upwards [ae_restrict_mem hU,hne] with p hp hne
    have hp₀ : 0 < p.1 ∧ 0 < p.2 := hp
    have hx : 0 < x.1 ∧ 0 < x.2 := hpos Y hY
    have hl (θ : ℝ) : cylindricalPoint p θ ∈ S ↔ p ∈ B := by
      rw [horbit p hp₀.1 θ, abs_of_pos hp₀.2]
    have hr (θ : ℝ) : cylindricalPoint (p.1,-p.2) θ ∈ S ↔ p ∈ B := by
      rw [horbit (p.1,-p.2) hp₀.1 θ]; simp [abs_of_pos hp₀.2]
    by_cases hmem : p ∈ B
    · have hl' (θ : ℝ) : p.1*f (cylindricalPoint p θ) =
          -q p.1 p.2*(x.1*p.1*greenFluxAngularKernel false x p θ) := by
        simp only [f, indicator_of_mem ((hl θ).2 hmem)]
        exact greenFlux_biot_integrand_in_angle q x p hp₀.1 θ
      have hr' (θ : ℝ) : p.1*f (cylindricalPoint (p.1,-p.2) θ) =
          q p.1 p.2*(x.1*p.1*greenFluxAngularKernel true x p θ) := by
        simp only [f, indicator_of_mem ((hr θ).2 hmem)]
        have he := greenFlux_biot_integrand_in_angle q x (p.1,-p.2) hp₀.1 θ
        simpa only [ho,neg_neg] using he
      have hi (b : Bool) : Integrable (greenFluxAngularKernel b x p) verticalPairAngleMeasure :=
        (continuous_greenFluxAngularKernel b hx.1 hx.2 hp₀.1 hp₀.2 hne.symm).integrableOn_Icc.mono_set Ioc_subset_Icc_self
      simp only [g,hl',hr',indicator_of_mem hmem,κ,k]
      simp only [intervalIntegral.integral_of_le (by positivity : (0:ℝ) ≤ 2*Real.pi),integral_const_mul]
      rw [meridionalGreen_deriv_eq_greenFluxAngularKernel hx.1 hx.2 hp₀.1 hp₀.2 hne.symm,
        integral_sub (hi false) (hi true)]
      unfold verticalPairAngleMeasure
      ring
    · simp only [g,f,indicator_of_notMem hmem,indicator_of_notMem (fun h => hmem ((hl _).1 h)),
        indicator_of_notMem (fun h => hmem ((hr _).1 h)),mul_zero,intervalIntegral.integral_zero,add_zero]
  calc
    _ = (4*Real.pi)⁻¹ * (∫ z, f z) := by
      simp only [transportedRingVelocity,← greenFluxContraction_apply,map_smul,smul_eq_mul]
      rw [← (greenFluxContraction x).integral_comp_comm hv.integrableOn, ← integral_indicator hS.measurableSet]
    _ = _ := hfold
    _ = ∫ p in U, B.indicator κ p := integral_congr_ae hpoint
    _ = ∫ p in B, κ p := by rw [integral_indicator hB.measurableSet, restrict_restrict hB.measurableSet, inter_eq_left.mpr hsub]
    _ = _ := integral_transported_ring χ hp hα n hd hi (fun P hP => (hpos P hP).1) hj ht k

/-- Exchanging the two labels under the product measure proves the identity. -/
theorem integral_meridionalGreen_pair_flux_eq {μ : Measure Plane} [SFinite μ]
    (ζ : ℝ) (φ : Plane → Plane)
    (hpos : ∀ᵐ Y ∂μ, 0 < (φ Y).1 ∧ 0 < (φ Y).2)
    (hne : ∀ᵐ p ∂μ.prod μ, φ p.1 ≠ φ p.2)
    (hI : Integrable (fun p : Plane × Plane => greenFluxMultiplier ζ (φ p.1) *
      deriv (fun t : ℝ => meridionalGreen (t • φ p.1) (φ p.2)) 1) (μ.prod μ)) :
    (∫ p, greenFluxMultiplier ζ (φ p.1) *
      deriv (fun t : ℝ => meridionalGreen (t • φ p.1) (φ p.2)) 1 ∂μ.prod μ) =
    ∫ p, ((greenFluxMultiplier ζ (φ p.1) + greenFluxMultiplier ζ (φ p.2)) *
        meridionalGreen (φ p.1) (φ p.2)/4 +
      (greenFluxMultiplier ζ (φ p.1) - greenFluxMultiplier ζ (φ p.2)) *
        greenDilationCorrection (φ p.1) (φ p.2)/2) ∂μ.prod μ := by
  let f := fun p : Plane × Plane => greenFluxMultiplier ζ (φ p.1) *
    deriv (fun t : ℝ => meridionalGreen (t • φ p.1) (φ p.2)) 1
  calc
    (∫ p, f p ∂μ.prod μ) = ∫ p, (f p + f p.swap)/2 ∂μ.prod μ := by
      have hi : Integrable f (μ.prod μ) := hI
      have hs : Integrable (fun p => f p.swap) (μ.prod μ) := hi.swap
      rw [integral_div, integral_add hi hs, integral_prod_swap f]
      ring
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [quasiMeasurePreserving_fst.ae hpos,quasiMeasurePreserving_snd.ae hpos,hne]
        with p hp hq hpq
      exact meridionalGreen_pair_flux_identity ζ hp.1 hp.2 hq.1 hq.2 hpq

/-- The truncated Green flux is bounded by the Green integral localized to the
first endpoint of the label pair. The near estimate assumes the stated Lipschitz inequality for the
cutoff function. The two integrability assumptions allow signed Fubini. -/
theorem abs_integral_meridionalGreen_pair_flux_le {μ : Measure Plane} [SFinite μ]
    (ζ : ℝ) {φ : Plane → Plane} (hφ : Measurable φ)
    (hpos : ∀ᵐ Y ∂μ, 0 < (φ Y).1 ∧ 0 < (φ Y).2)
    (hne : ∀ᵐ p ∂μ.prod μ, φ p.1 ≠ φ p.2)
    (hLip : ∀ᵐ p ∂μ.prod μ,
      meridionalRadius (φ p.1-φ p.2) < max (meridionalRadius (φ p.1)) (meridionalRadius (φ p.2))/50 →
      |greenFluxMultiplier ζ (φ p.1)-greenFluxMultiplier ζ (φ p.2)| ≤
        1300 * (50/49:ℝ)^4 * meridionalRadius (φ p.1-φ p.2) /
          (max (meridionalRadius (φ p.1)) (meridionalRadius (φ p.2)))^4)
    (hI : Integrable (fun p : Plane × Plane => greenFluxMultiplier ζ (φ p.1) *
      deriv (fun t : ℝ => meridionalGreen (t • φ p.1) (φ p.2)) 1) (μ.prod μ))
    (hW : Integrable (fun p : Plane × Plane => greenFluxWeight ζ (φ p.1) *
      meridionalGreen (φ p.1) (φ p.2)) (μ.prod μ)) :
    |∫ Y, greenFluxMultiplier ζ (φ Y) *
      (∫ Y', deriv (fun t : ℝ => meridionalGreen (t • φ Y) (φ Y')) 1 ∂μ) ∂μ| ≤
    7100 * ∫ Y in φ ⁻¹' greenFluxCone ζ, (meridionalRadius (φ Y)^3)⁻¹ *
      (∫ Y', meridionalGreen (φ Y) (φ Y') ∂μ) ∂μ := by
  let f := fun p : Plane × Plane => greenFluxMultiplier ζ (φ p.1) *
    deriv (fun t : ℝ => meridionalGreen (t • φ p.1) (φ p.2)) 1
  let w := fun p : Plane × Plane => greenFluxWeight ζ (φ p.1) * meridionalGreen (φ p.1) (φ p.2)
  let a := fun p : Plane × Plane => (f p + f p.swap)/2
  have hi : Integrable f (μ.prod μ) := hI
  have his : Integrable (fun p => f p.swap) (μ.prod μ) := hi.swap
  have hw : Integrable w (μ.prod μ) := hW
  have hws : Integrable (fun p => w p.swap) (μ.prod μ) := hw.swap
  have ha : Integrable a (μ.prod μ) := (hi.add his).div_const 2
  have hea : (∫ p, a p ∂μ.prod μ) = ∫ p, f p ∂μ.prod μ := by
    dsimp only [a]
    rw [integral_div, integral_add hi his, integral_prod_swap f]
    ring
  have hwq : ∀ p : Plane × Plane, w p + w p.swap =
      (greenFluxWeight ζ (φ p.1)+greenFluxWeight ζ (φ p.2))*meridionalGreen (φ p.1) (φ p.2) := by
    intro p
    simp only [w, Prod.fst_swap, Prod.snd_swap, meridionalGreen_comm (φ p.2) (φ p.1), add_mul]
  have hb : (∫ p, |a p| ∂μ.prod μ) ≤
      ∫ p, (7100/2:ℝ)*(w p + w p.swap) ∂μ.prod μ := by
    apply integral_mono_ae ha.abs ((hw.add hws).const_mul _)
    filter_upwards [quasiMeasurePreserving_fst.ae hpos,quasiMeasurePreserving_snd.ae hpos,hne,hLip]
      with p hp hq hpq hl
    change |a p| ≤ (7100/2:ℝ)*(w p + w p.swap)
    rw [hwq]
    exact abs_meridionalGreen_pair_flux_le ζ hp.1 hp.2 hq.1 hq.2 hpq hl
  have hw_eq : (∫ p, w p ∂μ.prod μ) =
      ∫ Y in φ ⁻¹' greenFluxCone ζ, (meridionalRadius (φ Y)^3)⁻¹ *
        (∫ Y', meridionalGreen (φ Y) (φ Y') ∂μ) ∂μ := by
    rw [integral_prod _ hw, ← integral_indicator ((measurableSet_greenFluxCone ζ).preimage hφ)]
    congr 1
    funext Y
    rw [show (∫ Y', w (Y,Y') ∂μ) = greenFluxWeight ζ (φ Y) *
      (∫ Y', meridionalGreen (φ Y) (φ Y') ∂μ) by simp [w, integral_const_mul]]
    by_cases h : φ Y ∈ greenFluxCone ζ <;> simp [greenFluxWeight, h]
  calc
    _ = |∫ p, f p ∂μ.prod μ| := by
      rw [integral_prod _ hi]
      simp only [← integral_const_mul, f]
    _ = |∫ p, a p ∂μ.prod μ| := by rw [hea]
    _ ≤ ∫ p, |a p| ∂μ.prod μ := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ := μ.prod μ) a
    _ ≤ _ := hb
    _ = 7100 * ∫ p, w p ∂μ.prod μ := by
      rw [integral_const_mul, integral_add hw hws, integral_prod_swap w]
      ring
    _ = _ := by rw [hw_eq]

/-- The bound applies to the actual vorticity measure of the ring. The
Green representation of the signed velocity is the hypothesis `hvelocity`. -/
theorem abs_ring_green_pair_flux_le {α : ℝ} (χ : RingCutoff) (n : ℕ)
    (hα₀ : 0 < α) (hα : α < 1/3) {ζ e c R : ℝ} (hζ : 0 < ζ)
    {φ : Plane → Plane} (hφ : Measurable φ) (he : 0 < e) (hc : 0 < c)
    (hr : ∀ Y ∈ upperRing α χ n, e ≤ (φ Y).1) (hz : ∀ Y ∈ upperRing α χ n, 0 < (φ Y).2)
    (hR : ∀ Y ∈ upperRing α χ n, (φ Y).1 ≤ R ∧ (φ Y).2 ≤ R)
    (hsep : ∀ Y ∈ upperRing α χ n, ∀ Y' ∈ upperRing α χ n, c*‖Y-Y'‖ ≤ ‖φ Y-φ Y'‖)
    (hLip : ∀ x y : Plane, 0 < x.1 → 0 < x.2 → 0 < y.1 → 0 < y.2 → x ≠ y →
      meridionalRadius (x-y) < max (meridionalRadius x) (meridionalRadius y)/50 →
      |greenFluxMultiplier ζ x-greenFluxMultiplier ζ y| ≤
        1300 * (50/49:ℝ)^4 * meridionalRadius (x-y) /
          (max (meridionalRadius x) (meridionalRadius y))^4)
    (uRing : Plane → Plane)
    (hvelocity : ∀ᵐ Y ∂ringMeasure α χ n,
      (φ Y).1 * ((φ Y).2 * (uRing (φ Y)).1 - (φ Y).1 * (uRing (φ Y)).2) =
        ∫ Y', deriv (fun t : ℝ => meridionalGreen (t • φ Y) (φ Y')) 1 ∂ringMeasure α χ n) :
    let μ := ringMeasure α χ n
    |∫ Y, (φ Y).1 * greenFluxMultiplier ζ (φ Y) *
      ((φ Y).2 * (uRing (φ Y)).1 - (φ Y).1 * (uRing (φ Y)).2) ∂μ| ≤
    7100 * ∫ Y in φ ⁻¹' greenFluxCone ζ, (meridionalRadius (φ Y)^3)⁻¹ *
      (∫ Y', meridionalGreen (φ Y) (φ Y') ∂μ) ∂μ := by
  let μ := ringMeasure α χ n
  letI := ringMeasure_isFiniteMeasure α χ n hα₀ hα
  have hmem := ringMeasure_ae_mem_upperRing α χ n
  have hp : ∀ᵐ Y ∂μ, 0 < (φ Y).1 ∧ 0 < (φ Y).2 :=
    hmem.mono fun Y hY => ⟨he.trans_le (hr Y hY), hz Y hY⟩
  obtain ⟨C,hC⟩ := ringMeasure_le_smul_volume χ n hα₀ hα
  have hne : ∀ᵐ p ∂μ.prod μ, φ p.1 ≠ φ p.2 := by
    filter_upwards [quasiMeasurePreserving_fst.ae hmem,quasiMeasurePreserving_snd.ae hmem,ae_label_pair_ne hC]
      with p ha hb hab
    have hdist := hsep p.1 ha p.2 hb
    have hd := mul_pos hc (norm_pos_iff.mpr (sub_ne_zero.mpr hab))
    intro h
    simp [h] at hdist
    linarith
  have hl : ∀ᵐ p ∂μ.prod μ,
      meridionalRadius (φ p.1-φ p.2) < max (meridionalRadius (φ p.1)) (meridionalRadius (φ p.2))/50 →
      |greenFluxMultiplier ζ (φ p.1)-greenFluxMultiplier ζ (φ p.2)| ≤
        1300 * (50/49:ℝ)^4 * meridionalRadius (φ p.1-φ p.2) /
          (max (meridionalRadius (φ p.1)) (meridionalRadius (φ p.2)))^4 := by
    filter_upwards [quasiMeasurePreserving_fst.ae hp,quasiMeasurePreserving_snd.ae hp,hne] with p ha hb hab
    exact hLip _ _ ha.1 ha.2 hb.1 hb.2 hab
  have heq : (∫ Y, (φ Y).1 * greenFluxMultiplier ζ (φ Y) *
      ((φ Y).2 * (uRing (φ Y)).1 - (φ Y).1 * (uRing (φ Y)).2) ∂μ) =
      ∫ Y, greenFluxMultiplier ζ (φ Y) *
        (∫ Y', deriv (fun t : ℝ => meridionalGreen (t • φ Y) (φ Y')) 1 ∂μ) ∂μ := by
    apply integral_congr_ae
    filter_upwards [hvelocity] with Y hY
    rw [← hY]
    ring
  dsimp only
  rw [heq]
  have hI := integrable_greenFluxMultiplier_mul_deriv_of_label_separation hC hmem hφ hζ he hc hr hz hR hsep
  have hW := integrable_greenFluxWeight_mul_green_of_label_separation hC hmem hφ hζ hc
    (fun Y hY => ⟨he.trans_le (hr Y hY),(hz Y hY).le⟩) (fun Y hY => (hR Y hY).1) hsep
  exact abs_integral_meridionalGreen_pair_flux_le ζ hφ hp hne hl hI hW

/-- The localized estimate for the physical velocity of one transported ring.
The Lipschitz hypothesis for the cutoff function is used only for the near pairs. -/
theorem abs_transportedRingVelocity_cone_flux_le {α : ℝ} (χ : RingCutoff) (n : ℕ)
    (hα₀ : 0 < α) (hα : α < 1/3) {ζ c : ℝ} (hζ : 0 < ζ)
    {φ : Plane → Plane} (hφ : Continuous φ) (hc : 0 < c)
    (hpos : ∀ Y ∈ upperRing α χ n, 0 < (φ Y).1 ∧ 0 < (φ Y).2)
    (hsep : ∀ Y ∈ upperRing α χ n, ∀ Y' ∈ upperRing α χ n, c*‖Y-Y'‖ ≤ ‖φ Y-φ Y'‖)
    {q : ℝ → ℝ → ℝ} (hq : Continuous (azimuthalVorticity q))
    (hsp : HasCompactSupport (azimuthalVorticity q)) (ho : ∀ r z, q r (-z) = -q r z)
    (hd : ∀ Y ∈ upperRing α χ n, DifferentiableAt ℝ φ Y)
    (hj : ∀ Y ∈ upperRing α χ n, (φ Y).1 * LinearMap.det (fderiv ℝ φ Y).toLinearMap = Y.1)
    (ht : ∀ Y ∈ upperRing α χ n, q (φ Y).1 (φ Y).2 = (φ Y).1/Y.1 * initialVorticity α χ Y.1 Y.2)
    (hLip : ∀ x y : Plane, 0 < x.1 → 0 < x.2 → 0 < y.1 → 0 < y.2 → x ≠ y →
      meridionalRadius (x-y) < max (meridionalRadius x) (meridionalRadius y)/50 →
      |greenFluxMultiplier ζ x-greenFluxMultiplier ζ y| ≤
        1300 * (50/49:ℝ)^4 * meridionalRadius (x-y) /
          (max (meridionalRadius x) (meridionalRadius y))^4) :
    let μ := ringMeasure α χ n
    let u := fun Y => transportedRingVelocity α χ φ q n (meridionalEmbedding (φ Y))
    |∫ Y, (φ Y).1 * greenFluxMultiplier ζ (φ Y) * ((φ Y).2*u Y 0 - (φ Y).1*u Y 2) ∂μ| ≤
      7100 * ∫ Y in φ ⁻¹' greenFluxCone ζ, (meridionalRadius (φ Y)^3)⁻¹ *
        (∫ Y', meridionalGreen (φ Y) (φ Y') ∂μ) ∂μ := by
  let A := upperRing α χ n
  let μ := ringMeasure α χ n
  let uRing := fun x => let u := transportedRingVelocity α χ φ q n (meridionalEmbedding x); (u 0,u 2)
  have hmem := ringMeasure_ae_mem_upperRing α χ n
  have hA : A.Nonempty := by
    have hmass := ringMeasure_mass_lower_quarter α χ n hα₀ hα
    have hposmass := (show 0 < initialR α n ^ (1+α) * initialZ α n / 4 by
      positivity [initialR_pos α hα₀ hα n,initialZ_pos α n]).trans_le hmass
    by_contra hA
    have hmeasure : μ = 0 := by
      change ringMeasure α χ n = 0
      rw [← Measure.restrict_eq_self_of_ae_mem hmem]
      change μ.restrict A = 0
      rw [not_nonempty_iff_eq_empty.mp hA]
      simp
    change 0 < μ.real univ at hposmass
    simp [hmeasure] at hposmass
  have hK : IsCompact A := isCompact_upperRing χ n hα₀ hα
  obtain ⟨Yr,hYr,hMin⟩ := hK.exists_isMinOn hA (continuous_fst.comp hφ).continuousOn
  obtain ⟨R,hR⟩ := hK.exists_bound_of_continuousOn hφ.continuousOn
  have hR' (Y : Plane) (hY : Y ∈ A) : (φ Y).1 ≤ R ∧ (φ Y).2 ≤ R := by
    have H := hR Y hY
    rw [Prod.norm_def, max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs] at H
    exact ⟨(le_abs_self _).trans H.1,(le_abs_self _).trans H.2⟩
  have hInj : InjOn φ A := by
    intro a ha b hb hab
    by_contra hne
    have hdist := hsep a ha b hb
    have hposdist := mul_pos hc (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
    simp [hab] at hdist
    linarith
  have hvelocity : ∀ᵐ Y ∂μ, (φ Y).1*((φ Y).2*(uRing (φ Y)).1 - (φ Y).1*(uRing (φ Y)).2) =
      ∫ Y', deriv (fun t : ℝ => meridionalGreen (t • φ Y) (φ Y')) 1 ∂μ := by
    filter_upwards [hmem] with Y hY
    exact transportedRingVelocity_greenFlux_eq χ hα₀ hα n hq hsp ho hd hInj hpos hj ht hY
  exact abs_ring_green_pair_flux_le χ n hα₀ hα hζ hφ.measurable (hpos Yr hYr).1 hc
    (fun _ hY => hMin hY) (fun Y hY => (hpos Y hY).2) hR' hsep hLip uRing hvelocity

end
end EulerBlowup
