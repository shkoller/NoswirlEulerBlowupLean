import EulerBlowup.ExteriorKernel

/-! Averaging the normalized kernel with a nonnegative density and zero first moment. -/
namespace EulerBlowup
open Set Filter MeasureTheory ContinuousLinearMap
open scoped RealInnerProductSpace Topology
noncomputable section

def exteriorScaledWeight (b : ℝ) (v x : Space) : ℝ := exteriorUnitWeight v (b⁻¹ • x)

def exteriorScaledWeightD (b : ℝ) (v x : Space) : Space →L[ℝ] ℝ :=
  b⁻¹ • exteriorUnitWeightD v (b⁻¹ • x)

private theorem exteriorScaledWeight_hasFDerivAt {b : ℝ} {v x : Space}
    (hb : 0 < b) (hv : ‖v‖ ≤ 1) (hx : ‖x‖ < b) :
    HasFDerivAt (exteriorScaledWeight b v) (exteriorScaledWeightD b v x) x := by
  have hnx : ‖b⁻¹ • x‖ < 1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hb),← div_eq_inv_mul]
    exact (div_lt_one₀ hb).mpr hx
  have h := (exteriorUnitWeight_hasFDerivAt hv hnx).comp x
    ((hasFDerivAt_id x).const_smul b⁻¹)
  convert h using 1
  apply ContinuousLinearMap.ext
  intro u
  simp [exteriorScaledWeightD,smul_eq_mul]

private theorem exteriorScaledWeight_at_zero (b : ℝ) (v : Space) : exteriorScaledWeight b v 0 = 1 := by
  simp [exteriorScaledWeight,exteriorUnitWeight_at_zero]

private theorem exteriorScaledWeightD_at_zero (b : ℝ) (v : Space) :
    exteriorScaledWeightD b v 0 = (5:ℝ) • innerSL ℝ (b⁻¹ • v) := by
  simp [exteriorScaledWeightD,exteriorUnitWeightD_at_zero,smul_smul,mul_comm]

private theorem norm_scale_le {ρ b a : ℝ} (hρ : 0 < ρ) (hb : ρ ≤ b) {x : Space}
    (hx : ‖x‖ ≤ a*ρ) : ‖b⁻¹ • x‖ ≤ a := by
  have hb₀ : 0 < b := hρ.trans_le hb
  have ha : 0 ≤ a := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hx) hρ
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hb₀),← div_eq_inv_mul]
  exact (div_le_iff₀ hb₀).mpr (hx.trans (mul_le_mul_of_nonneg_left hb ha))

private theorem exteriorScaledWeightD_sub_le {ρ b a : ℝ} (hρ : 0 < ρ) (hb : ρ ≤ b)
    {v x y : Space} (hv : ‖v‖ ≤ 1) (ha : a < 1) (hx : ‖x‖ ≤ a*ρ) (hy : ‖y‖ ≤ a*ρ) :
    ‖exteriorScaledWeightD b v x-exteriorScaledWeightD b v y‖ ≤ ((40/(1-a)^7)/ρ^2)*‖x-y‖ := by
  have hb₀ : 0 < b := hρ.trans_le hb
  have hh := exteriorUnitWeightD_lipschitzOn hv ha (norm_scale_le hρ hb hx) (norm_scale_le hρ hb hy)
  have h₁ : b⁻¹ ≤ ρ⁻¹ := (inv_le_inv₀ hb₀ hρ).mpr hb
  have hK : 0 ≤ 40/(1-a)^7 := by positivity [sub_pos.mpr ha]
  rw [exteriorScaledWeightD,exteriorScaledWeightD,← smul_sub,norm_smul,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hb₀)]
  rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hb₀)] at hh
  calc
    _ ≤ b⁻¹*(40/(1-a)^7*(b⁻¹*‖x-y‖)) := mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr hb₀.le)
    _ ≤ ρ⁻¹*(40/(1-a)^7*(ρ⁻¹*‖x-y‖)) :=
      mul_le_mul h₁ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h₁ (norm_nonneg _)) hK)
        (by positivity) (by positivity)
    _ = _ := by simp only [div_eq_mul_inv,← inv_pow]; ring

private theorem exteriorScaledWeight_taylor {ρ b a : ℝ} (hρ : 0 < ρ) (hb : ρ ≤ b)
    {v x : Space} (hv : ‖v‖ ≤ 1) (ha : a < 1) (hx : ‖x‖ ≤ a*ρ) :
    ‖exteriorScaledWeight b v x-1-exteriorScaledWeightD b v 0 x‖ ≤
      ((20/(1-a)^7)/ρ^2)*‖x‖^2 := by
  have hb₀ : 0 < b := hρ.trans_le hb
  have h₁ : b⁻¹ ≤ ρ⁻¹ := (inv_le_inv₀ hb₀ hρ).mpr hb
  have hK : 0 ≤ 20/(1-a)^7 := by positivity [sub_pos.mpr ha]
  have hh := exteriorUnitWeight_taylor hv ha (norm_scale_le hρ hb hx)
  have h₂ : (exteriorUnitWeightD v 0) (b⁻¹ • x) = exteriorScaledWeightD b v 0 x := by
    simp [exteriorScaledWeightD,map_smul]
  rw [h₂,norm_smul,Real.norm_eq_abs (b⁻¹),abs_of_pos (inv_pos.mpr hb₀)] at hh
  have hh' : (b⁻¹*‖x‖)^2 ≤ (ρ⁻¹*‖x‖)^2 :=
    pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right h₁ (norm_nonneg _)) 2
  refine hh.trans ((mul_le_mul_of_nonneg_left hh' hK).trans_eq ?_)
  simp only [div_eq_mul_inv,← inv_pow]
  ring

private theorem exteriorScaledWeightD_norm_le {ρ b a : ℝ} (hρ : 0 < ρ) (hb : ρ ≤ b)
    {v x : Space} (hv : ‖v‖ ≤ 1) (ha : a < 1) (hx : ‖x‖ ≤ a*ρ) :
    ‖exteriorScaledWeightD b v x‖ ≤ (5+(40/(1-a)^7)*a)/ρ := by
  have hb₀ : 0 < b := hρ.trans_le hb
  have ha₀ : 0 ≤ a := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hx) hρ
  have hh := exteriorScaledWeightD_sub_le hρ hb hv ha hx (show ‖(0:Space)‖ ≤ a*ρ by rw [norm_zero]; exact mul_nonneg ha₀ hρ.le)
  have hv₀ : ‖exteriorScaledWeightD b v 0‖ ≤ 5/ρ := by
    rw [exteriorScaledWeightD_at_zero,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 5)]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num) |>.trans_eq (div_eq_mul_inv ..).symm
    calc
      _ ≤ ‖innerSL ℝ (E := Space)‖*‖b⁻¹ • v‖ := (innerSL ℝ (E := Space)).le_opNorm _
      _ ≤ 1*(b⁻¹*‖v‖) := by
        rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hb₀)]
        exact mul_le_mul_of_nonneg_right (norm_innerSL_le ℝ) (by positivity)
      _ ≤ ρ⁻¹ := by
        rw [one_mul]
        exact (mul_le_of_le_one_right (inv_nonneg.mpr hb₀.le) hv).trans ((inv_le_inv₀ hb₀ hρ).mpr hb)
  calc
    _ ≤ ‖exteriorScaledWeightD b v x-exteriorScaledWeightD b v 0‖+‖exteriorScaledWeightD b v 0‖ :=
      norm_le_norm_sub_add _ _
    _ ≤ ((40/(1-a)^7)/ρ^2)*(a*ρ)+5/ρ := add_le_add
      ((by simpa only [sub_zero] using hh : _ ≤ _).trans
        (mul_le_mul_of_nonneg_left hx (by positivity [sub_pos.mpr ha]))) hv₀
    _ = _ := by field_simp [hρ.ne']; ring

variable {P : Type*} [MeasurableSpace P]

def exteriorAverage (μ : Measure P) (b : P → ℝ) (v : P → Space) (w : P → ℝ) (x : Space) : ℝ :=
  ∫ y, w y*exteriorScaledWeight (b y) (v y) x ∂μ

def exteriorAverageD (μ : Measure P) (b : P → ℝ) (v : P → Space) (w : P → ℝ)
    (x : Space) : Space →L[ℝ] ℝ :=
  ∫ y, w y • exteriorScaledWeightD (b y) (v y) x ∂μ

private theorem exterior_measurable_rpow (s : ℝ) : Measurable (fun x : ℝ => x^s) := by
  apply measurable_of_measurable_on_compl_singleton (0:ℝ)
  apply Continuous.measurable
  apply continuousOn_iff_continuous_restrict.mp
  intro x hx
  exact (Real.continuousAt_rpow_const x s (Or.inl hx)).continuousWithinAt

private theorem exteriorAverage_measurable_integrand {b : P → ℝ} {v : P → Space} {w : P → ℝ}
    (hb : Measurable b) (hv : Measurable v) (hw : Measurable w) (x : Space) :
    Measurable (fun y => w y*exteriorScaledWeight (b y) (v y) x) := by
  have hS : Measurable (fun y => (b y)⁻¹ • x) := hb.inv.smul measurable_const
  have hD : Measurable (fun y => exteriorUnitDenominator (v y) ((b y)⁻¹ • x)) := by
    unfold exteriorUnitDenominator
    exact (((hS.sub hv).norm.pow_const 2).add_const 1).sub (hv.norm.pow_const 2)
  exact hw.mul ((exterior_measurable_rpow _).comp hD)

private theorem exteriorAverageD_measurable_integrand {b : P → ℝ} {v : P → Space} {w : P → ℝ}
    (hb : Measurable b) (hv : Measurable v) (hw : Measurable w) (x : Space) :
    Measurable (fun y => w y • exteriorScaledWeightD (b y) (v y) x) := by
  have hS : Measurable (fun y => (b y)⁻¹ • x) := hb.inv.smul measurable_const
  have hD : Measurable (fun y => exteriorUnitDenominator (v y) ((b y)⁻¹ • x)) := by
    unfold exteriorUnitDenominator
    exact (((hS.sub hv).norm.pow_const 2).add_const 1).sub (hv.norm.pow_const 2)
  exact hw.smul (hb.inv.smul ((((exterior_measurable_rpow _).comp hD).const_mul (-5)).smul
    ((innerSL ℝ (E := Space)).continuous.measurable.comp (hS.sub hv))))

theorem exteriorAverage_integrable_integrand {μ : Measure P} {b : P → ℝ} {v : P → Space}
    {w : P → ℝ} (hb : Measurable b) (hv : Measurable v) (hw : Measurable w) (hi : Integrable w μ)
    {ρ a : ℝ} (hρ : 0 < ρ) (hpar : ∀ᵐ y ∂μ, ρ ≤ b y ∧ ‖v y‖ ≤ 1)
    (ha : a < 1) {x : Space} (hx : ‖x‖ ≤ a*ρ) :
    Integrable (fun y => w y*exteriorScaledWeight (b y) (v y) x) μ := by
  apply (hi.norm.mul_const (((1-a)^2)^(-(5/2:ℝ)))).mono'
    (exteriorAverage_measurable_integrand hb hv hw x).aestronglyMeasurable
  refine hpar.mono fun y hy => ?_
  have hx' := norm_scale_le hρ hy.1 hx
  have h₁ : 0 < 1-a := sub_pos.mpr ha
  have h₂ := (pow_le_pow_left₀ h₁.le (sub_le_sub_left hx' 1) 2).trans
    (exteriorUnitDenominator_lower hy.2 ((b y)⁻¹ • x))
  rw [norm_mul]
  have hh := Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos h₁) h₂ (by norm_num : (-(5/2:ℝ)) ≤ 0)
  have h₃ : 0 ≤ exteriorScaledWeight (b y) (v y) x :=
    Real.rpow_nonneg ((sq_nonneg _).trans h₂) _
  rw [Real.norm_eq_abs (exteriorScaledWeight ..),abs_of_nonneg h₃]
  exact mul_le_mul_of_nonneg_left hh (norm_nonneg _)

private theorem exteriorAverageD_integrable_integrand {μ : Measure P} {b : P → ℝ} {v : P → Space}
    {w : P → ℝ} (hb : Measurable b) (hv : Measurable v) (hw : Measurable w) (hi : Integrable w μ)
    {ρ a : ℝ} (hρ : 0 < ρ) (hpar : ∀ᵐ y ∂μ, ρ ≤ b y ∧ ‖v y‖ ≤ 1)
    (ha : a < 1) {x : Space} (hx : ‖x‖ ≤ a*ρ) :
    Integrable (fun y => w y • exteriorScaledWeightD (b y) (v y) x) μ := by
  apply (hi.norm.mul_const ((5+(40/(1-a)^7)*a)/ρ)).mono'
    (exteriorAverageD_measurable_integrand hb hv hw x).aestronglyMeasurable
  refine hpar.mono fun y hy => ?_
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (exteriorScaledWeightD_norm_le hρ hy.1 hy.2 ha hx) (norm_nonneg _)

theorem exteriorAverage_hasFDerivAt {μ : Measure P} {b : P → ℝ} {v : P → Space}
    {w : P → ℝ} (hb : Measurable b) (hv : Measurable v) (hw : Measurable w) (hi : Integrable w μ)
    {ρ : ℝ} (hρ : 0 < ρ) (hpar : ∀ᵐ y ∂μ, ρ ≤ b y ∧ ‖v y‖ ≤ 1)
    {x : Space} (hx : ‖x‖ < ρ) :
    HasFDerivAt (exteriorAverage μ b v w) (exteriorAverageD μ b v w x) x := by
  obtain ⟨a,ha,hA⟩ := exists_between ((div_lt_one₀ hρ).mpr hx)
  have hax : ‖x‖ < a*ρ := (div_lt_iff₀ hρ).mp ha
  have hball : Metric.ball (0:Space) (a*ρ) ∈ 𝓝 x := Metric.isOpen_ball.mem_nhds
    (by simpa only [Metric.mem_ball,dist_zero_right] using hax)
  have hpt (z : Space) (hz : z ∈ Metric.ball (0:Space) (a*ρ)) : ‖z‖ < a*ρ :=
    by simpa only [Metric.mem_ball,dist_zero_right] using hz
  refine (hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := μ)
    (F := fun z y => w y*exteriorScaledWeight (b y) (v y) z)
    (F' := fun z y => w y • exteriorScaledWeightD (b y) (v y) z)
    (bound := fun y => ‖w y‖*((5+(40/(1-a)^7)*a)/ρ)) hball ?_
    (exteriorAverage_integrable_integrand hb hv hw hi hρ hpar hA hax.le)
    (exteriorAverageD_measurable_integrand hb hv hw x).aestronglyMeasurable ?_
    (hi.norm.mul_const _) ?_)
  · exact Eventually.of_forall fun z => (exteriorAverage_measurable_integrand hb hv hw z).aestronglyMeasurable
  · refine hpar.mono fun y hy z hz => ?_
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (exteriorScaledWeightD_norm_le hρ hy.1 hy.2 hA (hpt z hz).le)
      (norm_nonneg _)
  · refine hpar.mono fun y hy z hz => ?_
    have h := exteriorScaledWeight_hasFDerivAt (hρ.trans_le hy.1) hy.2
      ((hpt z hz).trans_le ((mul_le_of_le_one_left hρ.le hA.le).trans hy.1))
    simpa only [smul_eq_mul] using h.const_smul (w y)

theorem exteriorAverageD_at_zero {μ : Measure P} {b : P → ℝ} {v : P → Space} {w : P → ℝ}
    (hb : Measurable b) (hv : Measurable v) (hw : Measurable w) (hi : Integrable w μ)
    {ρ : ℝ} (hρ : 0 < ρ) (hpar : ∀ᵐ y ∂μ, ρ ≤ b y ∧ ‖v y‖ ≤ 1)
    (hmoment : (∫ y, (w y*(b y)⁻¹) • v y ∂μ) = 0) :
    exteriorAverageD μ b v w 0 = 0 := by
  have hi' : Integrable (fun y => (w y*(b y)⁻¹) • v y) μ := by
    apply (hi.norm.mul_const ρ⁻¹).mono' ((hw.mul hb.inv).smul hv).aestronglyMeasurable
    refine hpar.mono fun y hy => ?_
    have hby : 0 < b y := hρ.trans_le hy.1
    rw [norm_smul,norm_mul,Real.norm_eq_abs ((b y)⁻¹),abs_of_pos (inv_pos.mpr hby)]
    exact (mul_le_of_le_one_right (by positivity) hy.2).trans
      (mul_le_mul_of_nonneg_left ((inv_le_inv₀ hby hρ).mpr hy.1) (norm_nonneg _))
  let L : Space →L[ℝ] (Space →L[ℝ] ℝ) := innerSL ℝ
  unfold exteriorAverageD
  have hh (y : P) : w y • exteriorScaledWeightD (b y) (v y) 0 =
      (5:ℝ) • L ((w y*(b y)⁻¹) • v y) := by
    rw [exteriorScaledWeightD_at_zero]
    change w y • (5:ℝ) • L ((b y)⁻¹ • v y) = (5:ℝ) • L ((w y*(b y)⁻¹) • v y)
    simp only [map_smul,smul_smul]
    congr 1
    ring
  simp_rw [hh]
  rw [integral_smul,L.integral_comp_comm hi',hmoment,map_zero,smul_zero]

private theorem exteriorAverage_at_zero {μ : Measure P} {b : P → ℝ} {v : P → Space} {w : P → ℝ} :
    exteriorAverage μ b v w 0 = ∫ y, w y ∂μ := by
  simp [exteriorAverage,exteriorScaledWeight_at_zero]

/-- The centered average has quadratic value error and a derivative with the
Lipschitz constant from the normalized kernel. -/
theorem exteriorAverage_centered_bounds {μ : Measure P} {b : P → ℝ} {v : P → Space} {w : P → ℝ}
    (hb : Measurable b) (hv : Measurable v) (hw : Measurable w) (hi : Integrable w μ)
    (hw₀ : ∀ᵐ y ∂μ, 0 ≤ w y)
    {ρ : ℝ} (hρ : 0 < ρ) (hpar : ∀ᵐ y ∂μ, ρ ≤ b y ∧ ‖v y‖ ≤ 1)
    (hmoment : (∫ y, (w y*(b y)⁻¹) • v y ∂μ) = 0)
    {a : ℝ} (ha : a < 1) {x x' : Space} (hx : ‖x‖ ≤ a*ρ) (hx' : ‖x'‖ ≤ a*ρ) :
    let m := ∫ y, w y ∂μ
    ‖exteriorAverage μ b v w x-m‖ ≤ m*((20/(1-a)^7)/ρ^2)*‖x‖^2 ∧
    ‖exteriorAverageD μ b v w x‖ ≤ m*((40/(1-a)^7)/ρ^2)*‖x‖ ∧
    ‖exteriorAverageD μ b v w x-exteriorAverageD μ b v w x'‖ ≤
      m*((40/(1-a)^7)/ρ^2)*‖x-x'‖ := by
  let m := ∫ y, w y ∂μ
  have h₀ : ‖(0:Space)‖ ≤ a*ρ := by rw [norm_zero]; exact (norm_nonneg x).trans hx
  have hcenter := exteriorAverageD_at_zero hb hv hw hi hρ hpar hmoment
  have hLip {u u' : Space} (hu : ‖u‖ ≤ a*ρ) (hu' : ‖u'‖ ≤ a*ρ) :
      ‖exteriorAverageD μ b v w u-exteriorAverageD μ b v w u'‖ ≤ m*((40/(1-a)^7)/ρ^2)*‖u-u'‖ := by
    unfold exteriorAverageD
    rw [← integral_sub (exteriorAverageD_integrable_integrand hb hv hw hi hρ hpar ha hu)
      (exteriorAverageD_integrable_integrand hb hv hw hi hρ hpar ha hu')]
    have hbound : ∀ᵐ p ∂μ, ‖w p • exteriorScaledWeightD (b p) (v p) u -
        w p • exteriorScaledWeightD (b p) (v p) u'‖ ≤ w p*(((40/(1-a)^7)/ρ^2)*‖u-u'‖) := by
      filter_upwards [hpar,hw₀] with p hp hwp
      rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg hwp]
      exact mul_le_mul_of_nonneg_left (exteriorScaledWeightD_sub_le hρ hp.1 hp.2 ha hu hu') hwp
    have hh := norm_integral_le_of_norm_le (hi.mul_const _) hbound
    rw [integral_mul_const] at hh
    exact hh.trans_eq (by unfold m; ring)
  refine ⟨?_,?_,hLip hx hx'⟩
  · have hD := exteriorAverageD_integrable_integrand hb hv hw hi hρ hpar ha h₀
    let L := ContinuousLinearMap.apply ℝ ℝ x
    have hL : Integrable (fun y => w y*exteriorScaledWeightD (b y) (v y) 0 x) μ :=
      L.integrable_comp hD
    have hL₀ : (∫ y, w y*exteriorScaledWeightD (b y) (v y) 0 x ∂μ) = 0 := by
      have hh := L.integral_comp_comm hD
      change _ = L (exteriorAverageD μ b v w 0) at hh
      rw [hcenter,map_zero] at hh
      exact hh
    unfold exteriorAverage
    have hF := exteriorAverage_integrable_integrand hb hv hw hi hρ hpar ha hx
    rw [← sub_zero (∫ y, w y*exteriorScaledWeight (b y) (v y) x ∂μ-m),← hL₀]
    unfold m
    have hSub : Integrable (fun y => w y*exteriorScaledWeight (b y) (v y) x-w y) μ := hF.sub hi
    rw [← integral_sub hF hi,← integral_sub hSub hL]
    have hbound : ∀ᵐ p ∂μ, ‖w p*exteriorScaledWeight (b p) (v p) x-w p-
        w p*exteriorScaledWeightD (b p) (v p) 0 x‖ ≤ w p*(((20/(1-a)^7)/ρ^2)*‖x‖^2) := by
      filter_upwards [hpar,hw₀] with p hp hwp
      rw [show w p*exteriorScaledWeight (b p) (v p) x-w p-w p*exteriorScaledWeightD (b p) (v p) 0 x =
        w p*(exteriorScaledWeight (b p) (v p) x-1-exteriorScaledWeightD (b p) (v p) 0 x) by ring,
        norm_mul,Real.norm_eq_abs (w p),abs_of_nonneg hwp]
      exact mul_le_mul_of_nonneg_left (exteriorScaledWeight_taylor hρ hp.1 hp.2 ha hx) hwp
    have hh := norm_integral_le_of_norm_le (hi.mul_const _) hbound
    rw [integral_mul_const] at hh
    exact hh.trans_eq (by ring)
  · simpa only [hcenter,sub_zero] using hLip hx h₀

end
end EulerBlowup
