import EulerBlowup.GreenFarPotential
import EulerBlowup.RingDensity
import Mathlib.MeasureTheory.Constructions.HaarToSphere

/-! Control of the Green potential at points closer to the origin than half the splitting radius. -/
namespace EulerBlowup
open Set Filter MeasureTheory Metric
open scoped ENNReal NNReal
noncomputable section
local notation "Plane" => ℝ × ℝ

private def diskKernel (ρ : ℝ) (x : Plane) := if ‖x‖ ≤ ρ then ‖x‖⁻¹ else 0

private theorem diskKernel_integral {ρ : ℝ} (hρ : 0 < ρ) :
    Integrable (diskKernel ρ) ∧ ∫ x : Plane, diskKernel ρ x = 8*ρ := by
  letI : (volume : Measure Plane).IsAddHaarMeasure := by rw [Measure.volume_eq_prod]; infer_instance
  let F := fun r : ℝ => if r ≤ ρ then r⁻¹ else 0
  have hdim : Module.finrank ℝ Plane = 2 := by simp [Module.finrank_prod]
  have hp (r : ℝ) (hr : r ∈ Ioi (0:ℝ)) :
      r^(Module.finrank ℝ Plane - 1) • F r = (Ioc 0 ρ).indicator (fun _ => (1:ℝ)) r := by
    have hn : 0 < r := hr
    by_cases h : r ≤ ρ
    · simp [F,hdim,h,hn.ne',indicator_of_mem (show r ∈ Ioc 0 ρ from ⟨hn,h⟩)]
    · simp [F,h]
  have hi : Integrable ((Ioc 0 ρ).indicator (fun _ : ℝ => (1:ℝ))) :=
    (integrableOn_const measure_Ioc_lt_top.ne).integrable_indicator measurableSet_Ioc
  have hv : (volume : Measure Plane).real (ball 0 1) = 4 := by
    change (volume (ball ((0:ℝ),(0:ℝ)) 1)).toReal = _
    rw [← ball_prod_same,Measure.volume_eq_prod,Measure.prod_prod,Real.volume_ball]
    norm_num
  constructor
  · apply (integrable_fun_norm_addHaar (volume : Measure Plane) (f := F)).2
    exact hi.integrableOn.congr_fun (fun r hr => (hp r hr).symm) measurableSet_Ioi
  · change (∫ x : Plane, F ‖x‖) = _
    rw [integral_fun_norm_addHaar volume F,hv,hdim]
    have h₁ := setIntegral_congr_fun (μ := volume) measurableSet_Ioi hp
    rw [hdim] at h₁
    rw [h₁,integral_indicator measurableSet_Ioc,Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_left.mpr (show Ioc 0 ρ ⊆ Ioi 0 from fun _ h => h.1),setIntegral_one_eq_measureReal]
    simp only [Measure.real,Real.volume_Ioc,sub_zero,ENNReal.toReal_ofReal hρ.le,smul_eq_mul,nsmul_eq_mul]
    ring

private theorem sup_norm_le_radius (x : Plane) : ‖x‖ ≤ meridionalRadius x := by
  rw [Prod.norm_def]
  apply max_le
  · rw [Real.norm_eq_abs]
    apply (sq_le_sq₀ (abs_nonneg _) (show 0 ≤ meridionalRadius x from norm_nonneg _)).mp
    rw [sq_abs,meridionalRadius_sq]; linarith [sq_nonneg x.2]
  · rw [Real.norm_eq_abs]
    apply (sq_le_sq₀ (abs_nonneg _) (show 0 ≤ meridionalRadius x from norm_nonneg _)).mp
    rw [sq_abs,meridionalRadius_sq]; linarith [sq_nonneg x.1]

/-- If |x| ≤ ζ/2, the Green potential of all labels with |φ| < ζ is at most 16 Q ζ³.
Both the measure comparison and the singular integral use meridional area. -/
theorem ring_innerBall_potential {α : ℝ} (χ : RingCutoff) (hp : 0 < α) (hα : α < 1/3)
    (n : ℕ) {φ : Plane → Plane} (hc : Continuous φ)
    (hd : ∀ y ∈ upperRing α χ n, DifferentiableAt ℝ φ y) (hi : InjOn φ (upperRing α χ n))
    (hpos : ∀ y ∈ upperRing α χ n, 0 < (φ y).1 ∧ 0 < (φ y).2)
    (hj : ∀ y ∈ upperRing α χ n, (φ y).1*LinearMap.det (fderiv ℝ φ y).toLinearMap = y.1)
    {Q ζ : ℝ} (hQ : 0 ≤ Q) (hζ : 0 < ζ)
    (hbound : ∀ y ∈ upperRing α χ n, -initialVorticity α χ y.1 y.2/y.1 ≤ Q)
    {x : Plane} (hr : 0 < x.1) (hz : 0 < x.2) (hx : meridionalRadius x ≤ ζ/2) :
    let μ := ringMeasure α χ n
    (∫ Y in {y | meridionalRadius (φ y) < ζ}, meridionalGreen x (φ Y)/meridionalRadius x ∂μ) ≤
      16*Q*ζ^3 := by
  let μ := ringMeasure α χ n
  let ν := μ.map φ
  let S := {y : Plane | meridionalRadius y < ζ}
  let D := {y : Plane | y.1 ≤ ζ}
  let f := fun y => meridionalGreen x y/meridionalRadius x
  let g := fun y : Plane => diskKernel (2*ζ) (x-y)
  have hS : MeasurableSet S := measurableSet_lt continuous_meridionalRadius.measurable measurable_const
  have hf : Measurable f := (measurable_green_at x).div_const _
  have hsub : S ⊆ D := fun y hy => le_trans ((le_abs_self y.1).trans
    (((norm_fst_le y).trans (sup_norm_le_radius y)) : ‖y.1‖ ≤ _)) (le_of_lt hy)
  have hdom : ν.restrict S ≤ ENNReal.ofReal (Q*ζ) • volume := (Measure.restrict_mono_set ν hsub).trans
    (ringMeasure_map_restrict_radius_le χ hp hα n hc hd hi (fun y hy => (hpos y hy).1) hj hQ hbound)
  have hg := diskKernel_integral (by positivity : 0 < 2*ζ)
  have hgi : Integrable g := (integrable_comp_sub_left _ x).2 hg.1
  have hνg : Integrable g (ν.restrict S) :=
    (hgi.smul_measure (by exact ENNReal.ofReal_ne_top : ENNReal.ofReal (Q*ζ) ≠ ⊤)).mono_measure hdom
  have gn (y : Plane) : 0 ≤ g y := by dsimp [g,diskKernel]; split <;> positivity
  have hgiν : (∫ y in S, g y ∂ν) ≤ (Q*ζ)*(8*(2*ζ)) := by
    have h := integral_mono_measure hdom (Eventually.of_forall gn) (hgi.smul_measure ENNReal.ofReal_ne_top)
    rw [integral_smul_measure,ENNReal.toReal_ofReal (mul_nonneg hQ hζ.le),smul_eq_mul,
      show (∫ y, g y) = 8*(2*ζ) from (integral_sub_left_eq_self _ volume x).trans hg.2] at h
    exact h
  have hnull : (ν.restrict S) {x} = 0 := by
    apply le_antisymm _ (zero_le _)
    apply (hdom {x}).trans
    simp
  have hane : ∀ᵐ y ∂ν.restrict S, y ≠ x := by
    simpa only [ae_iff,not_not,setOf_eq_eq_singleton] using hnull
  have hupper : ∀ᵐ y ∂ν, 0 < y.1 ∧ 0 < y.2 := by
    apply (ae_map_iff hc.measurable.aemeasurable
      ((measurableSet_lt measurable_const measurable_fst).inter
        (measurableSet_lt measurable_const measurable_snd))).2
    exact (ringMeasure_ae_mem_upperRing α χ n).mono hpos
  have hb : 0 < meridionalRadius x := meridionalRadius_pos (fun h => hr.ne' (by simp [h]))
  have hmajor : ∀ᵐ y ∂ν.restrict S, ‖f y‖ ≤ ζ*g y := by
    filter_upwards [ae_restrict_mem hS,hane,ae_restrict_of_ae hupper] with y hy hne hpy
    have hyζ : meridionalRadius y < ζ := hy
    have hrad : ‖x-y‖ ≤ 2*ζ := (norm_sub_le _ _).trans (by linarith only [sup_norm_le_radius x,sup_norm_le_radius y,hx,hyζ,hζ])
    have hxi : x.1 ≤ meridionalRadius x := (le_abs_self _).trans ((norm_fst_le x).trans (sup_norm_le_radius x))
    have hζr : y.1 ≤ ζ := hsub hy
    have hprod : x.1*y.1 ≤ meridionalRadius x*ζ :=
      mul_le_mul hxi hζr hpy.1.le (norm_nonneg _)
    have hk := abs_green_le_inverse_dist hr hz hpy.1 hpy.2 hne.symm
    rw [show ‖f y‖ = |meridionalGreen x y|/meridionalRadius x from by simp [f,Real.norm_eq_abs,abs_of_pos hb],
      show g y = ‖x-y‖⁻¹ from if_pos hrad,div_le_iff₀ hb]
    apply hk.trans
    calc
      _ ≤ (meridionalRadius x*ζ)*‖x-y‖⁻¹ := mul_le_mul hprod
        (inv_anti₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)) (sup_norm_le_radius _)) (by positivity [show 0≤meridionalRadius (x-y) from norm_nonneg _]) (by positivity)
      _ = _ := by ring
  have hiν := (hνg.const_mul ζ).mono' hf.aestronglyMeasurable hmajor
  have hfinal := integral_mono_ae hiν (hνg.const_mul ζ)
    (hmajor.mono fun y hy => (le_abs_self (f y)).trans hy)
  rw [integral_const_mul] at hfinal
  change (∫ y in φ ⁻¹' S, f (φ y) ∂μ) ≤ _
  rw [← setIntegral_map hS hf.aestronglyMeasurable hc.measurable.aemeasurable]
  exact hfinal.trans ((mul_le_mul_of_nonneg_left hgiν hζ.le).trans_eq (by ring))

/-- Low observation radii require two estimates for the inducing point. Inside ζ,
the local vorticity bound controls the inverse-distance singularity. Outside ζ
the exterior half-strain bound applies directly. -/
theorem euler_green_small_radius {α B s ζ Q : ℝ} (χ : RingCutoff) (hp : 0 < α)
    (hα : α < 1/3) (n : ℕ) {I : Set ℝ} {u₀ : Space → Space} {u : Space → ℝ → Space}
    {p : Space → ℝ → ℝ} {φ : Plane → ℝ → Plane} (he : ClassicalEulerOn α I u₀ u p)
    (hn : NoSwirlOn I u) (hf : IsMeridionalFlowOn I u φ) (hI : Icc 0 B ⊆ I) (hs : s ∈ Icc 0 B)
    (hplane : ∀ t ∈ Icc 0 B, ∀ r : ℝ, u (meridionalEmbedding (r,0)) t 2 = 0)
    (hQ : 0 ≤ Q) (hbound : ∀ Y ∈ upperRing α χ n, -initialVorticity α χ Y.1 Y.2/Y.1 ≤ Q)
    {x : Plane} (hr : 0 < x.1) (hz : 0 < x.2) (hl : 2*x.2 ≤ x.1)
    (hζ : 0 < ζ) (hx : meridionalRadius x ≤ ζ/2)
    (hiG : Integrable (fun y => meridionalGreen x (φ y s)) (ringMeasure α χ n)) :
    let μ := ringMeasure α χ n
    (∫ Y, meridionalGreen x (φ Y s)/meridionalRadius x ∂μ) ≤ 16*Q*ζ^3 +
      5103*ζ^(-(1/2:ℝ))*Real.sqrt (2*Real.pi*(∫ Y, ∫ Y', meridionalGreen (φ Y s) (φ Y' s) ∂μ ∂μ)) := by
  let μ := ringMeasure α χ n
  let b := meridionalRadius x
  let S := {y | meridionalRadius (φ y s) < ζ}
  let K := fun y => halfAxialKernel (φ y s)
  let E := Real.sqrt (2*Real.pi*(∫ Y, ∫ Y', meridionalGreen (φ Y s) (φ Y' s) ∂μ ∂μ))
  have hsmall : Icc 0 s ⊆ Icc 0 B := Icc_subset_Icc_right hs.2
  have hgeom := meridionalFlow_image he hn hf hs.1 (hsmall.trans hI) (fun t ht => hplane t (hsmall ht))
  have hpos (y) (hy : y ∈ upperRing α χ n) := hgeom.2.2.mapsTo ⟨hy.1,hy.2.1⟩
  have hφ := (hf.2.1 s (hI hs)).continuous
  have hi := ring_innerBall_potential χ hp hα n hφ (fun y _ => (hf.2.1 s (hI hs)).differentiable one_ne_zero y)
    hgeom.2.1.injOn hpos (fun y _ => euler_meridional_volume he hn hf hI y hs) hQ hζ hbound hr hz hx
  have hS : MeasurableSet S := measurableSet_lt (continuous_meridionalRadius.comp hφ).measurable measurable_const
  have ht := euler_ring_tail_strain_le χ hp hα n he hn hf hI hs hplane hζ
  have hSc : Sᶜ = {y | ζ ≤ meridionalRadius (φ y s)} := by ext; simp [S]
  have hb : 0 < b := meridionalRadius_pos (fun h => hr.ne' (by simp [h]))
  have hKi : Integrable K μ := by
    simpa only [K,halfAxialKernel_eq_axialKernel,div_eq_mul_inv] using
      (transportedRing_label_kernel_integrable χ hp hα n hφ.continuousOn (fun y hy => (hpos y hy).2)).mul_const ((2:ℝ)⁻¹)
  have hcoef : 0 ≤ (3/8:ℝ)*6^5*b^2 := by positivity
  have hext : (∫ y in Sᶜ, meridionalGreen x (φ y s)/b ∂μ) ≤
      ((3/8:ℝ)*6^5*b^2)*(∫ y in Sᶜ, K y ∂μ) := by
    rw [← integral_const_mul]
    apply integral_mono_ae (hiG.div_const b).integrableOn ((hKi.const_mul _).integrableOn)
    filter_upwards [ae_restrict_mem hS.compl,ae_restrict_of_ae (μ := μ) (ringMeasure_ae_mem_upperRing α χ n)] with y hy hY
    have hz' : ζ ≤ meridionalRadius (φ y s) := by simpa [S] using hy
    have hdist := radius_le_add_distance x (φ y s)
    have hd : meridionalRadius x/5 ≤ meridionalRadius (x-φ y s) := by linarith only [hdist,hx,hz',hζ]
    have ha := green_div_radius_le hr hz (hpos y hY).1 (hpos y hY).2 hl hd
    have hn' : 0 ≤ K y := by
      have hp' : 0 < (φ y s).2 := (hpos y hY).2
      dsimp [K,halfAxialKernel]; positivity [show 0 ≤ meridionalRadius (φ y s) from norm_nonneg _]
    exact ha.trans (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (min_le_left _ _) hn').trans_eq (mul_one _)) hcoef)
  have ht' : (∫ y in Sᶜ, K y ∂μ) ≤ 7*ζ^(-(5/2:ℝ))*E := by rw [hSc]; exact ht
  have hscale : ζ^2*ζ^(-(5/2:ℝ))=ζ^(-(1/2:ℝ)) := by
    rw [← Real.rpow_natCast ζ 2,← Real.rpow_add hζ]; norm_num
  have e₀ : 0 ≤ E := Real.sqrt_nonneg _
  have hfinal : (∫ y in Sᶜ, meridionalGreen x (φ y s)/b ∂μ) ≤ 5103*ζ^(-(1/2:ℝ))*E := by
    apply (hext.trans (mul_le_mul_of_nonneg_left ht' hcoef)).trans
    rw [← hscale]
    nlinarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb.le hx 2)
      (mul_nonneg (Real.rpow_nonneg hζ.le (-(5/2:ℝ))) e₀)]
  change (∫ Y, meridionalGreen x (φ Y s)/b ∂μ) ≤ 16*Q*ζ^3 + 5103*ζ^(-(1/2:ℝ))*E
  rw [← integral_add_compl hS (hiG.div_const b)]
  exact add_le_add hi hfinal

end
end EulerBlowup
