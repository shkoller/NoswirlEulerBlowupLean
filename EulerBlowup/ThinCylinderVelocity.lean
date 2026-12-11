import EulerBlowup.CylindricalIntegral
import EulerBlowup.SupportVolume
import EulerBlowup.VelocitySeries
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! The Biot–Savart velocity of vorticity in a cylinder of arbitrary height. -/
namespace EulerBlowup
open Set MeasureTheory Real Metric Filter
noncomputable section

private def heightTail (ρ z₀ z : ℝ) :=
  (Ioi ρ).indicator (fun u : ℝ => u ^ (-2 : ℝ)) (z-z₀) +
    (Ioi ρ).indicator (fun u : ℝ => u ^ (-2 : ℝ)) (z₀-z)

private theorem heightTail_integral {ρ : ℝ} (hρ : 0 < ρ) (z₀ : ℝ) :
    Integrable (heightTail ρ z₀) ∧ (∫ z, heightTail ρ z₀ z) = 2/ρ := by
  let f := (Ioi ρ).indicator (fun u : ℝ => u ^ (-2 : ℝ))
  have hf : Integrable f :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2:ℝ) < -1) hρ).integrable_indicator measurableSet_Ioi
  have h₁ := hf.comp_sub_right z₀
  have h₂ := (integrable_comp_sub_left (μ := volume) f z₀).mpr hf
  refine ⟨h₁.add h₂, ?_⟩
  change (∫ z : ℝ, f (z-z₀) + f (z₀-z)) = _
  rw [integral_add h₁ h₂, integral_sub_right_eq_self, integral_sub_left_eq_self]
  dsimp only [f]
  rw [integral_indicator measurableSet_Ioi, integral_Ioi_rpow_of_lt (by norm_num) hρ]
  norm_num [Real.rpow_neg_one, div_eq_mul_inv]
  ring

private theorem heightTail_eq {ρ z₀ z : ℝ} (hρ : 0 < ρ) (h : ρ < |z-z₀|) :
    heightTail ρ z₀ z = ((z₀-z)^2)⁻¹ := by
  rcases lt_or_ge z₀ z with hz | hz
  · have hpos : 0 < z-z₀ := sub_pos.mpr hz
    rw [abs_of_pos hpos] at h
    have hn : z₀-z ∉ Ioi ρ := by change ¬ρ<z₀-z; linarith
    simp only [heightTail, indicator_of_mem (show z-z₀∈Ioi ρ from h), indicator_of_notMem hn,
      add_zero, Real.rpow_neg hpos.le, Real.rpow_two]
    ring_nf
  · rw [abs_of_nonpos (sub_nonpos.mpr hz)] at h
    have hpos : ρ < z₀-z := by linarith
    have hn : z-z₀ ∉ Ioi ρ := by change ¬ρ<z-z₀; linarith
    simp only [heightTail, indicator_of_notMem hn, indicator_of_mem (show z₀-z∈Ioi ρ from hpos),
      zero_add, Real.rpow_neg (hρ.trans hpos).le, Real.rpow_two]

private theorem heightTail_nonneg {ρ : ℝ} (hρ : 0<ρ) (z₀ z : ℝ) : 0 ≤ heightTail ρ z₀ z :=
  add_nonneg (indicator_nonneg (fun _ hu => rpow_nonneg (hρ.trans hu).le _) _)
    (indicator_nonneg (fun _ hu => rpow_nonneg (hρ.trans hu).le _) _)

/-- For a source in the cylinder r ≤ ρ the bound applies at every observation
point. The near slab gives 3Mρ/2 and the two complementary half-spaces give Mρ/2. -/
theorem biotSavart_restrict_cylinder {ω : Space → Space} (hc : Continuous ω)
    (hs : HasCompactSupport ω) {S : Set Space} (hm : MeasurableSet S) (hfin : volume S ≠ ⊤)
    {ρ M : ℝ} (hρ : 0<ρ) (hM : 0≤M)
    (hr : ∀ y∈S, cylindricalRadius y ≤ ρ) (hamp : ∀ y∈S, ‖ω y‖ ≤ M) (x : Space) :
    ‖(4*π)⁻¹ • ∫ y in S, biotIntegrand ω x y‖ ≤ 2*ρ*M := by
  classical
  let B := closedBall (x 2) ρ
  let A := {y∈S | y 2∈B}
  have hmA : MeasurableSet A := hm.inter (measurableSet_closedBall.preimage (PiLp.continuous_apply 2 _ (2 : Fin 3)).measurable)
  have hAS : A ⊆ S := fun _ hy => hy.1
  have hfinA : volume A ≠ ⊤ := (measure_mono hAS).trans_lt (lt_top_iff_ne_top.mpr hfin) |>.ne
  let f := B.indicator (fun _ : ℝ => (1:ℝ))
  have hf : Integrable f := (integrableOn_const (isCompact_closedBall _ _).measure_ne_top).integrable_indicator measurableSet_closedBall
  obtain ⟨hi,he⟩ := integral_cylinder_height hρ.le hf
  have hbound : volume.real A ≤ (2*ρ)*(ρ^2*π) := by
    have hiA : Integrable (A.indicator (fun _ => (1:ℝ))) :=
      (integrableOn_const hfinA).integrable_indicator hmA
    have H := integral_mono hiA hi (fun y => show A.indicator (fun _ => (1:ℝ)) y ≤
        (if cylindricalRadius y ≤ ρ then f (y 2) else 0) from by
      by_cases hy : y∈A
      · simp [indicator_of_mem hy,hr y hy.1,f,indicator_of_mem hy.2]
      · simp only [indicator_of_notMem hy]; split <;> simp [f,Set.indicator,apply_ite])
    rw [integral_indicator_const _ hmA,smul_eq_mul,mul_one,he] at H
    simpa [f,integral_indicator_const _ measurableSet_closedBall,B,Real.volume_real_closedBall hρ.le] using H
  have hnear := biotSavart_restrict_volume hc hs hmA hfinA hM (fun y hy => hamp y hy.1)
    (show 0 < 3*ρ/2 by positivity) (hbound.trans (show (2*ρ)*(ρ^2*π) ≤ 2*(3*ρ/2)^3 by
      nlinarith only [mul_nonneg (pow_nonneg hρ.le 3) (show 0 ≤ 27/8-π by linarith [Real.pi_lt_d4])])) x
  let K := fun y : Space => if cylindricalRadius y ≤ ρ then heightTail ρ (x 2) (y 2) else 0
  obtain ⟨hit,het⟩ := heightTail_integral hρ (x 2)
  obtain ⟨hiK,heK⟩ := integral_cylinder_height hρ.le hit
  have hK (y : Space) : 0 ≤ K y := by
    dsimp only [K]
    split
    · exact heightTail_nonneg hρ _ _
    · exact le_rfl
  have hd := hm.diff hmA
  have hfar : ‖∫ y in S \ A, biotIntegrand ω x y‖ ≤ M*(2/ρ)*(ρ^2*π) := by
    have hmaj (y : Space) (hy : y∈S \ A) : ‖biotIntegrand ω x y‖ ≤ M*K y := by
      have hyB : y 2∉B := fun hyB => hy.2 ⟨hy.1,hyB⟩
      have hz : ρ < |y 2-x 2| := lt_of_not_ge (by simpa [B,mem_closedBall,Real.dist_eq] using hyB)
      have hn : |x 2-y 2| ≤ ‖x-y‖ := PiLp.norm_apply_le (x-y) 2
      have hpos : 0 < |x 2-y 2| := by rw [abs_sub_comm]; exact hρ.trans hz
      have H := inv_anti₀ (sq_pos_of_pos hpos) (pow_le_pow_left₀ hpos.le hn 2)
      rw [sq_abs] at H
      exact (biotIntegrand_norm_le ..).trans (by
        dsimp only [K]; rw [if_pos (hr y hy.1),heightTail_eq hρ hz,mul_comm M]
        exact mul_le_mul H (hamp y hy.1) (norm_nonneg _) (by positivity))
    have H := (norm_integral_le_integral_norm (μ := volume.restrict (S \ A)) _).trans
      (integral_mono_ae (biotIntegrand_integrable hc hs x).integrableOn.norm (hiK.const_mul M).integrableOn
        ((ae_restrict_mem hd).mono hmaj))
    have H' := H.trans (setIntegral_le_integral (hiK.const_mul M) (ae_of_all _ (fun y => mul_nonneg hM (hK y))))
    simpa only [integral_const_mul,heK,het,mul_assoc] using H'
  have hsplit := setIntegral_union (disjoint_sdiff_right) hd
    ((biotIntegrand_integrable hc hs x).integrableOn (s := A))
    ((biotIntegrand_integrable hc hs x).integrableOn (s := S \ A))
  rw [union_diff_cancel hAS] at hsplit
  rw [hsplit,smul_add]
  apply (norm_add_le _ _).trans
  have hfar' : ‖∫ y in S \ A, biotIntegrand ω x y‖ / (4*π) ≤ M*ρ/2 := by
    apply (div_le_iff₀ (by positivity : 0<4*π)).mpr
    exact hfar.trans_eq (by field_simp; ring)
  have hfarScaled : ‖(4*π)⁻¹ • ∫ y in S \ A, biotIntegrand ω x y‖ ≤ M*ρ/2 := by
    rwa [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),←div_eq_inv_mul]
  linarith only [hnear,hfarScaled]

/-- The cylinder estimate with the transported vorticity amplitude on the
upper label set. Reflection gives the same amplitude in the lower half-space. -/
theorem transportedRingVelocity_cylinder {α : ℝ} (χ : RingCutoff) (hp : 0<α) (hα : α<1/3)
    {φ : ℝ × ℝ → ℝ × ℝ} {q : ℝ → ℝ → ℝ} (n : ℕ)
    (hφ : ContinuousOn φ (upperRing α χ n))
    (hc : Continuous (azimuthalVorticity q)) (hs : HasCompactSupport (azimuthalVorticity q))
    (ho : ∀ r z, q r (-z) = -q r z)
    (hpos : ∀ Y∈upperRing α χ n, 0 < (φ Y).1 ∧ 0 < (φ Y).2)
    (ht : ∀ Y∈upperRing α χ n, q (φ Y).1 (φ Y).2 = (φ Y).1/Y.1 * initialVorticity α χ Y.1 Y.2)
    {ρ : ℝ} (hρ : 0<ρ) (hr : ∀ Y∈upperRing α χ n, (φ Y).1 ≤ ρ) (x : Space) :
    ‖transportedRingVelocity α χ φ q n x‖ ≤
      2*ρ*sSup ((fun Y : ℝ × ℝ => (φ Y).1/Y.1 * (-initialVorticity α χ Y.1 Y.2)) '' upperRing α χ n) := by
  let A := upperRing α χ n
  let S := reflectedCylindricalRing (φ '' A)
  let f := fun Y : ℝ × ℝ => (φ Y).1/Y.1 * (-initialVorticity α χ Y.1 Y.2)
  have hS := isCompact_reflectedCylindricalRing ((isCompact_upperRing χ n hp hα).image_of_continuousOn hφ)
  have hnon (Y : ℝ × ℝ) (hY : Y∈A) : 0 ≤ -initialVorticity α χ Y.1 Y.2 := by
    rw [← ringSourceDensity_eq_neg_initialVorticity hp hα hY]
    exact ringSourceDensity_nonneg hY
  have he (y : Space) (Y : ℝ × ℝ) (hY : Y∈A) (h : φ Y = (cylindricalRadius y,|y 2|)) :
      ‖azimuthalVorticity q y‖ = f Y := by
    have hazard := hpos Y hY
    have ht' := ht Y hY
    rw [azimuthalVorticity_norm_reflected ho,←show (φ Y).1 = cylindricalRadius y from congrArg Prod.fst h,
      ←show (φ Y).2 = |y 2| from congrArg Prod.snd h, if_pos hazard.1, ht',abs_mul,
      abs_of_pos (div_pos hazard.1 hY.1),abs_of_nonpos (neg_nonneg.mp (hnon Y hY))]
  have hbound : BddAbove (f '' A) := by
    refine ⟨initialR α n^(α-1)*ρ, ?_⟩
    rintro _ ⟨Y,hY,rfl⟩
    let y := meridionalEmbedding (φ Y)
    have H : φ Y = (cylindricalRadius y,|y 2|) := by
      ext <;> simp [y,cylindricalRadius,meridionalEmbedding_coords,Real.sqrt_sq (hpos Y hY).1.le,abs_of_pos (hpos Y hY).2]
    rw [← he y Y hY H]
    exact (transportedVorticity_norm_on_ring χ hp hα n ho hpos ht ⟨Y,hY,H⟩).trans
      (mul_le_mul_of_nonneg_left ((show cylindricalRadius y = (φ Y).1 from (congrArg Prod.fst H).symm).le.trans (hr Y hY))
        (rpow_nonneg (initialR_pos α hp hα n).le _))
  have hal (y : Space) (hy : y∈S) : ‖azimuthalVorticity q y‖ ≤ sSup (f '' A) := by
    obtain ⟨Y,hY,H⟩ := hy
    rw [he y Y hY H]
    exact le_csSup hbound (mem_image_of_mem f hY)
  have hM := Real.sSup_nonneg (s := f '' A) (by
    rintro _ ⟨Y,hY,rfl⟩
    exact mul_nonneg (div_nonneg (hpos Y hY).1.le hY.1.le) (hnon Y hY))
  apply biotSavart_restrict_cylinder hc hs hS.measurableSet hS.measure_ne_top hρ hM _ hal
  rintro y ⟨Y,hY,heq⟩
  exact (congrArg Prod.fst heq).symm.le.trans (hr Y hY)

/-- The transported specific vorticity bound gives the quadratic bound in ρ
used before the first radial threshold. -/
theorem transportedRingVelocity_cylinder_quadratic {α : ℝ} (χ : RingCutoff) (hp : 0<α) (hα : α<1/3)
    {φ : ℝ × ℝ → ℝ × ℝ} {q : ℝ → ℝ → ℝ} (n : ℕ)
    (hφ : ContinuousOn φ (upperRing α χ n))
    (hc : Continuous (azimuthalVorticity q)) (hs : HasCompactSupport (azimuthalVorticity q))
    (ho : ∀ r z, q r (-z) = -q r z)
    (hpos : ∀ Y∈upperRing α χ n, 0 < (φ Y).1 ∧ 0 < (φ Y).2)
    (ht : ∀ Y∈upperRing α χ n, q (φ Y).1 (φ Y).2 = (φ Y).1/Y.1 * initialVorticity α χ Y.1 Y.2)
    {ρ : ℝ} (hρ : 0<ρ) (hr : ∀ Y∈upperRing α χ n, (φ Y).1 ≤ ρ) (x : Space) :
    ‖transportedRingVelocity α χ φ q n x‖ ≤ 2*ρ^2*initialR α n^(α-1) := by
  have hS := isCompact_reflectedCylindricalRing ((isCompact_upperRing χ n hp hα).image_of_continuousOn hφ)
  have hR := rpow_nonneg (initialR_pos α hp hα n).le (α-1)
  have hrad (y : Space) (hy : y ∈ reflectedCylindricalRing (φ '' upperRing α χ n)) : cylindricalRadius y ≤ ρ := by
    obtain ⟨Y,hY,he⟩ := hy
    exact (congrArg Prod.fst he).symm.le.trans (hr Y hY)
  have ha (y : Space) (hy : y ∈ reflectedCylindricalRing (φ '' upperRing α χ n)) :=
    (transportedVorticity_norm_on_ring χ hp hα n ho hpos ht hy).trans (mul_le_mul_of_nonneg_left (hrad y hy) hR)
  exact (biotSavart_restrict_cylinder hc hs hS.measurableSet hS.measure_ne_top hρ (mul_nonneg hR hρ.le) hrad ha x).trans_eq (by ring)

end
end EulerBlowup
