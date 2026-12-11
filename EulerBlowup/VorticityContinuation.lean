import EulerBlowup.VelocitySeries

/-! Identification of the physical vorticity norm in the Lagrangian continuation criterion. -/
namespace EulerBlowup
open Set MeasureTheory Filter
open scoped ENNReal
noncomputable section
local notation "Plane" => ℝ × ℝ
local notation "Upper" => SProd.sprod (Ioi (0:ℝ)) (Ioi (0:ℝ))

/-- At a fixed classical time, transport and odd reflection identify the
essential supremum in three-space with the supremum over all positive labels. -/
theorem eLpNorm_vorticity_eq_lagrangian {α : ℝ} (χ : RingCutoff) {q : ℝ → ℝ → ℝ}
    {φ : Plane → ℝ → Plane} (s : ℝ) (hc : Continuous (azimuthalVorticity q))
    (ho : ∀ r z, q r (-z) = -q r z) (hb : BijOn (φ · s) Upper Upper)
    (ht : ∀ Y ∈ Upper, q (φ Y s).1 (φ Y s).2 = (φ Y s).1/Y.1 * initialVorticity α χ Y.1 Y.2) :
    eLpNorm (azimuthalVorticity q) ⊤ volume = lagrangianBKMIntegrand α χ φ s := by
  let ω := azimuthalVorticity q
  let m := fun y : Plane => (φ y s).1/y.1 * |initialVorticity α χ y.1 y.2|
  have hlabel (y : Plane) (hy : y ∈ Upper) : |q (φ y s).1 (φ y s).2| = m y := by
    rw [ht y hy,abs_mul,abs_of_nonneg (div_nonneg (hb.mapsTo hy).1.le hy.1.le)]
  rw [eLpNorm_exponent_top]
  apply le_antisymm
  · apply eLpNormEssSup_le_of_ae_enorm_bound
    apply Eventually.of_forall
    intro x
    rw [← ofReal_norm,azimuthalVorticity_norm_reflected ho]
    by_cases hr : 0 < cylindricalRadius x
    · rw [if_pos hr]
      by_cases hz : x 2 = 0
      · have hzero := ho (cylindricalRadius x) 0
        simp only [neg_zero] at hzero
        rw [hz,abs_zero,show q (cylindricalRadius x) 0 = 0 by linarith,abs_zero,ENNReal.ofReal_zero]
        exact zero_le _
      · obtain ⟨y,hy,he⟩ := hb.surjOn (show (cylindricalRadius x,|x 2|) ∈ Upper from ⟨hr,abs_pos.mpr hz⟩)
        have he' : φ y s = (cylindricalRadius x,|x 2|) := he
        have hh := hlabel y hy
        rw [he'] at hh
        rw [hh]
        exact le_iSup (fun Y : {Y : Plane // 0 < Y.1 ∧ 0 < Y.2} => ENNReal.ofReal (m Y)) ⟨y,hy⟩
    · simp [hr]
  · have hclosed : IsClosed {x : Space | ENNReal.ofReal ‖ω x‖ ≤ eLpNormEssSup ω volume} :=
      isClosed_le (ENNReal.continuous_ofReal.comp hc.norm) continuous_const
    have hall := hclosed.closure_subset
    have hae : ∀ᵐ x ∂(volume : Measure Space), ENNReal.ofReal ‖ω x‖ ≤ eLpNormEssSup ω volume := by
      simpa using enorm_ae_le_eLpNormEssSup ω volume
    rw [((volume : Measure Space).dense_of_ae hae).closure_eq] at hall
    apply iSup_le
    intro Y
    have hY : Y.val ∈ Upper := Y.2
    let x := meridionalEmbedding (φ Y s)
    have hpos : 0 < (φ Y s).1 ∧ 0 < (φ Y s).2 := hb.mapsTo hY
    have hrad : cylindricalRadius x = (φ Y s).1 := by
      simp [x,cylindricalRadius,meridionalEmbedding_coords,Real.sqrt_sq hpos.1.le]
    have hnorm : ‖ω x‖ = m Y := by
      rw [show ‖ω x‖ = _ from azimuthalVorticity_norm_reflected ho x,hrad,if_pos hpos.1,
        show x 2 = (φ Y s).2 by simp [x,meridionalEmbedding_coords],abs_of_pos hpos.2,hlabel Y hY]
    exact (show ENNReal.ofReal (m Y) ≤ eLpNormEssSup ω volume by
      rw [← hnorm]; exact hall (mem_univ x))

end
end EulerBlowup
