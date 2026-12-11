import EulerBlowup.Datum
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.WithDensity

/-! The weighted measure `[-ω_{θ,0}(Y)] dR dZ` on each upper ring. -/

namespace EulerBlowup

open Filter MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- The nonnegative vorticity weight on the indexed upper ring. -/
def ringSourceDensity (α : ℝ) (χ : RingCutoff) (n : ℕ) (Y : ℝ × ℝ) : ℝ :=
  Y.1 ^ α * (χ.toFun (Y.1 / initialR α n) * χ.toFun (Y.2 / initialZ α n))

/-- Planar Lebesgue measure restricted to the upper ring and weighted by its vorticity. -/
def ringMeasure (α : ℝ) (χ : RingCutoff) (n : ℕ) : Measure (ℝ × ℝ) :=
  (volume.restrict (upperRing α χ n)).withDensity (fun Y => ENNReal.ofReal (ringSourceDensity α χ n Y))

theorem measurableSet_upperRing (α : ℝ) (χ : RingCutoff) (n : ℕ) :
    MeasurableSet (upperRing α χ n) := by
  exact (measurableSet_lt measurable_const measurable_fst).inter
    ((measurableSet_lt measurable_const measurable_snd).inter
      (((isClosed_tsupport χ.toFun).measurableSet.preimage
        (continuous_fst.div_const (initialR α n)).measurable).inter
        ((isClosed_tsupport χ.toFun).measurableSet.preimage
          (continuous_snd.div_const (initialZ α n)).measurable)))

theorem ringSourceDensity_measurable (α : ℝ) (hα : 0 ≤ α) (χ : RingCutoff) (n : ℕ) :
    Measurable (ringSourceDensity α χ n) := by
  have hR : Continuous (fun Y : ℝ × ℝ => χ.toFun (Y.1 / initialR α n)) :=
    χ.smooth.continuous.comp (continuous_fst.div_const (initialR α n))
  have hZ : Continuous (fun Y : ℝ × ℝ => χ.toFun (Y.2 / initialZ α n)) :=
    χ.smooth.continuous.comp (continuous_snd.div_const (initialZ α n))
  exact (((Real.continuous_rpow_const hα).comp continuous_fst).mul (hR.mul hZ)).measurable

theorem ringSourceDensity_nonneg {α : ℝ} {χ : RingCutoff} {n : ℕ} {Y : ℝ × ℝ}
    (hY : Y ∈ upperRing α χ n) : 0 ≤ ringSourceDensity α χ n Y :=
  mul_nonneg (Real.rpow_nonneg (show 0 < Y.1 from hY.1).le _)
    (mul_nonneg (χ.nonneg _) (χ.nonneg _))

theorem ringSourceDensity_eq_neg_initialVorticity {α : ℝ} {χ : RingCutoff} {n : ℕ}
    (hα_pos : 0 < α) (hα : α < 1 / 3) {Y : ℝ × ℝ}
    (hY : Y ∈ upperRing α χ n) :
    ringSourceDensity α χ n Y = -initialVorticity α χ Y.1 Y.2 := by
  rw [initialVorticity_on_upperRing hα_pos hα hY]
  simp [ringSourceDensity]

theorem ringMeasure_eq_withDensity_initialVorticity (α : ℝ) (χ : RingCutoff) (n : ℕ)
    (hα_pos : 0 < α) (hα : α < 1 / 3) : ringMeasure α χ n =
    (volume.restrict (upperRing α χ n)).withDensity
      (fun Y => ENNReal.ofReal (-initialVorticity α χ Y.1 Y.2)) := by
  apply withDensity_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_upperRing α χ n)] with Y hY
  rw [ringSourceDensity_eq_neg_initialVorticity hα_pos hα hY]

theorem ringMeasure_ae_mem_upperRing (α : ℝ) (χ : RingCutoff) (n : ℕ) :
    ∀ᵐ Y ∂ringMeasure α χ n, Y ∈ upperRing α χ n :=
  (withDensity_absolutelyContinuous _ _) (ae_restrict_mem (measurableSet_upperRing α χ n))

theorem ringMeasure_apply (α : ℝ) (χ : RingCutoff) (n : ℕ) {s : Set (ℝ × ℝ)}
    (hs : MeasurableSet s) : ringMeasure α χ n s =
      ∫⁻ Y in s ∩ upperRing α χ n, ENNReal.ofReal (ringSourceDensity α χ n Y) ∂volume := by
  rw [ringMeasure, withDensity_apply _ hs, Measure.restrict_restrict hs]

theorem ringMeasure_univ (α : ℝ) (χ : RingCutoff) (n : ℕ) : ringMeasure α χ n univ =
    ∫⁻ Y in upperRing α χ n, ENNReal.ofReal (ringSourceDensity α χ n Y) ∂volume := by
  rw [ringMeasure_apply α χ n MeasurableSet.univ, univ_inter]

private theorem volume_closedRectangle {a b c d : ℝ} (hab : a ≤ b) :
    (volume : Measure (ℝ × ℝ)) (Icc a b ×ˢ Icc c d) = ENNReal.ofReal ((b - a) * (d - c)) := by
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
    ENNReal.ofReal_mul (sub_nonneg.mpr hab)]

private theorem ringMeasure_univ_le_ofReal (α : ℝ) (χ : RingCutoff) (n : ℕ)
    (hα_pos : 0 < α) (hα : α < 1 / 3) : ringMeasure α χ n univ ≤
      ENNReal.ofReal (2 * initialR α n ^ (1 + α) * initialZ α n) := by
  set R := initialR α n
  set Z := initialZ α n
  have hR : 0 < R := initialR_pos α hα_pos hα n
  have hZ : 0 < Z := initialZ_pos α n
  let box := Icc R (2 * R) ×ˢ Icc Z (2 * Z)
  have hbox : ∀ Y ∈ upperRing α χ n, Y ∈ box := by
    intro Y hY
    have hr := χ.tsupport_subset hY.2.2.1
    have hz := upperRing_axial_bounds hY
    have hrlo := (lt_div_iff₀ hR).mp hr.1
    exact ⟨⟨by simpa using hrlo.le, (div_lt_iff₀ hR).mp hr.2 |>.le⟩, hz.1.le, hz.2.le⟩
  have hvolume : (volume : Measure (ℝ × ℝ)) box = ENNReal.ofReal (R * Z) := by
    change (volume : Measure (ℝ × ℝ)) (Icc R (2 * R) ×ˢ Icc Z (2 * Z)) = _
    rw [volume_closedRectangle (show R ≤ 2 * R by linarith only [hR])]
    congr 1
    ring
  have hpow : (2 * R) ^ α ≤ 2 * R ^ α := by
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hR.le]
    have h2 : (2 : ℝ) ^ α ≤ 2 := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
        (show α ≤ 1 by linarith only [hα])
    exact mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hR.le _)
  have hdensity : ∀ Y ∈ upperRing α χ n, ringSourceDensity α χ n Y ≤ 2 * R ^ α := by
    intro Y hY
    have hχ : χ.toFun (Y.1 / initialR α n) * χ.toFun (Y.2 / initialZ α n) ≤ 1 :=
      mul_le_one₀ (χ.le_one _) (χ.nonneg _) (χ.le_one _)
    have hy : 0 < Y.1 := hY.1
    calc
      ringSourceDensity α χ n Y ≤ Y.1 ^ α := mul_le_of_le_one_right (Real.rpow_nonneg hy.le _) hχ
      _ ≤ (2 * R) ^ α := Real.rpow_le_rpow hy.le (hbox Y hY).1.2 hα_pos.le
      _ ≤ 2 * R ^ α := hpow
  rw [ringMeasure_univ]
  calc
    (∫⁻ Y in upperRing α χ n, ENNReal.ofReal (ringSourceDensity α χ n Y) ∂volume) ≤
        ∫⁻ _ in upperRing α χ n, ENNReal.ofReal (2 * R ^ α) ∂volume :=
      setLIntegral_mono' (measurableSet_upperRing α χ n) fun Y hY => ENNReal.ofReal_le_ofReal (hdensity Y hY)
    _ ≤ ∫⁻ _ in box, ENNReal.ofReal (2 * R ^ α) ∂volume := lintegral_mono_set hbox
    _ = ENNReal.ofReal (2 * R ^ (1 + α) * Z) := by
      rw [setLIntegral_const, hvolume, ← ENNReal.ofReal_mul (by positivity), add_comm 1 α,
        Real.rpow_add_one hR.ne']
      congr 1
      ring

theorem ringMeasure_isFiniteMeasure (α : ℝ) (χ : RingCutoff) (n : ℕ)
    (hα_pos : 0 < α) (hα : α < 1 / 3) : IsFiniteMeasure (ringMeasure α χ n) :=
  ⟨(ringMeasure_univ_le_ofReal α χ n hα_pos hα).trans_lt ENNReal.ofReal_lt_top⟩

theorem ringMeasure_mass_upper (α : ℝ) (χ : RingCutoff) (n : ℕ)
    (hα_pos : 0 < α) (hα : α < 1 / 3) :
    (ringMeasure α χ n).real univ ≤ 2 * initialR α n ^ (1 + α) * initialZ α n := by
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (ringMeasure_univ_le_ofReal α χ n hα_pos hα)
  have hR := initialR_pos α hα_pos hα n
  have hZ := initialZ_pos α n
  simpa [Measure.real, ENNReal.toReal_ofReal (by positivity :
    0 ≤ 2 * initialR α n ^ (1 + α) * initialZ α n)] using h

/-- The full plateau rectangle yields a mass lower bound with denominator four. -/
theorem ringMeasure_mass_lower_quarter (α : ℝ) (χ : RingCutoff) (n : ℕ)
    (hα_pos : 0 < α) (hα : α < 1 / 3) :
    initialR α n ^ (1 + α) * initialZ α n / 4 ≤ (ringMeasure α χ n).real univ := by
  set R := initialR α n
  set Z := initialZ α n
  have hR : 0 < R := initialR_pos α hα_pos hα n
  have hZ : 0 < Z := initialZ_pos α n
  let core := Icc ((5 / 4) * R) ((7 / 4) * R) ×ˢ Icc ((5 / 4) * Z) ((7 / 4) * Z)
  have hcore : MeasurableSet core := measurableSet_Icc.prod measurableSet_Icc
  have hvolume : (volume : Measure (ℝ × ℝ)) core = ENNReal.ofReal (R / 2 * (Z / 2)) := by
    change (volume : Measure (ℝ × ℝ)) (Icc ((5 / 4) * R) ((7 / 4) * R) ×ˢ
      Icc ((5 / 4) * Z) ((7 / 4) * Z)) = _
    rw [volume_closedRectangle (show (5 / 4) * R ≤ (7 / 4) * R by linarith only [hR])]
    congr 1
    ring
  have hlabel (Y : ℝ × ℝ) (hY : Y ∈ core) :
      Y ∈ upperRing α χ n ∧ R ^ α ≤ ringSourceDensity α χ n Y := by
    have hr : Y.1 ∈ Icc ((5 / 4) * R) ((7 / 4) * R) := hY.1
    have hz : Y.2 ∈ Icc ((5 / 4) * Z) ((7 / 4) * Z) := hY.2
    have hr_one := χ.eq_one_on_core
      ⟨(le_div_iff₀ hR).mpr hr.1, (div_le_iff₀ hR).mpr hr.2⟩
    have hz_one := χ.eq_one_on_core
      ⟨(le_div_iff₀ hZ).mpr hz.1, (div_le_iff₀ hZ).mpr hz.2⟩
    have hr_ne : χ.toFun (Y.1 / R) ≠ 0 := by simp [hr_one]
    have hz_ne : χ.toFun (Y.2 / Z) ≠ 0 := by simp [hz_one]
    refine ⟨⟨by linarith only [hR, hr.1], by linarith only [hZ, hz.1],
      subset_tsupport _ hr_ne, subset_tsupport _ hz_ne⟩, ?_⟩
    have hpow := Real.rpow_le_rpow hR.le (show R ≤ Y.1 by linarith only [hR, hr.1]) hα_pos.le
    change R ^ α ≤ Y.1 ^ α * (χ.toFun (Y.1 / R) * χ.toFun (Y.2 / Z))
    simpa only [hr_one, hz_one, mul_one] using hpow
  have hle : ENNReal.ofReal (R ^ (1 + α) * Z / 4) ≤ ringMeasure α χ n univ := by
    rw [ringMeasure_univ]
    calc
      ENNReal.ofReal (R ^ (1 + α) * Z / 4) =
          ∫⁻ _ in core, ENNReal.ofReal (R ^ α) ∂volume := by
        rw [setLIntegral_const, hvolume, ← ENNReal.ofReal_mul (by positivity), add_comm 1 α,
          Real.rpow_add_one hR.ne']
        congr 1
        ring
      _ ≤ ∫⁻ Y in core, ENNReal.ofReal (ringSourceDensity α χ n Y) ∂volume :=
        setLIntegral_mono' hcore fun Y hY => ENNReal.ofReal_le_ofReal (hlabel Y hY).2
      _ ≤ ∫⁻ Y in upperRing α χ n, ENNReal.ofReal (ringSourceDensity α χ n Y) ∂volume :=
        lintegral_mono_set fun Y hY => (hlabel Y hY).1
  letI := ringMeasure_isFiniteMeasure α χ n hα_pos hα
  have h := ENNReal.toReal_mono (measure_ne_top _ _) hle
  simpa [Measure.real, ENNReal.toReal_ofReal (by positivity : 0 ≤ R ^ (1 + α) * Z / 4)] using h

theorem ringMeasure_mass_lower (α : ℝ) (χ : RingCutoff) (n : ℕ)
    (hα_pos : 0 < α) (hα : α < 1 / 3) :
    initialR α n ^ (1 + α) * initialZ α n / 16 ≤ (ringMeasure α χ n).real univ := by
  have hR := initialR_pos α hα_pos hα n
  have hZ := initialZ_pos α n
  have h : 0 ≤ initialR α n ^ (1 + α) * initialZ α n := by positivity
  exact (by linarith only [h] : _ ≤ initialR α n ^ (1 + α) * initialZ α n / 4).trans
    (ringMeasure_mass_lower_quarter α χ n hα_pos hα)

end

end EulerBlowup
