import EulerBlowup.Lifetime
import EulerBlowup.RingMeasure

/-! Section 6, Step 6a. The good-label mass follows from the averaged
axial-flow bound, the angular estimate and the radial volume estimate. -/

namespace EulerBlowup
open MeasureTheory Set
open scoped Interval

/-- Integrate the transported vorticity upper bound over the part of the
current cylinder with small radius and bounded height. The powers of the
ring clock cancel exactly. -/
theorem narrow_cylinder_integral {α R Z J : ℝ} (hR : 0 < R) (hJ : 0 < J) :
    R^(α-1) * (∫ _z in 0..(24*Z*J^2), ∫ r in 0..(R/(32*J)), r) =
      3/256 * R^(1+α)*Z := by
  have hprim (a : ℝ) : (∫ r in 0..a, r) = a^2/2 := by
    have hd (r : ℝ) : HasDerivAt (fun x : ℝ => x^2/2) r r := by
      convert ((hasDerivAt_id r).pow 2).div_const 2 using 1
      simp
    have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a := 0) (b := a) (fun x _ => hd x) (continuous_id.intervalIntegrable ..)
    simpa using hi
  simp only [hprim, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  rw [Real.rpow_sub_one hR.ne', add_comm (1:ℝ) α, Real.rpow_add_one hR.ne']
  field_simp
  ring

theorem activeLabels_measurable {Y : Type*} [MeasurableSpace Y] {φ : Y → ℝ → ℝ × ℝ}
    {s : ℝ} (hφ : Measurable (φ · s)) (R Z J : ℝ) : MeasurableSet (activeLabels φ s R Z J) := by
  have hr := measurable_fst.comp hφ
  have hz := measurable_snd.comp hφ
  exact (measurableSet_lt measurable_const hz).inter ((measurableSet_le measurable_const hr).inter
    ((measurableSet_le hr (measurable_const.mul hz)).inter (measurableSet_le hz measurable_const)))

theorem activeLabels_mass_of_flow_estimates {α : ℝ} (hα₀ : 0 < α) (hα : α < 1/3)
    (χ : RingCutoff) (n : ℕ) (φ : ℝ × ℝ → ℝ → ℝ × ℝ) (s J : ℝ) (hJ : 0 < J)
    (hz : ∀ᵐ y ∂ringMeasure α χ n, 0 ≤ (φ y s).2)
    (hint : Integrable (fun y => (φ y s).2) (ringMeasure α χ n))
    (haxial : (∫ y, (φ y s).2 ∂ringMeasure α χ n) ≤
      6 * initialZ α n * J^2 * (ringMeasure α χ n).real univ)
    (hangle : (ringMeasure α χ n).real {y | 4*(φ y s).2 < (φ y s).1} ≤
      (ringMeasure α χ n).real univ / 4)
    (hvolume : (ringMeasure α χ n).real
      {y | (φ y s).2 ≤ 24*initialZ α n*J^2 ∧ (φ y s).1 < initialR α n/(32*J)} ≤
      3/256 * initialR α n ^ (1+α) * initialZ α n) :
    let μ := ringMeasure α χ n
    let good := activeLabels φ s (initialR α n) (initialZ α n) J
    5/16 * μ.real univ ≤ μ.real good ∧ initialR α n ^ (1+α) * initialZ α n / 64 ≤ μ.real good := by
  let μ := ringMeasure α χ n
  letI : IsFiniteMeasure μ := ringMeasure_isFiniteMeasure α χ n hα₀ hα
  let R := initialR α n
  let Z := initialZ α n
  let good := activeLabels φ s R Z J
  let high := {y | 24*Z*J^2 ≤ (φ y s).2}
  let wide := {y | 4*(φ y s).2 < (φ y s).1}
  let thin := {y | (φ y s).2 ≤ 24*Z*J^2 ∧ (φ y s).1 < R/(32*J)}
  have hZ : 0 < Z := initialZ_pos α n
  have hR : 0 < R := initialR_pos α hα₀ hα n
  have hscale : 0 < 24*Z*J^2 := by positivity
  have hmarkov := mul_meas_ge_le_integral_of_nonneg hz hint (24*Z*J^2)
  have hhigh : μ.real high ≤ μ.real univ / 4 := by
    apply le_of_mul_le_mul_left (a := 24*Z*J^2) _ hscale
    calc
      _ ≤ _ := hmarkov
      _ ≤ _ := haxial
      _ = 24*Z*J^2*(μ.real univ/4) := by ring
  have hcover : (univ : Set (ℝ × ℝ)) ⊆ (good ∪ high) ∪ (wide ∪ thin) := by
    intro y _
    by_cases hh : 24*Z*J^2 ≤ (φ y s).2
    · exact Or.inl (Or.inr hh)
    by_cases hw : 4*(φ y s).2 < (φ y s).1
    · exact Or.inr (Or.inl hw)
    by_cases hr : (φ y s).1 < R/(32*J)
    · exact Or.inr (Or.inr ⟨(lt_of_not_ge hh).le,hr⟩)
    have hrp : 0 < R/(32*J) := by positivity
    exact Or.inl (Or.inl ⟨by linarith, le_of_not_gt hr, le_of_not_gt hw, (lt_of_not_ge hh).le⟩)
  have htotal : μ.real univ ≤ μ.real good + μ.real high + (μ.real wide + μ.real thin) :=
    (measureReal_mono (μ := μ) hcover).trans ((measureReal_union_le _ _).trans
      (add_le_add (measureReal_union_le _ _) (measureReal_union_le _ _)))
  have hl : R^(1+α)*Z/16 ≤ μ.real univ := ringMeasure_mass_lower α χ n hα₀ hα
  change μ.real wide ≤ μ.real univ / 4 at hangle
  change μ.real thin ≤ 3/256 * R^(1+α)*Z at hvolume
  have hn : 0 ≤ μ.real univ := measureReal_nonneg
  change 5/16 * μ.real univ ≤ μ.real good ∧ R^(1+α)*Z/64 ≤ μ.real good
  constructor <;> linarith only [hl,hangle,hvolume,hhigh,htotal,hn]

/-- Construct the geometric input used in the clock theorem from the three
estimates proved earlier in Step 6a. All three apply at the same time. -/
theorem LabelEstimates.of_flow_estimates {α : ℝ} (hα₀ : 0 < α) (hα : α < 1/3)
    (χ : RingCutoff) (φ : ℝ × ℝ → ℝ → ℝ × ℝ) (T : WithTop ℝ) (τ : ℕ → WithTop ℝ)
    (hu : ∀ n (s : ℝ), 0 ≤ s → (s : WithTop ℝ) < T →
      ∀ᵐ y ∂ringMeasure α χ n, 0 ≤ (φ y s).2)
    (hi : ∀ n (s : ℝ), 0 ≤ s → (s : WithTop ℝ) < T →
      Integrable (fun y => axialKernel (φ y s).1 (φ y s).2) (ringMeasure α χ n))
    (hc : ∀ n (b : ℝ), (b : WithTop ℝ) < T →
      ContinuousOn (labelStrain (ringMeasure α χ) φ n) (Ico 0 b))
    (hφ : ∀ s : ℝ, 0 ≤ s → (s : WithTop ℝ) < T → Measurable (φ · s))
    (hb : ∀ n (s : ℝ), 0 ≤ s → (s : WithTop ℝ) < T →
      stageLeft τ n < (s : WithTop ℝ) → (s : WithTop ℝ) < τ n →
      let μ := ringMeasure α χ n
      let J := ringClock (labelStrain (ringMeasure α χ) φ) n s
      let R := initialR α n
      let Z := initialZ α n
      Integrable (fun y => (φ y s).2) μ ∧
      (∫ y, (φ y s).2 ∂μ) ≤ 6*Z*J^2*μ.real univ ∧
      μ.real {y | 4*(φ y s).2 < (φ y s).1} ≤ μ.real univ/4 ∧
      μ.real {y | (φ y s).2 ≤ 24*Z*J^2 ∧ (φ y s).1 < R/(32*J)} ≤
        R^(α-1) * (∫ _z in 0..(24*Z*J^2), ∫ r in 0..(R/(32*J)), r)) :
    LabelEstimates α T τ (ringMeasure α χ) φ where
  upper := hu
  integrable := hi
  strain_continuous := hc
  geometry := by
    intro n s hs ht hl hr
    obtain ⟨hint,hz,hw,hv⟩ := hb n s hs ht hl hr
    rw [narrow_cylinder_integral (initialR_pos α hα₀ hα n) (ringClock_pos ..)] at hv
    exact ⟨activeLabels_measurable (hφ s hs ht) ..,
      (activeLabels_mass_of_flow_estimates hα₀ hα χ n φ s _ (ringClock_pos ..)
        (hu n s hs ht) hint hz hw hv).2⟩

end EulerBlowup
