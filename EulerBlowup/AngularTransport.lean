import EulerBlowup.EulerClock
import EulerBlowup.LabelContinuity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Integration of the angular multiplier along meridional trajectories in Section 6. -/
namespace EulerBlowup
open Set MeasureTheory Filter
noncomputable section
local notation "Plane" => ℝ × ℝ

def angularMultiplier (a : ℝ) : ℝ := 3/4 * max 0 ((a-2)*(4-a))
def angularPrimitive (a : ℝ) : ℝ := ∫ w in (2:ℝ)..a, angularMultiplier w

theorem angularMultiplier_continuous : Continuous angularMultiplier := by unfold angularMultiplier; fun_prop

theorem angularPrimitive_hasDerivAt (a : ℝ) : HasDerivAt angularPrimitive (angularMultiplier a) a :=
  intervalIntegral.integral_hasDerivAt_right (angularMultiplier_continuous.intervalIntegrable ..)
    angularMultiplier_continuous.aestronglyMeasurable.stronglyMeasurableAtFilter angularMultiplier_continuous.continuousAt

theorem angularPrimitive_zero {a : ℝ} (ha : a ≤ 2) : angularPrimitive a = 0 := by
  unfold angularPrimitive
  rw [intervalIntegral.integral_symm]
  have h := intervalIntegral.integral_congr (μ := volume) (a := a) (b := 2) (f := angularMultiplier)
    (g := fun _ => (0:ℝ)) (fun x hx => by
      rw [uIcc_of_le ha] at hx
      have hh : (x-2)*(4-x) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith [hx.2]) (by linarith [hx.2])
      simp [angularMultiplier,max_eq_left hh])
  rw [h]
  simp

theorem angularPrimitive_one {a : ℝ} (ha : 4 ≤ a) : angularPrimitive a = 1 := by
  let P := fun x : ℝ => -x^3/4 + 9*x^2/4 - 6*x
  have h4 : angularPrimitive 4 = 1 := by
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num : (2:ℝ) ≤ 4)
      (f := P) (f' := angularMultiplier) (by dsimp [P]; fun_prop)
      (fun x hx => by
        have hp : 0 ≤ (x-2)*(4-x) := mul_nonneg (by linarith [hx.1]) (by linarith [hx.2])
        simp only [angularMultiplier,max_eq_right hp]
        have d := ((((hasDerivAt_id x).pow 3).neg.div_const 4).add
          ((((hasDerivAt_id x).pow 2).const_mul 9).div_const 4)).sub ((hasDerivAt_id x).const_mul 6)
        convert d using 1
        simp only [id_eq]
        ring)
      (angularMultiplier_continuous.intervalIntegrable ..)
    unfold angularPrimitive
    rw [hFTC]
    norm_num [P]
  have hzero : (∫ w in (4:ℝ)..a, angularMultiplier w) = 0 := by
    have h := intervalIntegral.integral_congr (μ := volume) (a := (4:ℝ)) (b := a) (f := angularMultiplier)
      (g := fun _ => (0:ℝ)) (fun x hx => by
        rw [uIcc_of_le ha] at hx
        have hh : (x-2)*(4-x) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith [hx.1]) (by linarith [hx.1])
        simp [angularMultiplier,max_eq_left hh])
    simp [h]
  rw [angularPrimitive,← intervalIntegral.integral_add_adjacent_intervals
    (angularMultiplier_continuous.intervalIntegrable (2:ℝ) 4) (angularMultiplier_continuous.intervalIntegrable 4 a),
    hzero,add_zero]
  exact h4

theorem angularPrimitive_nonneg (a : ℝ) : 0 ≤ angularPrimitive a := by
  by_cases ha : a ≤ 2
  · rw [angularPrimitive_zero ha]
  · exact intervalIntegral.integral_nonneg (le_of_not_ge ha) (fun _ _ => mul_nonneg (by norm_num) (le_max_left _ _))

/-- The time integral equals one for a label whose flow has r>4z.
The signed velocity combination is integrated without taking absolute values. -/
theorem angular_flow_integral {α t : ℝ} (χ : RingCutoff) (hp : 0 < α) (hα : α < 1/3)
    (n : ℕ) {φ : Plane → ℝ → Plane} {I : Set ℝ} {u₀ : Space → Space}
    {u : Space → ℝ → Space} {p : Space → ℝ → ℝ} (he : ClassicalEulerOn α I u₀ u p)
    (hf : IsMeridionalFlowOn I u φ) (hI : Icc 0 t ⊆ I) (ht : 0 ≤ t)
    {y : Plane} (hy : y ∈ upperRing α χ n) (hz : ∀ s ∈ Icc 0 t, 0 < (φ y s).2) :
    let U := fun s : ℝ => u (meridionalEmbedding (φ y s)) s
    (∫ s in (0:ℝ)..t, angularMultiplier ((φ y s).1/(φ y s).2) *
      ((U s 0*(φ y s).2 - (φ y s).1*U s 2)/(φ y s).2^2)) =
      angularPrimitive ((φ y t).1/(φ y t).2) := by
  let U := fun s : ℝ => u (meridionalEmbedding (φ y s)) s
  let g := fun s => angularMultiplier ((φ y s).1/(φ y s).2) *
    ((U s 0*(φ y s).2-(φ y s).1*U s 2)/(φ y s).2^2)
  have hd (s : ℝ) (hs : s ∈ Icc 0 t) :
      HasDerivWithinAt (fun s => angularPrimitive ((φ y s).1/(φ y s).2)) (g s) (Icc 0 t) s := by
    have hv := (hf.2.2 s (hI hs) y).mono hI
    have d₁ := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt s hv
    have d₂ := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt s hv
    simpa [U,g,meridionalEmbedding_coords] using
      (angularPrimitive_hasDerivAt _).comp_hasDerivWithinAt s (d₁.div d₂ (hz s hs).ne')
  have hc : ContinuousOn (φ y) (Icc 0 t) := fun s hs => ((hf.2.2 s (hI hs) y).mono hI).continuousWithinAt
  have hu : ContinuousOn U (Icc 0 t) := he.joint_continuity.1.comp
    ((meridionalEmbedding.continuous.comp_continuousOn hc).prodMk continuous_id.continuousOn) (fun s hs => ⟨mem_univ _,hI hs⟩)
  have hcU (i : Fin 3) := (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn hu
  have hg : ContinuousOn g (Icc 0 t) :=
    (angularMultiplier_continuous.comp_continuousOn (hc.fst.div hc.snd fun s hs => (hz s hs).ne')).mul
    ((((hcU 0).mul hc.snd).sub (hc.fst.mul (hcU 2))).div (hc.snd.pow 2) fun s hs => pow_ne_zero 2 (hz s hs).ne')
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht
    (fun s hs => (hd s hs).continuousWithinAt)
    (fun s hs => (hd s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2))
    (hg.intervalIntegrable_of_Icc ht)
  have hratio : y.1/y.2 ≤ 2 := (div_le_iff₀ hy.2.1).2 (by
    linarith [(upperRing_radial_bounds hp hα hy).2, (upperRing_axial_bounds hy).1,initialR_le_initialZ α hp hα n])
  simpa only [hf.1,angularPrimitive_zero hratio,sub_zero] using h

end
end EulerBlowup
