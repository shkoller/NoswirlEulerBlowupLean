import EulerBlowup.FlowVariation
import EulerBlowup.Strain
import EulerBlowup.StoppingTime

/-! Integrating the determinant equation and comparing it with the partial axial strains. -/
namespace EulerBlowup
open MeasureTheory Set Filter
open scoped Topology
noncomputable section

/-- The integrating factor gives the true clock on the *closed* compact time interval. -/
theorem clock_eq_exp_axial_integral {J W : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hc : ContinuousOn W (Icc 0 t)) (hj : J 0 = 1)
    (h : ∀ s ∈ Icc 0 t, HasDerivWithinAt J (J s * W s / 2) (Icc 0 t) s) :
    J t = Real.exp ((∫ s in (0:ℝ)..t, W s)/2) := by
  let g := fun s => (∫ r in (0:ℝ)..s, W r)/2
  have hconst (s : ℝ) (hs : s ∈ Icc 0 t) :
      HasDerivWithinAt (fun s => J s * Real.exp (-g s)) 0 (Icc 0 t) s := by
    have h' := (h s hs).mul (((derivative_of_primitive_on_slab hs hc).div_const 2).neg.exp)
    convert h' using 1
    change 0 = (J s * W s / 2) * Real.exp (-g s) + J s * (Real.exp (-g s) * -(W s / 2))
    ring
  have heq := (convex_Icc (0:ℝ) t).norm_image_sub_le_of_norm_hasDerivWithin_le hconst
    (C := 0) (by simp) (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht)
  have hone : J t * Real.exp (-g t) = 1 := by simpa [g,hj,sub_eq_zero] using heq
  rw [Real.exp_neg,← div_eq_mul_inv,div_eq_iff (Real.exp_pos _).ne',one_mul] at hone
  exact hone

/-- The clock comparison used at each first-threshold time follows from the
domination of each finite partial strain by the total compression. -/
theorem thresholdClocks_of_axial_partials {T : WithTop ℝ} {J W : ℝ → ℝ} {w : ℕ → ℝ → ℝ}
    (hj : J 0 = 1) (hW : ∀ b : ℝ, (b : WithTop ℝ) < T → ContinuousOn W (Icc 0 b))
    (hw : ∀ i (b : ℝ), (b : WithTop ℝ) < T → ContinuousOn (w i) (Icc 0 b))
    (hode : ∀ b : ℝ, (b : WithTop ℝ) < T → ∀ s ∈ Icc 0 b,
      HasDerivWithinAt J (J s * W s / 2) (Icc 0 b) s)
    (hneg : ∀ s : ℝ, 0 ≤ s → (s : WithTop ℝ) < T → W s ≤ 0)
    (hsum : ∀ k (s : ℝ), 0 ≤ s → (s : WithTop ℝ) < T → W s ≤ ∑ i ∈ Finset.range k, w i s) :
    ThresholdClocks T J (fun n => ringClock w (n+1)) := by
  have heq (t : ℝ) (ht : 0 ≤ t) (hb : (t : WithTop ℝ) < T) :=
    clock_eq_exp_axial_integral ht (hW t hb) hj (hode t hb)
  constructor
  · intro n b hb s hs
    unfold ringClock
    apply Real.continuous_exp.continuousAt.comp_continuousWithinAt
    apply ContinuousWithinAt.div_const
    exact (continuousOn_finset_sum (Finset.range (n+1)) (fun i _ =>
      (fun r hr => (derivative_of_primitive_on_slab hr (hw i b hb)).continuousWithinAt :
        ContinuousOn (fun r => ∫ z in (0:ℝ)..r, w i z) (Icc 0 b)))) s hs
  · intro t ht hb; rw [heq t ht hb]; exact Real.exp_pos _
  · intro n t ht hb; rw [heq t ht hb, ringClock,Real.exp_le_exp]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    rw [← intervalIntegral.integral_finset_sum (fun i _ => (hw i t hb).intervalIntegrable_of_Icc ht)]
    exact intervalIntegral.integral_mono_on ht ((hW t hb).intervalIntegrable_of_Icc ht)
      ((continuousOn_finset_sum _ (fun i _ => hw i t hb)).intervalIntegrable_of_Icc ht)
      (fun s hs => hsum _ s hs.1 ((WithTop.coe_le_coe.mpr hs.2).trans_lt hb))
  · intro s t hs hst ht
    have hc := hW t ht
    have hb := (WithTop.coe_le_coe.mpr hst).trans_lt ht
    rw [heq t (hs.trans hst) ht,heq s hs hb,Real.exp_le_exp]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    have hi : IntervalIntegrable W volume 0 s := ((hc.mono (Icc_subset_Icc_right hst)).intervalIntegrable_of_Icc hs)
    have hi' : IntervalIntegrable W volume s t := ((hc.mono (Icc_subset_Icc_left hs)).intervalIntegrable_of_Icc hst)
    rw [← intervalIntegral.integral_add_adjacent_intervals hi hi']
    have hle : (∫ z in s..t, W z) ≤ 0 := by
      simpa using intervalIntegral.integral_mono_on hst hi' (g := fun _ => (0:ℝ)) intervalIntegrable_const
        (fun z hz => hneg z (hs.trans hz.1) ((WithTop.coe_le_coe.mpr hz.2).trans_lt ht))
    linarith

end
end EulerBlowup
