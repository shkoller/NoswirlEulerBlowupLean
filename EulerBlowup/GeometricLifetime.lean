import EulerBlowup.Axis
import EulerBlowup.Continuation
import EulerBlowup.Lifetime
import EulerBlowup.RingMeasure
import EulerBlowup.StoppingTime

/-! The lifetime implication for the prescribed measure, the meridional
determinant and the first threshold times. -/

namespace EulerBlowup
open Filter MeasureTheory Set
open scoped Topology
noncomputable section

/-- For index `n=j-1` this is the clock `J_{j+1}` used to bound the duration
of the jth time subinterval. -/
def nextLabelClock (α : ℝ) (χ : RingCutoff) (φ : ℝ × ℝ → ℝ → ℝ × ℝ)
    (n : ℕ) : ℝ → ℝ :=
  ringClock (labelStrain (ringMeasure α χ) φ) (n+1)

theorem lifetime_of_initial_ring_labels {α : ℝ} (hα₀ : 0 < α) (hα : α < 1/3)
    (χ : RingCutoff) (φ : ℝ × ℝ → ℝ → ℝ × ℝ) {T : WithTop ℝ} (hT : 0 ≤ T)
    (hc : ThresholdClocks T (meridionalClock φ) (nextLabelClock α χ φ))
    (H : LabelEstimates α T (thresholdStop α T (nextLabelClock α χ φ)) (ringMeasure α χ) φ)
    {β₀ : ℝ} (hβpos : 0 < β₀) (hβ : β₀ < (1-3*α)/32) :
    ∃ C : ℝ, 0 < C ∧
      (∀ t : ℝ, 0 ≤ t → (t : WithTop ℝ) < T → 0 < meridionalClock φ t ^ β₀ ∧
        meridionalClock φ t ^ β₀ ≤ 1 - β₀*C/2*t) ∧
      T ≤ ((2/(β₀*C) : ℝ) : WithTop ℝ) ∧ T ≠ ⊤ := by
  letI : ∀ n, IsFiniteMeasure (ringMeasure α χ n) :=
    fun n => ringMeasure_isFiniteMeasure α χ n hα₀ hα
  have hd i (s : ℝ) (_hs : 0 ≤ s) (hsT : (s : WithTop ℝ) < T)
      (hl : stageLeft (thresholdStop α T (nextLabelClock α χ φ)) i < (s : WithTop ℝ))
      (_hr : (s : WithTop ℝ) < thresholdStop α T (nextLabelClock α χ φ) i) :
      DifferentiableAt ℝ (fun t => nextLabelClock α χ φ i t ^ β₀) s := by
    have hleft : (0 : WithTop ℝ) ≤ stageLeft (thresholdStop α T (nextLabelClock α χ φ)) i := by
      cases i with
      | zero => exact le_rfl
      | succ i => exact thresholdStop_nonneg hT i
    obtain ⟨b', hsb, hb⟩ := exists_between hsT
    obtain ⟨b, rfl⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt hb)
    have hder := ringClock_hasDerivAt (k := i+1) (t := s)
      (fun l _ => H.strain_continuous l b hb)
      ⟨WithTop.coe_lt_coe.mp (hleft.trans_lt hl), WithTop.coe_lt_coe.mp hsb⟩
    exact (hder.rpow_const (p := β₀) (Or.inl (ringClock_pos ..).ne')).differentiableAt
  have hn i (s : ℝ) (hs : 0 ≤ s) (hsT : (s : WithTop ℝ) < T) :
      nextLabelClock α χ φ (i+1) s ≤ nextLabelClock α χ φ i s := by
    apply ringClock_succ_le hs
    intro y hy
    apply neg_nonpos.mpr
    apply integral_nonneg_of_ae
    filter_upwards [H.upper (i+1) y hy.1 ((WithTop.coe_le_coe.mpr hy.2).trans_lt hsT)] with Y hY
    unfold axialKernel
    positivity
  let P := hc.toStoppingClocks hT (lambda_pos α hα₀ hα) hd hn (ringClock_initial ..)
  have hβ' : β₀ < beta α / 2 := by
    simpa only [beta, div_div, show (16:ℝ)*2=32 by norm_num] using hβ
  apply lifetime_of_active_labels (ringMeasure α χ) φ hα₀ hα hβpos hβ' P rfl H
  intro n s hs hsT hl hr
  constructor
  · cases n with
    | zero => simp
    | succ i =>
      have htimes : thresholdStop α T (nextLabelClock α χ φ) i <
          thresholdStop α T (nextLabelClock α χ φ) (i+1) := hl.trans hr
      obtain ⟨x,hx,heq,hhit⟩ := hc.previous_clock_at_stop (lambda_pos α hα₀ hα) htimes
      have hxs : x ≤ s := WithTop.coe_le_coe.mp (heq ▸ hl.le)
      have hval : ringClock (labelStrain (ringMeasure α χ) φ) (i+1) x =
          Real.exp (-lambda α * ((2:ℝ)^(i+1)-1)) := by
        apply Real.log_injOn_pos (ringClock_pos ..) (Real.exp_pos _)
        rw [Real.log_exp]
        change -Real.log (ringClock _ (i+1) x) = _ at hhit
        linarith
      rw [← hval]
      apply ringClock_le_earlier hx hxs
      · intro l _
        obtain ⟨b',hsb,hb⟩ := exists_between hsT
        obtain ⟨b,rfl⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt hb)
        exact (H.strain_continuous l b hb).mono
          (fun _ hy => ⟨hy.1, hy.2.trans_lt (WithTop.coe_lt_coe.mp hsb)⟩)
      · intro l _ y hy
        apply neg_nonpos.mpr
        apply integral_nonneg_of_ae
        filter_upwards [H.upper l y (hx.trans hy.1)
          ((WithTop.coe_le_coe.mpr hy.2).trans_lt hsT)] with Y hY
        unfold axialKernel
        positivity
  · exact (hc.log_lt_before_stop (lambda_pos α hα₀ hα) (le_refl n)
      (ringClock_initial ..) hs hr).le

/-- The conclusion of Proposition 6.3, with the preceding geometric
estimates and Lagrangian continuation criterion as premises. The maximal
time is allowed to be infinite in the premises. The terminal flow estimates
are needed only if a first threshold time equals the finite maximal time. -/
theorem clock_breakdown_of_initial_ring_labels {α : ℝ} (hα₀ : 0 < α) (hα : α < 1/3)
    (χ : RingCutoff) (φ : ℝ × ℝ → ℝ → ℝ × ℝ) {T : WithTop ℝ} (hT : 0 < T)
    (hc : ThresholdClocks T (meridionalClock φ) (nextLabelClock α χ φ))
    (H : LabelEstimates α T (thresholdStop α T (nextLabelClock α χ φ)) (ringMeasure α χ) φ)
    (hterminal : ∀ b : ℝ, T = ↑b →
      (∃ i, thresholdStop α T (nextLabelClock α χ φ) i = T) →
      (∀ ε : ℝ, 0 < ε → (∀ s ∈ Ico 0 b, ε ≤ meridionalClock φ s) →
        ∃ k, TerminalRingBounds α χ b φ (meridionalClock φ)
        (ringClock (labelStrain (ringMeasure α χ) φ)) k) ∧
      (∫⁻ s in Ico 0 b, lagrangianBKMIntegrand α χ φ s) = ⊤) :
    ∃ b : ℝ, T = ↑b ∧ 0 < b ∧ Tendsto (meridionalClock φ) (𝓝[<] b) (𝓝 0) ∧
      ∀ β₀ : ℝ, 0 < β₀ → β₀ < (1-3*α)/32 →
        ∃ C : ℝ, 0 < C ∧ b ≤ 2/(β₀*C) ∧
          ∀ t ∈ Ico 0 b, 0 < meridionalClock φ t ^ β₀ ∧
            meridionalClock φ t ^ β₀ ≤ 1 - β₀*C/2*t := by
  have hsmall : 0 < (1-3*α)/64 ∧ (1-3*α)/64 < (1-3*α)/32 := by
    constructor <;> linarith
  obtain ⟨_,_,_,_,hne⟩ := lifetime_of_initial_ring_labels hα₀ hα χ φ hT.le hc H hsmall.1 hsmall.2
  obtain ⟨b,rfl⟩ := WithTop.ne_top_iff_exists.mp hne
  have hb : 0 < b := WithTop.coe_lt_coe.mp hT
  refine ⟨b, rfl, hb, ?_, ?_⟩
  · by_cases hits : ∀ i, thresholdStop α (b : WithTop ℝ) (nextLabelClock α χ φ) i < b
    · exact hc.tendsto_zero_of_all_thresholds hb (lambda_pos α hα₀ hα) hits
    · push Not at hits
      obtain ⟨i,hi⟩ := hits
      obtain ⟨hk,hBKM⟩ := hterminal b rfl ⟨i, le_antisymm (thresholdStop_le i) hi⟩
      exact tendsto_zero_of_terminal_bounds_if_clock_positive hα₀ hα hb
        (fun s hs => hc.true_pos s hs.1 (WithTop.coe_lt_coe.mpr hs.2))
        (fun s hs t ht hst => hc.true_antitone s t hs.1 hst (WithTop.coe_lt_coe.mpr ht.2))
        hk hBKM
  · intro β₀ hp hβ
    obtain ⟨C,hC,ht,hl,_⟩ := lifetime_of_initial_ring_labels hα₀ hα χ φ hT.le hc H hp hβ
    exact ⟨C,hC,WithTop.coe_le_coe.mp hl,fun t h => ht t h.1 (WithTop.coe_lt_coe.mpr h.2)⟩

end
end EulerBlowup
