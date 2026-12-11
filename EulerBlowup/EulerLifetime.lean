import EulerBlowup.TrialGeometry
import EulerBlowup.VorticityContinuation
import EulerBlowup.BiotSavartRecovery

/-! The lifetime conclusion for an actual Euler solution, with the remaining
dynamic estimates and the classical continuation criterion stated explicitly. -/
namespace EulerBlowup
open Set MeasureTheory Filter
open scoped Topology ENNReal
noncomputable section
local notation "Plane" => ℝ × ℝ
local notation "Upper" => SProd.sprod (Ioi (0:ℝ)) (Ioi (0:ℝ))

/-- Real times before a possibly infinite maximal time. -/
def classicalTimes (T : WithTop ℝ) := {s : ℝ | 0 ≤ s ∧ (s : WithTop ℝ) < T}

@[simp] theorem classicalTimes_coe (b : ℝ) : classicalTimes (b : WithTop ℝ) = Ico 0 b := by
  ext s
  simp [classicalTimes]

/-- The active-label lower bound is used only
up to the trial cap. The terminal radial bound is used only in the branch
where the clock stays positive and a threshold time equals the endpoint. -/
theorem euler_clock_breakdown_of_active_mass {α : ℝ} (χ : RingCutoff) (hp : 0 < α) (hα : α < 1/3)
    {T : WithTop ℝ} (hT : 0 < T) {u : Space → ℝ → Space} {p : Space → ℝ → ℝ}
    {φ : Plane → ℝ → Plane} {q : ℝ → ℝ → ℝ → ℝ}
    (he : ClassicalEulerOn α (classicalTimes T) (initialVelocity α χ) u p)
    (hn : NoSwirlOn (classicalTimes T) u) (hf : IsMeridionalFlowOn (classicalTimes T) u φ)
    (ht : ∀ s ∈ classicalTimes T, ∀ Y ∈ Upper, q s (φ Y s).1 (φ Y s).2 =
      (φ Y s).1/Y.1 * initialVorticity α χ Y.1 Y.2)
    (hcurl : ∀ s ∈ classicalTimes T, velocityCurl (u · s) = azimuthalVorticity (q s))
    (hvort : ∀ s ∈ classicalTimes T, Measurable (Function.uncurry (q s)) ∧
      HasCompactSupport (azimuthalVorticity (q s)) ∧ ∀ r z, q s r (-z) = -q s r z)
    (hactive : ∀ n (σ s : ℝ), let τ := thresholdStop α T (nextLabelClock α χ φ)
      stageLeft τ n = (σ : WithTop ℝ) → σ < s → (s : WithTop ℝ) < τ n → s < σ+trialDuration α n →
      let μ := ringMeasure α χ n
      let J := ringClock (labelStrain (ringMeasure α χ) φ) n s
      initialR α n^(1+α)*initialZ α n/64 ≤ μ.real (activeLabels φ s (initialR α n) (initialZ α n) J))
    (hfine : ∀ b : ℝ, T = ↑b → (∃ i, thresholdStop α T (nextLabelClock α χ φ) i = T) →
      ∀ ε : ℝ, 0 < ε → (∀ s ∈ Ico 0 b, ε ≤ meridionalClock φ s) → ∃ k : ℕ, 0 < k ∧
        ∀ n ≥ k, ∀ s ∈ Ico 0 b, ∀ Y ∈ upperRing α χ n,
          (φ Y s).1 ≤ 4*initialR α n/(ringClock (labelStrain (ringMeasure α χ) φ) n s)^2)
    (hbkm : ∀ b : ℝ, T = ↑b → (∫⁻ s in Ico 0 b, eLpNorm (velocityCurl (u · s)) ⊤ volume) = ⊤) :
    ∃ b : ℝ, T = ↑b ∧ 0 < b ∧ Tendsto (meridionalClock φ) (𝓝[<] b) (𝓝 0) ∧
      ∀ β₀ : ℝ, 0 < β₀ → β₀ < (1-3*α)/32 →
        ∃ C : ℝ, 0 < C ∧ b ≤ 2/(β₀*C) ∧ ∀ t ∈ Ico 0 b,
          0 < meridionalClock φ t^β₀ ∧ meridionalClock φ t^β₀ ≤ 1-β₀*C/2*t := by
  let I := classicalTimes T
  have hrep := he.biotSavart_representation hp (by linarith : α < 1) hcurl (fun s hs => (hvort s hs).2.1)
  have hq (s : ℝ) (hs : s ∈ I) : Measurable (Function.uncurry (q s)) ∧ Continuous (azimuthalVorticity (q s)) ∧
      HasCompactSupport (azimuthalVorticity (q s)) ∧ (∀ r z, q s r (-z) = -q s r z) ∧
      ∃ H : ℝ, 0 ≤ H ∧ ∀ x y, ‖azimuthalVorticity (q s) x-azimuthalVorticity (q s) y‖ ≤ H*‖x-y‖^α := by
    have hr := (he.space_regular s hs).1.curl_regular
    rw [hcurl s hs] at hr
    exact ⟨(hvort s hs).1,hr.1,(hvort s hs).2.1,(hvort s hs).2.2,hr.2⟩
  have hI (b : ℝ) (hb : (b : WithTop ℝ) < T) : Icc 0 b ⊆ I :=
    fun _ hs => ⟨hs.1,(WithTop.coe_le_coe.mpr hs.2).trans_lt hb⟩
  have HH := euler_thresholdClocks χ hp hα I hI (fun _ h => h) he hn hf ht hrep hq
  have geom (s : ℝ) (hs : s ∈ I) := meridionalFlow_image he hn hf hs.1 (hI s hs.2)
    (fun t h r => by
      have hti := hI s hs.2 h
      change (u · t) _ 2 = 0
      rw [hrep t hti]
      exact biotSavart_equatorial_zero (hq t hti).2.1 (hq t hti).2.2.1 (hq t hti).2.2.2.1 r)
  have HH' := LabelEstimates.of_capped_mass χ hp hα hT.le φ HH
    (fun b hb => meridionalFlow_joint_continuous he hf (hI b hb))
    (fun s hs h => (geom s ⟨hs,h⟩).2.2.mapsTo)
  apply clock_breakdown_of_initial_ring_labels hp hα χ φ hT HH (HH' hactive)
  · intro b heq hits
    obtain rfl := heq
    have hbi : I = Ico 0 b := classicalTimes_coe b
    constructor
    · intro ε hε hpos
      obtain ⟨k,hk,hr⟩ := hfine b rfl hits ε hε hpos
      refine ⟨k,terminalRingBounds_of_euler_transport χ hp hα k (by simpa only [classicalTimes_coe] using he) (by simpa only [classicalTimes_coe] using hn) (by simpa only [classicalTimes_coe] using hf)
        _ _ hε hpos ?_ hr ?_ (by simpa only [classicalTimes_coe] using hrep) (by simpa only [classicalTimes_coe] using ht)⟩
      · intro n hnk s hs
        cases n with
        | zero => omega
        | succ n => exact HH.true_le n s hs.1 (WithTop.coe_lt_coe.mpr hs.2)
      · intro s hs
        obtain ⟨_,hc,hsp,ho,_⟩ := hq s (hbi.symm ▸ hs)
        exact ⟨hc,hsp,ho⟩
    · rw [← hbkm b rfl]
      apply setLIntegral_congr_fun measurableSet_Ico
      intro s hs
      have hi : s ∈ I := hbi.symm ▸ hs
      obtain ⟨_,hc,_,ho,_⟩ := hq s hi
      change lagrangianBKMIntegrand α χ φ s = eLpNorm (velocityCurl (u · s)) ⊤ volume
      rw [hcurl s hi]
      exact (eLpNorm_vorticity_eq_lagrangian χ s hc ho (geom s hi).2.2 (ht s hi)).symm

/-- The active axial average and the one-quarter angular bound are used only
up to the trial cap. The terminal radial bound is used only in the branch
where the clock stays positive and a threshold time equals the endpoint. -/
theorem euler_clock_breakdown_of_flow_bounds {α : ℝ} (χ : RingCutoff) (hp : 0 < α) (hα : α < 1/3)
    {T : WithTop ℝ} (hT : 0 < T) {u : Space → ℝ → Space} {p : Space → ℝ → ℝ}
    {φ : Plane → ℝ → Plane} {q : ℝ → ℝ → ℝ → ℝ}
    (he : ClassicalEulerOn α (classicalTimes T) (initialVelocity α χ) u p)
    (hn : NoSwirlOn (classicalTimes T) u) (hf : IsMeridionalFlowOn (classicalTimes T) u φ)
    (ht : ∀ s ∈ classicalTimes T, ∀ Y ∈ Upper, q s (φ Y s).1 (φ Y s).2 =
      (φ Y s).1/Y.1 * initialVorticity α χ Y.1 Y.2)
    (hcurl : ∀ s ∈ classicalTimes T, velocityCurl (u · s) = azimuthalVorticity (q s))
    (hvort : ∀ s ∈ classicalTimes T, Measurable (Function.uncurry (q s)) ∧
      HasCompactSupport (azimuthalVorticity (q s)) ∧ ∀ r z, q s r (-z) = -q s r z)
    (hactive : ∀ n (σ s : ℝ), let τ := thresholdStop α T (nextLabelClock α χ φ)
      stageLeft τ n = (σ : WithTop ℝ) → σ < s → (s : WithTop ℝ) < τ n → s < σ+trialDuration α n →
      let μ := ringMeasure α χ n
      let J := ringClock (labelStrain (ringMeasure α χ) φ) n s
      (∫ y, (φ y s).2 ∂μ) ≤ 6*initialZ α n*J^2*μ.real univ ∧
      μ.real {y | 4*(φ y s).2 < (φ y s).1} ≤ μ.real univ/4)
    (hfine : ∀ b : ℝ, T = ↑b → (∃ i, thresholdStop α T (nextLabelClock α χ φ) i = T) →
      ∀ ε : ℝ, 0 < ε → (∀ s ∈ Ico 0 b, ε ≤ meridionalClock φ s) → ∃ k : ℕ, 0 < k ∧
        ∀ n ≥ k, ∀ s ∈ Ico 0 b, ∀ Y ∈ upperRing α χ n,
          (φ Y s).1 ≤ 4*initialR α n/(ringClock (labelStrain (ringMeasure α χ) φ) n s)^2)
    (hbkm : ∀ b : ℝ, T = ↑b → (∫⁻ s in Ico 0 b, eLpNorm (velocityCurl (u · s)) ⊤ volume) = ⊤) :
    ∃ b : ℝ, T = ↑b ∧ 0 < b ∧ Tendsto (meridionalClock φ) (𝓝[<] b) (𝓝 0) ∧
      ∀ β₀ : ℝ, 0 < β₀ → β₀ < (1-3*α)/32 →
        ∃ C : ℝ, 0 < C ∧ b ≤ 2/(β₀*C) ∧ ∀ t ∈ Ico 0 b,
          0 < meridionalClock φ t^β₀ ∧ meridionalClock φ t^β₀ ≤ 1-β₀*C/2*t := by
  let I := classicalTimes T
  have hrep := he.biotSavart_representation hp (by linarith : α < 1) hcurl (fun s hs => (hvort s hs).2.1)
  have hI (b : ℝ) (hb : (b : WithTop ℝ) < T) : Icc 0 b ⊆ I :=
    fun _ hs => ⟨hs.1,(WithTop.coe_le_coe.mpr hs.2).trans_lt hb⟩
  have geom (s : ℝ) (hs : s ∈ I) := meridionalFlow_image he hn hf hs.1 (hI s hs.2)
    (fun t h r => by
      have hti := hI s hs.2 h
      change (u · t) _ 2 = 0
      rw [hrep t hti]
      have hc := (he.space_regular t hti).1.curl_regular.1
      rw [hcurl t hti] at hc
      exact biotSavart_equatorial_zero hc (hvort t hti).2.1 (hvort t hti).2.2 r)
  apply euler_clock_breakdown_of_active_mass χ hp hα hT he hn hf ht hcurl hvort ?_ hfine hbkm
  · intro n σ s
    dsimp only
    intro hσ hσs hτ hcap
    have hσ₀ : (0 : WithTop ℝ) ≤ stageLeft (thresholdStop α T (nextLabelClock α χ φ)) n := by
      cases n with
      | zero => exact le_rfl
      | succ i => exact thresholdStop_nonneg hT.le i
    have hs₀ : 0 ≤ s := (WithTop.coe_le_coe.mp (hσ ▸ hσ₀)).trans hσs.le
    have hi : s ∈ I := ⟨hs₀,hτ.trans_le (thresholdStop_le n)⟩
    obtain ⟨H,A⟩ := hactive n σ s hσ hσs hτ hcap
    have D := hf.2.1 s hi
    have G := geom s hi
    let J := ringClock (labelStrain (ringMeasure α χ) φ) n s
    have hpos (Y : Plane) (hY : Y ∈ upperRing α χ n) : 0 < (φ Y s).1 ∧ 0 < (φ Y s).2 :=
      G.2.2.mapsTo ⟨hY.1,hY.2.1⟩
    exact (activeLabels_mass_of_flow_estimates hp hα χ n φ s J (ringClock_pos ..)
      ((ringMeasure_ae_mem_upperRing α χ n).mono (fun Y h => (hpos Y h).2.le))
      (integrable_continuous_ringMeasure χ hp hα n D.continuous.snd) H A
      (narrow_cylinder_mass χ hp hα n D.continuous.measurable (ringClock_pos ..)
        (fun y _ => D.differentiable one_ne_zero y) G.2.1.injOn hpos
        (fun y _ => euler_meridional_volume he hn hf (hI s hi.2) y (right_mem_Icc.mpr hi.1)))).2

end
end EulerBlowup
