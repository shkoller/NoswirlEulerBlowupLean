import EulerBlowup.StageFlowCertificate

/-! Application of the Euler stage induction to the lifespan. -/
namespace EulerBlowup
open Set Real MeasureTheory Filter
open scoped Topology
noncomputable section
local notation "Plane" => ℝ × ℝ
local notation "Upper" => SProd.sprod (Ioi (0:ℝ)) (Ioi (0:ℝ))

/-- Identify the physical velocity with Biot–Savart on each time slice and
derive the material mass and the support bounds on successive subintervals. -/
theorem euler_stage_history_of_curl {α : ℝ} (χ : RingCutoff) (hp : 0<α) (hα : α<1/3)
    {T : WithTop ℝ} (hT : 0<T) {u : Space → ℝ → Space} {p : Space → ℝ → ℝ}
    {φ : Plane → ℝ → Plane} {q : ℝ → ℝ → ℝ → ℝ}
    (he : ClassicalEulerOn α (classicalTimes T) (initialVelocity α χ) u p)
    (hn : NoSwirlOn (classicalTimes T) u) (hf : IsMeridionalFlowOn (classicalTimes T) u φ)
    (ht : ∀ s∈classicalTimes T, ∀ Y∈Upper, q s (φ Y s).1 (φ Y s).2=(φ Y s).1/Y.1*initialVorticity α χ Y.1 Y.2)
    (hcurl : ∀ s∈classicalTimes T, velocityCurl (u · s) = azimuthalVorticity (q s))
    (hvort : ∀ s∈classicalTimes T, Measurable (Function.uncurry (q s)) ∧
      HasCompactSupport (azimuthalVorticity (q s)) ∧ ∀ r z, q s r (-z) = -q s r z) :
    let τ := thresholdStop α T (nextLabelClock α χ φ)
    ThresholdClocks T (meridionalClock φ) (nextLabelClock α χ φ) ∧
    LabelEstimates α T τ (ringMeasure α χ) φ ∧
    (∀ n, ∀ t:ℝ, 0≤t → (t:WithTop ℝ)<T → (t:WithTop ℝ)≤τ n → stageSupportBound α χ φ n t) ∧
    (∀ n, ∀ t:ℝ, stageLeft τ n<(t:WithTop ℝ) → (t:WithTop ℝ)<τ n → stageGoodMass α χ φ n t) := by
  let I := classicalTimes T
  have hI (b : ℝ) (hb : (b:WithTop ℝ)<T) : Icc 0 b ⊆ I :=
    fun _ h => ⟨h.1,(WithTop.coe_le_coe.mpr h.2).trans_lt hb⟩
  have rep := he.biotSavart_representation hp (by linarith : α<1) hcurl (fun s h => (hvort s h).2.1)
  have hq s (h:s∈I) : Measurable (Function.uncurry (q s)) ∧ Continuous (azimuthalVorticity (q s)) ∧
      HasCompactSupport (azimuthalVorticity (q s)) ∧ (∀ r z, q s r (-z) = -q s r z) ∧
      ∃ K : ℝ, 0≤K ∧ ∀ x y, ‖azimuthalVorticity (q s) x-azimuthalVorticity (q s) y‖ ≤ K*‖x-y‖^α := by
    have hc := (he.space_regular s h).1.curl_regular
    rw [hcurl s h] at hc
    exact ⟨(hvort s h).1,hc.1,(hvort s h).2.1,(hvort s h).2.2,hc.2⟩
  have H := euler_thresholdClocks χ hp hα I hI (fun _ h => h) he hn hf ht rep hq
  have stage := euler_stage_history χ hp hα hT he hn hf ht rep hq
  refine ⟨H,?_,fun n => (stage n).2.1,fun n => (stage n).2.2⟩
  apply LabelEstimates.of_capped_mass χ hp hα hT.le φ H (fun b h => meridionalFlow_joint_continuous he hf (hI b h))
  · intro s hs h
    exact (meridionalFlow_image he hn hf hs (hI s h) (fun t h' r => by
      have hi := hI s h h'
      change (u · t) _ 2=0;rw [rep t hi]
      exact biotSavart_equatorial_zero (hq t hi).2.1 (hvort t hi).2.1 (hvort t hi).2.2 r)).2.2.mapsTo
  · intro n σ s hσ hσs hstop _
    exact (stage n).2.2 s ((hσ.symm) ▸ WithTop.coe_lt_coe.mpr hσs) hstop

/-- Every classical no-swirl Euler solution with the transported curl of the
prescribed datum has finite lifespan. This conclusion does not use BKM. -/
theorem euler_finite_lifespan_of_transport {α : ℝ} (χ : RingCutoff) (hp : 0<α) (hα : α<1/3)
    {T : WithTop ℝ} (hT : 0<T) {u : Space → ℝ → Space} {p : Space → ℝ → ℝ}
    {φ : Plane → ℝ → Plane} {q : ℝ → ℝ → ℝ → ℝ}
    (he : ClassicalEulerOn α (classicalTimes T) (initialVelocity α χ) u p)
    (hn : NoSwirlOn (classicalTimes T) u) (hf : IsMeridionalFlowOn (classicalTimes T) u φ)
    (ht : ∀ s∈classicalTimes T, ∀ Y∈Upper, q s (φ Y s).1 (φ Y s).2=(φ Y s).1/Y.1*initialVorticity α χ Y.1 Y.2)
    (hcurl : ∀ s∈classicalTimes T, velocityCurl (u · s) = azimuthalVorticity (q s))
    (hvort : ∀ s∈classicalTimes T, Measurable (Function.uncurry (q s)) ∧
      HasCompactSupport (azimuthalVorticity (q s)) ∧ ∀ r z, q s r (-z) = -q s r z)
    {β₀ : ℝ} (hβ : 0<β₀) (hβ' : β₀<(1-3*α)/32) :
    ∃ C : ℝ, 0<C ∧ (∀ t∈classicalTimes T, 0<meridionalClock φ t^β₀ ∧
      meridionalClock φ t^β₀ ≤ 1-β₀*C/2*t) ∧ T ≤ ((2/(β₀*C):ℝ):WithTop ℝ) ∧ T ≠ ⊤ := by
  obtain ⟨H,L,_⟩ := euler_stage_history_of_curl χ hp hα hT he hn hf ht hcurl hvort
  obtain ⟨C,hC,hb,hle,hfin⟩ := lifetime_of_initial_ring_labels hp hα χ φ hT.le H L hβ hβ'
  exact ⟨C,hC,fun t h => hb t h.1 h.2,hle,hfin⟩

/-- At a finite maximal endpoint the BKM alternative rules out a positive
limiting determinant. The terminal fine-index radial bound is a consequence
of the stage induction even for a stopping time equal to the endpoint. -/
theorem euler_clock_zero_of_transport {α : ℝ} (χ : RingCutoff) (hp : 0<α) (hα : α<1/3)
    {T : WithTop ℝ} (hT : 0<T) {u : Space → ℝ → Space} {p : Space → ℝ → ℝ}
    {φ : Plane → ℝ → Plane} {q : ℝ → ℝ → ℝ → ℝ}
    (he : ClassicalEulerOn α (classicalTimes T) (initialVelocity α χ) u p)
    (hn : NoSwirlOn (classicalTimes T) u) (hf : IsMeridionalFlowOn (classicalTimes T) u φ)
    (ht : ∀ s∈classicalTimes T, ∀ Y∈Upper, q s (φ Y s).1 (φ Y s).2=(φ Y s).1/Y.1*initialVorticity α χ Y.1 Y.2)
    (hcurl : ∀ s∈classicalTimes T, velocityCurl (u · s) = azimuthalVorticity (q s))
    (hvort : ∀ s∈classicalTimes T, Measurable (Function.uncurry (q s)) ∧
      HasCompactSupport (azimuthalVorticity (q s)) ∧ ∀ r z, q s r (-z) = -q s r z)
    (hbkm : ∀ b:ℝ, T=↑b → (∫⁻ s in Ico 0 b, eLpNorm (velocityCurl (u · s)) ⊤ volume)=⊤) :
    ∃ b : ℝ, T=↑b ∧ 0<b ∧ Tendsto (meridionalClock φ) (𝓝[<] b) (𝓝 0) ∧
      ∀ β₀ : ℝ, 0<β₀ → β₀<(1-3*α)/32 → ∃ C : ℝ, 0<C ∧ b≤2/(β₀*C) ∧
      ∀ t∈Ico 0 b, 0<meridionalClock φ t^β₀ ∧ meridionalClock φ t^β₀ ≤ 1-β₀*C/2*t := by
  obtain ⟨_,_,support,mass⟩ := euler_stage_history_of_curl χ hp hα hT he hn hf ht hcurl hvort
  apply euler_clock_breakdown_of_active_mass χ hp hα hT he hn hf ht hcurl hvort ?_ ?_ hbkm
  · intro n σ s
    dsimp only
    intro hσ hσs hs _
    exact mass n s (hσ.symm ▸ WithTop.coe_lt_coe.mpr hσs) hs
  · intro b heq hits _ _ _
    obtain ⟨j,hj⟩ := hits
    refine ⟨max j 1,by omega,?_⟩
    intro k hk t ht' Y hy
    have htime : (t:WithTop ℝ)<T := heq.symm ▸ WithTop.coe_lt_coe.mpr ht'.2
    have H := (support j t ht'.1 htime (hj.symm ▸ htime.le) k hk Y hy).1
    exact (le_div_iff₀ (sq_pos_of_pos (ringClock_pos ..))).mpr ((mul_comm _ _).trans_le H)

end
end EulerBlowup
