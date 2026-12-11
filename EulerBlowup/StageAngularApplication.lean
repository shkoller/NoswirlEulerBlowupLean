import EulerBlowup.AngularSelfStage
import EulerBlowup.CoarseClockStage
import EulerBlowup.EulerLifetime

/-! The self-induced angular contribution on the capped stage interval. -/
namespace EulerBlowup
open Set MeasureTheory
noncomputable section
local notation "Plane" => ℝ × ℝ

/-- Angular transport along the Euler flow. The coarse clock is
controlled by the previous threshold and transported volume. The weighted
pair energy is the only dynamic stage hypothesis. -/
theorem euler_stage_angular_self_of_energy {α : ℝ} (χ : RingCutoff)
    (hp : 0 < α) (hα : α < 1 / 3) (n : ℕ) {T : WithTop ℝ} (hT : 0 < T)
    {u : Space → ℝ → Space} {p : Space → ℝ → ℝ}
    {φ : Plane → ℝ → Plane} {q : ℝ → ℝ → ℝ → ℝ}
    (he : ClassicalEulerOn α (classicalTimes T) (initialVelocity α χ) u p)
    (hn : NoSwirlOn (classicalTimes T) u) (hf : IsMeridionalFlowOn (classicalTimes T) u φ)
    (ht : ∀ s ∈ classicalTimes T, ∀ Y ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ),
      q s (φ Y s).1 (φ Y s).2 = (φ Y s).1 / Y.1 * initialVorticity α χ Y.1 Y.2)
    (hrep : ∀ s ∈ classicalTimes T, (u · s) = fun x => (4 * Real.pi)⁻¹ •
      ∫ y, biotIntegrand (azimuthalVorticity (q s)) x y)
    (hq : ∀ s ∈ classicalTimes T, Measurable (Function.uncurry (q s)) ∧
      Continuous (azimuthalVorticity (q s)) ∧ HasCompactSupport (azimuthalVorticity (q s)) ∧
      (∀ r z, q s r (-z) = -q s r z) ∧ ∃ H : ℝ, 0 ≤ H ∧ ∀ x y,
        ‖azimuthalVorticity (q s) x - azimuthalVorticity (q s) y‖ ≤ H * ‖x - y‖ ^ α)
    {σ t : ℝ} (hσ : stageLeft (thresholdStop α T (nextLabelClock α χ φ)) n = (σ : WithTop ℝ))
    (hσt : σ < t) (htT : (t : WithTop ℝ) < T)
    (hstop : (t : WithTop ℝ) ≤ thresholdStop α T (nextLabelClock α χ φ) n)
    (hcap : t ≤ σ + trialDuration α n)
    (henergy : ∀ s ∈ Icc 0 t,
      let μ := ringMeasure α χ n
      let E := 2 * Real.pi * (∫ Y, ∫ Y', meridionalGreen (φ Y s) (φ Y' s) ∂μ ∂μ)
      ringClock (labelStrain (ringMeasure α χ) φ) n s ^ 4 * E ≤
        600 * initialR α n ^ (3 + α) * μ.real univ) :
    ∀ s ∈ Icc 0 t,
      let μ := ringMeasure α χ n
      let v := fun s' Y => transportedRingVelocity α χ (φ · s') (q s') n (meridionalEmbedding (φ Y s'))
      let F := fun s' => ∫ Y, angularMultiplier ((φ Y s').1 / (φ Y s').2) *
        (((φ Y s').2 * v s' Y 0 - (φ Y s').1 * v s' Y 2) / (φ Y s').2 ^ 2) ∂μ
      IntervalIntegrable F volume 0 s ∧ (∫ s' in (0 : ℝ)..s, |F s'|) / μ.real univ < 1e-13 := by
  have hI (b : ℝ) (hb : (b : WithTop ℝ) < T) : Icc 0 b ⊆ classicalTimes T :=
    fun _ hs => ⟨hs.1, (WithTop.coe_le_coe.mpr hs.2).trans_lt hb⟩
  have hleft : (0 : WithTop ℝ) ≤ stageLeft (thresholdStop α T (nextLabelClock α χ φ)) n := by
    cases n with
    | zero => exact le_rfl
    | succ i => exact thresholdStop_nonneg hT.le i
  have hσ₀ : 0 ≤ σ := WithTop.coe_le_coe.mp (hσ ▸ hleft)
  have hclock := euler_coarseClockStage_le_of_transport χ hp hα n hI (fun _ hs => hs)
    he hn hf ht hrep hq hσ₀ htT hσt hσ hstop hcap
  intro s hs
  exact euler_angular_self_stage χ hp hα n he hn hf (hI t htT) hs htT
    ((WithTop.coe_le_coe.mpr hs.2).trans hstop)
    (fun s' hs' => hrep s' (hI t htT hs'))
    (fun s' hs' => by
      obtain ⟨_, hc, hcompact, hodd, _⟩ := hq s' (hI t htT hs')
      exact ⟨hc, hcompact, hodd⟩)
    (fun s' hs' Y hY => ht s' (hI t htT hs') Y ⟨hY.1, hY.2.1⟩)
    (hclock t (right_mem_Icc.mpr (hσ₀.trans hσt.le))) henergy

/-- Stage durations admit a summable geometric bound uniform in the index. -/
theorem trialDuration_le_geometric {α : ℝ} (hp : 0 < α) (hα : α < 1 / 3) (n : ℕ) :
    trialDuration α n ≤ ((10 : ℝ) ^ 22 * lambda α) ^ 8 * (1 / 2 : ℝ) ^ n := by
  have hlambda := lambda_pos α hp hα
  have hbetalambda := beta_mul_lambda_ge α hp hα
  have hpow : 1 ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
  have hpoly : (2 : ℝ) ^ (n + 1) - 1 ≤ ((2 : ℝ) ^ n) ^ 2 := by
    rw [pow_succ]
    nlinarith [sq_nonneg ((2 : ℝ) ^ n - 1)]
  have hpoly₀ : 0 ≤ (2 : ℝ) ^ (n + 1) - 1 := by rw [pow_succ]; linarith
  have hpoly₈ : ((2 : ℝ) ^ (n + 1) - 1) ^ 8 ≤ (2 : ℝ) ^ (16 * n) := by
    have h := pow_le_pow_left₀ hpoly₀ hpoly 8
    rwa [← pow_mul, ← pow_mul, show n * (2 * 8) = 16 * n by omega] at h
  have hgap : (n : ℝ) ≤ (2 : ℝ) ^ n - 1 := by
    have h : (n : ℝ) + 1 ≤ (2 : ℝ) ^ n := by exact_mod_cast Nat.succ_le_of_lt n.lt_two_pow_self
    linarith
  have hexp : (2 : ℝ) ^ (17 * n) ≤ Real.exp (beta α * lambda α * ((2 : ℝ) ^ n - 1)) := by
    have htwo : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    apply (pow_le_pow_left₀ (by norm_num) htwo _).trans
    rw [← Real.exp_nat_mul, mul_one, Real.exp_le_exp]
    push_cast
    nlinarith [mul_nonneg (show 0 ≤ beta α * lambda α - 17 by linarith) (sub_nonneg.mpr hpow)]
  have hExpInv := inv_anti₀ (by positivity : 0 < (2 : ℝ) ^ (17 * n)) hexp
  rw [← Real.exp_neg] at hExpInv
  unfold trialDuration
  rw [← mul_assoc, mul_pow, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (mul_le_mul hpoly₈ hExpInv (Real.exp_pos _).le (by positivity)).trans_eq ?_
  rw [show 17 * n = 16 * n + n by omega, pow_add, mul_inv_rev, ← mul_assoc, mul_comm ((2 : ℝ) ^ (16 * n)),
    mul_assoc, mul_inv_cancel₀ (by positivity : (2 : ℝ) ^ (16 * n) ≠ 0), mul_one,
    ← inv_pow, one_div]

/-- Summability of the trial durations, including the initial stage. -/
theorem trialDuration_summable {α : ℝ} (hp : 0 < α) (hα : α < 1 / 3) :
    Summable (trialDuration α) :=
  (summable_geometric_two.mul_left (((10 : ℝ) ^ 22 * lambda α) ^ 8)).of_nonneg_of_le
    (fun n => by unfold trialDuration; positivity) (trialDuration_le_geometric hp hα)

/-- The completed stage durations and the current trial cap bound the elapsed
time independently of the index of the active stage. -/
theorem stage_time_le_trial_bound {α : ℝ} (hp : 0 < α) (hα : α < 1 / 3)
    {τ : ℕ → WithTop ℝ} {n : ℕ} {σ t : ℝ}
    (hprev : ∀ i < n, τ i ≤ stageLeft τ i + (trialDuration α i : WithTop ℝ))
    (hσ : stageLeft τ n = (σ : WithTop ℝ)) (hcap : t ≤ σ + trialDuration α n) :
    t ≤ 2 * ((10 : ℝ) ^ 22 * lambda α) ^ 8 := by
  have hleft (m : ℕ) (hm : m ≤ n) :
      stageLeft τ m ≤ ((∑ i ∈ Finset.range m, trialDuration α i : ℝ) : WithTop ℝ) := by
    induction m with
    | zero => simp [stageLeft]
    | succ m ih =>
      rw [Finset.sum_range_succ, WithTop.coe_add]
      exact (hprev m (Nat.lt_of_succ_le hm)).trans
        (add_le_add_left (ih (Nat.le_of_succ_le hm)) _)
  have hσsum := WithTop.coe_le_coe.mp (hσ ▸ hleft n le_rfl)
  calc
    t ≤ σ + trialDuration α n := hcap
    _ ≤ ∑ i ∈ Finset.range (n + 1), trialDuration α i := by
      rw [Finset.sum_range_succ]
      exact add_le_add_left hσsum _
    _ ≤ ∑ i ∈ Finset.range (n + 1), (((10 : ℝ) ^ 22 * lambda α) ^ 8 * (1 / 2 : ℝ) ^ i) :=
      Finset.sum_le_sum (fun i _ => trialDuration_le_geometric hp hα i)
    _ ≤ 2 * ((10 : ℝ) ^ 22 * lambda α) ^ 8 := by
      rw [← Finset.mul_sum, mul_comm 2]
      exact mul_le_mul_of_nonneg_left (sum_geometric_two_le _) (by positivity)

end
end EulerBlowup
