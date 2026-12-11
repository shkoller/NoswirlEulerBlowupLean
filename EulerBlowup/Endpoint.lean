import EulerBlowup.StoppingTime

/-! The all-threshold branch of Proposition 6.3. The finite endpoint is
approached from below; the value of the flow at the endpoint is never used. -/

namespace EulerBlowup.ThresholdClocks

open Filter Set
open scoped Topology

theorem tendsto_zero_of_all_thresholds {α T : ℝ} {J : ℝ → ℝ} {clock : ℕ → ℝ → ℝ}
    (P : ThresholdClocks (T : WithTop ℝ) J clock) (hT : 0 < T)
    (hLambda : 0 < lambda α) (hhit : ∀ i, thresholdStop α (T : WithTop ℝ) clock i < T) :
    Tendsto J (𝓝[<] T) (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    filter_upwards [Ioo_mem_nhdsLT hT] with t ht
    exact ha.trans (P.true_pos t ht.1.le (WithTop.coe_lt_coe.mpr ht.2))
  · intro ε hε
    obtain ⟨i, hi⟩ := pow_unbounded_of_one_lt (1 + (-Real.log ε) / lambda α)
      (by norm_num : (1:ℝ) < 2)
    obtain ⟨x, ⟨hx₀,hxT,l,hil,heq⟩⟩ := thresholdStop_lt_iff.mp (hhit i)
    have hlog := P.threshold_bound hxT (show x ∈ Icc 0 x from ⟨hx₀,le_rfl⟩) heq
    have hpow : (2:ℝ)^i ≤ 2^(l+1) := pow_le_pow_right₀ (by norm_num) (hil.trans (Nat.le_succ l))
    have hth : -Real.log ε < lambda α * ((2:ℝ)^(l+1)-1) := by
      have hdiv : (-Real.log ε) / lambda α < (2:ℝ)^(l+1)-1 := by linarith
      simpa only [mul_comm] using (div_lt_iff₀ hLambda).mp hdiv
    have hxε : J x < ε := (Real.log_lt_log_iff
      (P.true_pos x hx₀ hxT) hε).mp (by linarith)
    filter_upwards [Ioo_mem_nhdsLT (WithTop.coe_lt_coe.mp hxT)] with t ht
    exact (P.true_antitone x t hx₀ ht.1.le (WithTop.coe_lt_coe.mpr ht.2)).trans_lt hxε

end EulerBlowup.ThresholdClocks
