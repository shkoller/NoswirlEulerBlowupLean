import EulerBlowup.StageAngularApplication

/-! Induction through the stopping times, including coincident endpoints and
a terminal interval reaching the maximal classical time. -/
namespace EulerBlowup
open Real Set
noncomputable section

/-- The clock of any eligible index is at or below its threshold at the
right endpoint if the solution is still classical there. -/
theorem ThresholdClocks.log_le_at_or_before_stop {α s : ℝ} {T : WithTop ℝ}
    {J : ℝ → ℝ} {c : ℕ → ℝ → ℝ} (H : ThresholdClocks T J c) (hl : 0 < lambda α)
    {j i : ℕ} (hji : j ≤ i) (h0 : c i 0=1) (hs : 0≤s) (hT : (s:WithTop ℝ)<T)
    (hstop : (s:WithTop ℝ)≤thresholdStop α T c j) :
    -log (c i s) ≤ lambda α*((2:ℝ)^(i+1)-1) := by
  by_contra! h
  have hc := ((H.continuous i s hT).log (fun t (ht:t∈Icc 0 s) =>
    ((H.true_pos t ht.1 ((WithTop.coe_le_coe.mpr ht.2).trans_lt hT)).trans_le
      (H.true_le i t ht.1 ((WithTop.coe_le_coe.mpr ht.2).trans_lt hT))).ne')).neg
  have hstart : -log (c i 0) ≤ lambda α*((2:ℝ)^(i+1)-1) := by
    rw [h0,log_one,neg_zero]
    exact mul_nonneg hl.le (sub_nonneg.mpr (one_le_pow₀ (by norm_num)))
  obtain ⟨v,hv,heq⟩ := intermediate_value_Icc hs hc ⟨hstart,h.le⟩
  have hvs : v<s := lt_of_le_of_ne hv.2 (fun e => h.ne (e ▸ heq).symm)
  exact not_mem_thresholdHitTimes_before_stop ((WithTop.coe_lt_coe.mpr hvs).trans_le hstop)
    ⟨hv.1,(WithTop.coe_le_coe.mpr hv.2).trans_lt hT,i,hji,heq⟩

/-- A closed geometric bound P passes to the next index. The mass estimate Q
is needed only in the interior of the current time subinterval. The duration
of that interval follows from its own mass estimate. -/
theorem induct_stopping_intervals {T : WithTop ℝ} {τ : ℕ → WithTop ℝ} {δ : ℕ → ℝ}
    {P Q : ℕ → ℝ → Prop} (hτ₀ : ∀ n, 0≤τ n) (hend : ∀ n, τ n≤T)
    (hd : ∀ n, 0 ≤ δ n) (hinit : P 0 0) (hnext : ∀ n s, P n s → P (n+1) s)
    (hlocal : ∀ n (σ b : ℝ), stageLeft τ n=(σ:WithTop ℝ) → σ<b → (b:WithTop ℝ)<T →
      (b:WithTop ℝ)≤τ n → b≤σ+δ n →
      (∀ i<n, τ i ≤ stageLeft τ i + (δ i : WithTop ℝ)) →
      (∀ i<n, ∀ s:ℝ, 0≤s → (s:WithTop ℝ)<T → (s:WithTop ℝ)≤τ i → P i s) →
      P n b ∧ Q n b)
    (hstop : ∀ n (σ : ℝ), stageLeft τ n=(σ:WithTop ℝ) → 0≤σ → (σ:WithTop ℝ)<T →
      (∀ x:ℝ, σ<x → (x:WithTop ℝ)<τ n → x<σ+δ n → Q n x) →
      τ n ≤ ((σ+δ n:ℝ):WithTop ℝ)) :
    ∀ n, (τ n ≤ stageLeft τ n + (δ n : WithTop ℝ)) ∧
      (∀ s:ℝ, 0≤s → (s:WithTop ℝ)<T → (s:WithTop ℝ)≤τ n → P n s) ∧
      (∀ s:ℝ, stageLeft τ n < (s:WithTop ℝ) → (s:WithTop ℝ)<τ n → Q n s) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hl₀ : (0:WithTop ℝ)≤stageLeft τ n := by cases n with
      | zero => exact le_rfl
      | succ i => exact hτ₀ i
    have hp (i) (hi:i<n) := (ih i hi).2.1
    have hc (i) (hi:i<n) := (ih i hi).1
    have trial (σ b : ℝ) (e : stageLeft τ n=(σ:WithTop ℝ)) (hs : σ<b)
        (hT : (b:WithTop ℝ)<T) (hb : (b:WithTop ℝ)≤τ n) (hδ : b≤σ+δ n) :=
      hlocal n σ b e hs hT hb hδ hc hp
    have duration : τ n ≤ stageLeft τ n + (δ n : WithTop ℝ) := by
      by_cases hl : stageLeft τ n < T
      · obtain ⟨σ,e⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt hl)
        rw [←e,←WithTop.coe_add]
        exact hstop n σ e.symm (WithTop.coe_le_coe.mp (e ▸ hl₀)) (e ▸ hl)
          (fun x hσ hx hδ => (trial σ x e.symm hσ (hx.trans_le (hend n)) hx.le hδ.le).2)
      · exact (hend n).trans ((le_of_not_gt hl).trans
          (le_add_of_nonneg_right (WithTop.coe_nonneg.mpr (hd n))))
    have now (s : ℝ) (hl : stageLeft τ n<(s:WithTop ℝ)) (hT : (s:WithTop ℝ)<T)
        (hs : (s:WithTop ℝ)≤τ n) : P n s ∧ Q n s := by
      obtain ⟨σ,e⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt hl)
      apply trial σ s e.symm (WithTop.coe_lt_coe.mp (e ▸ hl)) hT hs
      have hcap := hs.trans duration
      rw [←e,←WithTop.coe_add] at hcap
      exact WithTop.coe_le_coe.mp hcap
    refine ⟨duration,?_,fun s hl hs => (now s hl (hs.trans_le (hend n)) hs.le).2⟩
    intro s hs hT he
    by_cases hl : stageLeft τ n < (s:WithTop ℝ)
    · exact (now s hl hT he).1
    · have hbefore := le_of_not_gt hl
      cases n with
      | zero =>
        have eq : s=0 := le_antisymm (WithTop.coe_le_coe.mp hbefore) hs
        simpa only [eq] using hinit
      | succ i => exact hnext i s (hp i (Nat.lt_succ_self i) s hs hT hbefore)

end
end EulerBlowup
