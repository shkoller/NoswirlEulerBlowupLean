import EulerBlowup.Coverage
import Mathlib.Topology.Order.Compact

/-! # First threshold times

Index `i` denotes manuscript index `i + 1`. In particular `clock l` is
`J_{l+2}` and its logarithmic threshold is `lambda α * (2^(l+1)-1)`.
-/

namespace EulerBlowup

open Set
open scoped Topology

/-- The times when at least one index at or above `i` attains its threshold. -/
def thresholdHitTimes (α : ℝ) (T : WithTop ℝ) (clock : ℕ → ℝ → ℝ) (i : ℕ) : Set ℝ :=
  {s | 0 ≤ s ∧ (s : WithTop ℝ) < T ∧
    ∃ l : ℕ, i ≤ l ∧ -Real.log (clock l s) = lambda α * ((2 : ℝ) ^ (l + 1) - 1)}

/-- The stopping time in Definition 4.1. An empty hit set has stopping time
equal to the maximal time, which may be infinite. -/
noncomputable def thresholdStop (α : ℝ) (T : WithTop ℝ) (clock : ℕ → ℝ → ℝ)
    (i : ℕ) : WithTop ℝ := by
  classical
  exact if (thresholdHitTimes α T clock i).Nonempty then
    ((sInf (thresholdHitTimes α T clock i) : ℝ) : WithTop ℝ) else T

variable {α : ℝ} {T : WithTop ℝ} {J : ℝ → ℝ} {clock : ℕ → ℝ → ℝ}

private theorem thresholdHitTimes_bddBelow (i : ℕ) :
    BddBelow (thresholdHitTimes α T clock i) :=
  ⟨0, fun _ hs => hs.1⟩

theorem thresholdStop_le_of_mem {i : ℕ} {s : ℝ} (hs : s ∈ thresholdHitTimes α T clock i) :
    thresholdStop α T clock i ≤ (s : WithTop ℝ) := by
  classical
  rw [thresholdStop, if_pos ⟨s, hs⟩]
  exact WithTop.coe_le_coe.mpr (csInf_le (thresholdHitTimes_bddBelow i) hs)

theorem thresholdStop_lt_iff {i : ℕ} :
    thresholdStop α T clock i < T ↔ (thresholdHitTimes α T clock i).Nonempty := by
  classical
  constructor
  · intro h
    by_contra hn
    rw [thresholdStop, if_neg hn] at h
    exact (lt_irrefl T) h
  · rintro ⟨s, hs⟩
    exact (thresholdStop_le_of_mem hs).trans_lt hs.2.1

theorem thresholdStop_le (i : ℕ) : thresholdStop α T clock i ≤ T := by
  classical
  by_cases h : (thresholdHitTimes α T clock i).Nonempty
  · exact (thresholdStop_lt_iff.mpr h).le
  · simp [thresholdStop, h]

theorem thresholdStop_nonneg (hT : 0 ≤ T) (i : ℕ) : 0 ≤ thresholdStop α T clock i := by
  classical
  by_cases h : (thresholdHitTimes α T clock i).Nonempty
  · rw [thresholdStop, if_pos h]
    exact WithTop.coe_le_coe.mpr (le_csInf h fun _ hs => hs.1)
  · simpa only [thresholdStop, if_neg h] using hT

theorem thresholdStop_mono : Monotone (thresholdStop α T clock) := by
  classical
  intro i j hij
  by_cases hj : (thresholdHitTimes α T clock j).Nonempty
  · have hsub : thresholdHitTimes α T clock j ⊆ thresholdHitTimes α T clock i := by
      rintro s ⟨hs₀, hsT, l, hjl, hh⟩
      exact ⟨hs₀, hsT, l, hij.trans hjl, hh⟩
    rw [thresholdStop, if_pos (hj.mono hsub), thresholdStop, if_pos hj]
    exact WithTop.coe_le_coe.mpr (csInf_le_csInf (thresholdHitTimes_bddBelow i) hj hsub)
  · rw [show thresholdStop α T clock j = T by simp [thresholdStop, hj]]
    exact thresholdStop_le i

theorem not_mem_thresholdHitTimes_before_stop {i : ℕ} {s : ℝ}
    (hs : (s : WithTop ℝ) < thresholdStop α T clock i) :
    s ∉ thresholdHitTimes α T clock i :=
  fun hh => (not_lt_of_ge (thresholdStop_le_of_mem hh)) hs

/-- Clock properties on the real times before `T`. Continuity is required
only on the compact subintervals `[0,b]` with `b < T`. -/
structure ThresholdClocks (T : WithTop ℝ) (J : ℝ → ℝ) (clock : ℕ → ℝ → ℝ) : Prop where
  continuous : ∀ l (b : ℝ), (b : WithTop ℝ) < T → ContinuousOn (clock l) (Icc 0 b)
  true_pos : ∀ (s : ℝ), 0 ≤ s → (s : WithTop ℝ) < T → 0 < J s
  true_le : ∀ l (s : ℝ), 0 ≤ s → (s : WithTop ℝ) < T → J s ≤ clock l s
  true_antitone : ∀ (s b : ℝ), 0 ≤ s → s ≤ b → (b : WithTop ℝ) < T → J b ≤ J s

namespace ThresholdClocks

variable (H : ThresholdClocks T J clock)
include H

/-- Every threshold attained by time `b` is bounded by the full clock at `b`. -/
theorem threshold_bound {b s : ℝ} {l : ℕ} (hb : (b : WithTop ℝ) < T) (hs : s ∈ Icc 0 b)
    (hhit : -Real.log (clock l s) = lambda α * ((2 : ℝ) ^ (l + 1) - 1)) :
    lambda α * ((2 : ℝ) ^ (l + 1) - 1) ≤ -Real.log (J b) := by
  have hsT := (WithTop.coe_le_coe.mpr hs.2).trans_lt hb
  have hJle := (H.true_antitone s b hs.1 hs.2 hb).trans (H.true_le l s hs.1 hsT)
  rw [← hhit]
  exact neg_le_neg (Real.log_le_log (H.true_pos b (hs.1.trans hs.2) hb) hJle)

/-- Only finitely many indices can attain their thresholds on `[0,b]`. -/
theorem threshold_indices_finite (hLambda : 0 < lambda α) {b : ℝ} (hb : (b : WithTop ℝ) < T) :
    Set.Finite {l : ℕ | ∃ s ∈ Icc 0 b,
      -Real.log (clock l s) = lambda α * ((2 : ℝ) ^ (l + 1) - 1)} := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (1 + (-Real.log (J b)) / lambda α)
    (show (1 : ℝ) < 2 by norm_num)
  apply (Set.finite_lt_nat n).subset
  rintro l ⟨s, hs, hhit⟩
  change l < n
  apply lt_of_not_ge
  intro hnl
  have hpow : (2 : ℝ) ^ n ≤ 2 ^ (l + 1) :=
    pow_le_pow_right₀ (by norm_num) (hnl.trans (Nat.le_succ l))
  have hbound : (2 : ℝ) ^ (l + 1) - 1 ≤ -Real.log (J b) / lambda α := by
    rw [le_div_iff₀ hLambda, mul_comm]
    exact H.threshold_bound hb hs hhit
  linarith

/-- On a compact time interval, the hit set is a finite union of closed
level sets of the logarithmic clocks. -/
theorem isCompact_hitTimes_inter (hLambda : 0 < lambda α) {b : ℝ}
    (hb : (b : WithTop ℝ) < T) (i : ℕ) :
    IsCompact (thresholdHitTimes α T clock i ∩ Icc 0 b) := by
  let indices : Set ℕ := {l | i ≤ l ∧ ∃ s ∈ Icc 0 b,
    -Real.log (clock l s) = lambda α * ((2 : ℝ) ^ (l + 1) - 1)}
  let level (l : ℕ) : Set ℝ :=
    Icc 0 b ∩ (fun x => -Real.log (clock l x)) ⁻¹' {lambda α * ((2 : ℝ) ^ (l + 1) - 1)}
  have hfinite : indices.Finite := (H.threshold_indices_finite hLambda hb).subset fun _ hl => hl.2
  have hcompact (l : ℕ) : IsCompact (level l) := by
    have hlog : ContinuousOn (fun x => -Real.log (clock l x)) (Icc 0 b) := by
      apply ContinuousOn.neg
      apply (H.continuous l b hb).log
      intro x hx
      have hxT := (WithTop.coe_le_coe.mpr hx.2).trans_lt hb
      exact ((H.true_pos x hx.1 hxT).trans_le (H.true_le l x hx.1 hxT)).ne'
    exact isCompact_Icc.of_isClosed_subset
      (hlog.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  have heq : thresholdHitTimes α T clock i ∩ Icc 0 b = ⋃ l ∈ indices, level l := by
    ext x
    constructor
    · rintro ⟨⟨_, _, l, hil, hhit⟩, hx⟩
      exact mem_iUnion₂.mpr ⟨l, ⟨hil, x, hx, hhit⟩, hx, mem_singleton_iff.mpr hhit⟩
    · intro hx
      obtain ⟨l, hl, hxl, hhit⟩ := mem_iUnion₂.mp hx
      exact ⟨⟨hxl.1, (WithTop.coe_le_coe.mpr hxl.2).trans_lt hb, l, hl.1,
        mem_singleton_iff.mp hhit⟩, hxl⟩
  rw [heq]
  exact hfinite.isCompact_biUnion fun l _ => hcompact l

/-- A stopping time strictly before the maximal time is itself a hit time. -/
theorem thresholdStop_attains (hLambda : 0 < lambda α) {i : ℕ}
    (hi : thresholdStop α T clock i < T) :
    ∃ x ∈ thresholdHitTimes α T clock i, thresholdStop α T clock i = (x : WithTop ℝ) := by
  classical
  have hnonempty := thresholdStop_lt_iff.mp hi
  obtain ⟨b, hb⟩ := thresholdStop_lt_iff.mp hi
  let hits := thresholdHitTimes α T clock i
  let short := hits ∩ Icc 0 b
  have hshort : sInf short ∈ short :=
    (H.isCompact_hitTimes_inter hLambda hb.2.1 i).sInf_mem ⟨b, hb, hb.1, le_rfl⟩
  have hleast (x : ℝ) (hx : x ∈ hits) : sInf short ≤ x := by
    by_cases hxb : x ≤ b
    · exact csInf_le ((thresholdHitTimes_bddBelow i).mono inter_subset_left) ⟨hx, hx.1, hxb⟩
    · exact hshort.2.2.trans (le_of_not_ge hxb)
  have hinf : sInf hits = sInf short :=
    le_antisymm (csInf_le (thresholdHitTimes_bddBelow i) hshort.1) (le_csInf hnonempty hleast)
  exact ⟨sInf short, hshort.1, by rw [thresholdStop, if_pos hnonempty, ← hinf]⟩

private theorem continuousOn_before_end (l : ℕ) :
    ContinuousOn (clock l) {x : ℝ | 0 ≤ x ∧ (x : WithTop ℝ) < T} := by
  intro x hx
  obtain ⟨b', hxb, hb'⟩ := exists_between hx.2
  obtain ⟨b, rfl⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt hb')
  have hxb' := WithTop.coe_lt_coe.mp hxb
  apply (H.continuous l b hb' x ⟨hx.1, hxb'.le⟩).mono_of_mem_nhdsWithin
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hxb')] with y hy hyb
  exact ⟨hy.1, hyb.le⟩

/-- An index cannot exceed its threshold before the first hit. At zero its
clock is one, so continuity would give an earlier time of equality. -/
theorem log_lt_before_stop (hLambda : 0 < lambda α) {i l : ℕ} (hil : i ≤ l)
    (hinit : clock l 0 = 1) {s : ℝ} (hs : 0 ≤ s)
    (hr : (s : WithTop ℝ) < thresholdStop α T clock i) :
    -Real.log (clock l s) < lambda α * ((2:ℝ)^(l+1)-1) := by
  have hsT := hr.trans_le (thresholdStop_le i)
  have hc : ContinuousOn (fun t => -Real.log (clock l t)) (Icc 0 s) := by
    apply ContinuousOn.neg
    apply (H.continuous l s hsT).log
    intro x hx
    have hxT := (WithTop.coe_le_coe.mpr hx.2).trans_lt hsT
    exact ((H.true_pos x hx.1 hxT).trans_le (H.true_le l x hx.1 hxT)).ne'
  by_contra! h
  have h₀ : -Real.log (clock l 0) ≤ lambda α * ((2:ℝ)^(l+1)-1) := by
    rw [hinit, Real.log_one, neg_zero]
    exact mul_nonneg hLambda.le (sub_nonneg.mpr (one_le_pow₀ (by norm_num)))
  obtain ⟨x, hx, hhit⟩ := intermediate_value_Icc hs hc ⟨h₀,h⟩
  exact not_mem_thresholdHitTimes_before_stop ((WithTop.coe_le_coe.mpr hx.2).trans_lt hr)
    ⟨hx.1, (WithTop.coe_le_coe.mpr hx.2).trans_lt hsT, l, hil, hhit⟩

/-- At the beginning of an interval of positive length, only the preceding
index can have reached its threshold. -/
theorem previous_clock_at_stop (hLambda : 0 < lambda α) {i : ℕ}
    (h : thresholdStop α T clock i < thresholdStop α T clock (i+1)) :
    ∃ x : ℝ, 0 ≤ x ∧ thresholdStop α T clock i = (x : WithTop ℝ) ∧
      -Real.log (clock i x) = lambda α * ((2:ℝ)^(i+1)-1) := by
  obtain ⟨x, ⟨hx,hxT,l,hil,hhit⟩,heq⟩ := H.thresholdStop_attains hLambda
    (h.trans_le (thresholdStop_le (i+1)))
  have hl : l = i := by
    by_contra hn
    have hsub : x ∈ thresholdHitTimes α T clock (i+1) := ⟨hx,hxT,l,by omega,hhit⟩
    exact (not_lt_of_ge (thresholdStop_le_of_mem hsub)) (heq ▸ h)
  exact ⟨x,hx,heq,hl ▸ hhit⟩

/-- Form the stopping-clock data for Proposition 6.3 using the first
threshold times of Definition 4.1. -/
noncomputable def toStoppingClocks {β₀ : ℝ} (hT : 0 ≤ T) (hLambda : 0 < lambda α)
    (hd : ∀ i (x : ℝ), 0 ≤ x → (x : WithTop ℝ) < T →
      stageLeft (thresholdStop α T clock) i < (x : WithTop ℝ) →
      (x : WithTop ℝ) < thresholdStop α T clock i →
      DifferentiableAt ℝ (fun y => clock i y ^ β₀) x)
    (hnext : ∀ i (x : ℝ), 0 ≤ x → (x : WithTop ℝ) < T → clock (i + 1) x ≤ clock i x)
    (hinitial : clock 0 0 = 1) : StoppingClocks α β₀ T J where
  right := thresholdStop α T clock
  clock := clock
  right_nonneg := thresholdStop_nonneg hT 0
  right_mono := thresholdStop_mono
  attains := by
    intro i hi
    obtain ⟨x, ⟨hx, _, l, hil, hh⟩, hright⟩ := H.thresholdStop_attains hLambda hi
    exact ⟨l, x, hil, hx, hright, hh⟩
  continuous := by
    intro i
    apply ((H.continuousOn_before_end i).mono fun _ hx => ⟨hx.1, hx.2.1⟩).rpow_const
    intro x hx
    exact Or.inl ((H.true_pos x hx.1 hx.2.1).trans_le (H.true_le i x hx.1 hx.2.1)).ne'
  differentiable := hd
  clock_next_le := hnext
  true_pos := H.true_pos
  true_le := H.true_le
  true_antitone := H.true_antitone
  initial := hinitial

end ThresholdClocks

end EulerBlowup
