import EulerBlowup.Scales
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-! The meridional vorticity and ring labels with `n = j - 1`. -/

namespace EulerBlowup

open Filter Topology
open scoped ContDiff

noncomputable section

/-- The smooth cutoff function prescribed in the initial datum. -/
structure RingCutoff where
  toFun : ℝ → ℝ
  smooth : ContDiff ℝ ∞ toFun
  tsupport_subset : tsupport toFun ⊆ Set.Ioo 1 2
  nonneg : ∀ x, 0 ≤ toFun x
  le_one : ∀ x, toFun x ≤ 1
  eq_one_on_core : ∀ ⦃x⦄, x ∈ Set.Icc (5 / 4 : ℝ) (7 / 4) → toFun x = 1

theorem RingCutoff.hasCompactSupport (χ : RingCutoff) : HasCompactSupport χ.toFun :=
  isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (χ.tsupport_subset.trans Set.Ioo_subset_Icc_self)

/-- The upper meridional label set `𝒜_j`. -/
def upperRing (α : ℝ) (χ : RingCutoff) (n : ℕ) : Set (ℝ × ℝ) :=
  {Y | 0 < Y.1 ∧ 0 < Y.2 ∧ Y.1 / initialR α n ∈ tsupport χ.toFun ∧
    Y.2 / initialZ α n ∈ tsupport χ.toFun}

/-- The reflection of `𝒜_j` across the plane `Z = 0`. -/
def reflectedRing (α : ℝ) (χ : RingCutoff) (n : ℕ) : Set (ℝ × ℝ) :=
  {Y | (Y.1, -Y.2) ∈ upperRing α χ n}

def upperVorticity (α : ℝ) (χ : RingCutoff) (R Z : ℝ) : ℝ :=
  -(R ^ α) * (∑' n : ℕ, χ.toFun (R / initialR α n) * χ.toFun (Z / initialZ α n))

/-- The odd extension of the datum, with zero value where `RZ = 0`. -/
def initialVorticity (α : ℝ) (χ : RingCutoff) (R Z : ℝ) : ℝ :=
  if 0 < R ∧ 0 < Z then upperVorticity α χ R Z
  else if 0 < R ∧ Z < 0 then -upperVorticity α χ R (-Z)
  else 0

theorem initialVorticity_of_pos (α : ℝ) (χ : RingCutoff) {R Z : ℝ}
    (hR : 0 < R) (hZ : 0 < Z) : initialVorticity α χ R Z = upperVorticity α χ R Z := by
  simp [initialVorticity, hR, hZ]

@[simp] theorem initialVorticity_radial_zero (α : ℝ) (χ : RingCutoff) (Z : ℝ) :
    initialVorticity α χ 0 Z = 0 := by
  simp [initialVorticity]

@[simp] theorem initialVorticity_axial_zero (α : ℝ) (χ : RingCutoff) (R : ℝ) :
    initialVorticity α χ R 0 = 0 := by
  simp [initialVorticity]

theorem initialVorticity_odd (α : ℝ) (χ : RingCutoff) (R Z : ℝ) :
    initialVorticity α χ R (-Z) = -initialVorticity α χ R Z := by
  by_cases hR : 0 < R
  · rcases lt_trichotomy Z 0 with hZ | rfl | hZ
    · simp [initialVorticity, hR, hZ, not_lt_of_gt hZ]
    · simp
    · simp [initialVorticity, hR, hZ, not_lt_of_gt hZ]
  · simp [initialVorticity, hR]

theorem upperRing_axial_bounds {α : ℝ} {χ : RingCutoff} {n : ℕ} {Y : ℝ × ℝ}
    (hY : Y ∈ upperRing α χ n) : initialZ α n < Y.2 ∧ Y.2 < 2 * initialZ α n := by
  have h := χ.tsupport_subset hY.2.2.2
  have hz := initialZ_pos α n
  exact ⟨by simpa using (lt_div_iff₀ hz).mp h.1, (div_lt_iff₀ hz).mp h.2⟩

theorem initialZ_separation_of_lt (α : ℝ) (hα_pos : 0 < α) (hα : α < 1 / 3)
    {m n : ℕ} (hmn : m < n) : 2 * initialZ α n < initialZ α m / 4 := by
  have decreasing : StrictAnti (initialZ α) := strictAnti_nat_of_succ_lt fun k => by
    linarith only [two_mul_initialZ_succ_lt α hα_pos hα k, initialZ_pos α (k + 1)]
  have hle := decreasing.antitone (Nat.succ_le_of_lt hmn)
  linarith only [hle, two_mul_initialZ_succ_lt_quarter α hα_pos hα m]

theorem upperRing_pairwiseDisjoint (α : ℝ) (χ : RingCutoff)
    (hα_pos : 0 < α) (hα : α < 1 / 3) :
    Pairwise (fun m n => Disjoint (upperRing α χ m) (upperRing α χ n)) := by
  have ordered (m n : ℕ) (hmn : m < n) : Disjoint (upperRing α χ m) (upperRing α χ n) := by
    rw [Set.disjoint_left]
    intro Y hm hn
    linarith only [(upperRing_axial_bounds hm).1, (upperRing_axial_bounds hn).2,
      initialZ_separation_of_lt α hα_pos hα hmn, initialZ_pos α m]
  intro m n hmn
  rcases lt_or_gt_of_ne hmn with h | h
  · exact ordered m n h
  · exact (ordered n m h).symm

theorem upperRing_disjoint_reflectedRing (α : ℝ) (χ : RingCutoff) (m n : ℕ) :
    Disjoint (upperRing α χ m) (reflectedRing α χ n) := by
  rw [Set.disjoint_left]
  intro Y hY hY_reflected
  have hz : 0 < Y.2 := hY.2.1
  have hz_reflected : 0 < -Y.2 := hY_reflected.2.1
  linarith only [hz, hz_reflected]

theorem reflectedRing_pairwiseDisjoint (α : ℝ) (χ : RingCutoff)
    (hα_pos : 0 < α) (hα : α < 1 / 3) :
    Pairwise (fun m n => Disjoint (reflectedRing α χ m) (reflectedRing α χ n)) := by
  intro m n hmn
  rw [Set.disjoint_left]
  intro Y hm hn
  exact Set.disjoint_left.mp (upperRing_pairwiseDisjoint α χ hα_pos hα hmn) hm hn

theorem ringPair_pairwiseDisjoint (α : ℝ) (χ : RingCutoff)
    (hα_pos : 0 < α) (hα : α < 1 / 3) : Pairwise (fun m n =>
    Disjoint (upperRing α χ m ∪ reflectedRing α χ m) (upperRing α χ n ∪ reflectedRing α χ n)) := by
  intro m n hmn
  exact Set.disjoint_union_left.mpr ⟨
    Set.disjoint_union_right.mpr ⟨upperRing_pairwiseDisjoint α χ hα_pos hα hmn,
      upperRing_disjoint_reflectedRing α χ m n⟩,
    Set.disjoint_union_right.mpr ⟨(upperRing_disjoint_reflectedRing α χ n m).symm,
      reflectedRing_pairwiseDisjoint α χ hα_pos hα hmn⟩⟩

private theorem ringTerm_zero_of_not_mem {α : ℝ} {χ : RingCutoff} {n : ℕ} {R Z : ℝ}
    (hR : 0 < R) (hZ : 0 < Z) (h : (R, Z) ∉ upperRing α χ n) :
    χ.toFun (R / initialR α n) * χ.toFun (Z / initialZ α n) = 0 := by
  by_contra hterm
  have hR_nonzero : χ.toFun (R / initialR α n) ≠ 0 := fun heq => hterm (by rw [heq, zero_mul])
  have hZ_nonzero : χ.toFun (Z / initialZ α n) ≠ 0 := fun heq => hterm (by rw [heq, mul_zero])
  exact h ⟨hR, hZ, subset_tsupport _ hR_nonzero, subset_tsupport _ hZ_nonzero⟩

/-- All other summands vanish even when the label lies on the support boundary. -/
theorem ringTerms_hasSum_on_upperRing {α : ℝ} {χ : RingCutoff}
    (hα_pos : 0 < α) (hα : α < 1 / 3) {n : ℕ} {R Z : ℝ}
    (hY : (R, Z) ∈ upperRing α χ n) :
    HasSum (fun m : ℕ => χ.toFun (R / initialR α m) * χ.toFun (Z / initialZ α m))
      (χ.toFun (R / initialR α n) * χ.toFun (Z / initialZ α n)) := by
  refine hasSum_single n fun m hmn => ringTerm_zero_of_not_mem hY.1 hY.2.1 ?_
  exact Set.disjoint_left.mp (upperRing_pairwiseDisjoint α χ hα_pos hα hmn.symm) hY

theorem initialVorticity_on_upperRing {α : ℝ} {χ : RingCutoff}
    (hα_pos : 0 < α) (hα : α < 1 / 3) {n : ℕ} {R Z : ℝ}
    (hY : (R, Z) ∈ upperRing α χ n) : initialVorticity α χ R Z =
      -(R ^ α) * (χ.toFun (R / initialR α n) * χ.toFun (Z / initialZ α n)) := by
  rw [initialVorticity_of_pos α χ hY.1 hY.2.1, upperVorticity,
    (ringTerms_hasSum_on_upperRing hα_pos hα hY).tsum_eq]

theorem initialVorticity_on_reflectedRing {α : ℝ} {χ : RingCutoff}
    (hα_pos : 0 < α) (hα : α < 1 / 3) {n : ℕ} {R Z : ℝ}
    (hY : (R, Z) ∈ reflectedRing α χ n) : initialVorticity α χ R Z =
      R ^ α * (χ.toFun (R / initialR α n) * χ.toFun (-Z / initialZ α n)) := by
  rw [← neg_neg Z, initialVorticity_odd, initialVorticity_on_upperRing hα_pos hα hY]
  simp

theorem ringTerms_hasSum_off_upperRings {α : ℝ} {χ : RingCutoff} {R Z : ℝ}
    (hR : 0 < R) (hZ : 0 < Z) (h : ∀ n, (R, Z) ∉ upperRing α χ n) :
    HasSum (fun n : ℕ => χ.toFun (R / initialR α n) * χ.toFun (Z / initialZ α n)) 0 := by
  simpa only [ringTerm_zero_of_not_mem hR hZ (h _)] using
    (hasSum_zero : HasSum (fun _ : ℕ => (0 : ℝ)) 0)

theorem initialVorticity_zero_off_rings {α : ℝ} {χ : RingCutoff} {R Z : ℝ}
    (h : ∀ n, (R, Z) ∉ upperRing α χ n ∪ reflectedRing α χ n) :
    initialVorticity α χ R Z = 0 := by
  by_cases hR : 0 < R
  · rcases lt_trichotomy Z 0 with hZ | rfl | hZ
    · rw [← neg_neg Z, initialVorticity_odd, initialVorticity_of_pos α χ hR (neg_pos.mpr hZ)]
      have hnone (n : ℕ) : (R, -Z) ∉ upperRing α χ n := fun hn => h n (Or.inr hn)
      simp [upperVorticity, (ringTerms_hasSum_off_upperRings hR (neg_pos.mpr hZ) hnone).tsum_eq]
    · simp
    · rw [initialVorticity_of_pos α χ hR hZ]
      have hnone (n : ℕ) : (R, Z) ∉ upperRing α χ n := fun hn => h n (Or.inl hn)
      simp [upperVorticity, (ringTerms_hasSum_off_upperRings hR hZ hnone).tsum_eq]
  · simp [initialVorticity, hR]

theorem initialVorticity_on_core {α : ℝ} {χ : RingCutoff}
    (hα_pos : 0 < α) (hα : α < 1 / 3) {n : ℕ} {R Z : ℝ}
    (hR : R / initialR α n ∈ Set.Icc (5 / 4 : ℝ) (7 / 4))
    (hZ : Z / initialZ α n ∈ Set.Icc (5 / 4 : ℝ) (7 / 4)) :
    initialVorticity α χ R Z = -(R ^ α) := by
  have hR_pos := (div_pos_iff_of_pos_right (initialR_pos α hα_pos hα n)).mp
    (lt_of_lt_of_le (by norm_num) hR.1)
  have hZ_pos := (div_pos_iff_of_pos_right (initialZ_pos α n)).mp
    (lt_of_lt_of_le (by norm_num) hZ.1)
  have hR_one := χ.eq_one_on_core hR
  have hZ_one := χ.eq_one_on_core hZ
  have hY : (R, Z) ∈ upperRing α χ n := ⟨hR_pos, hZ_pos,
    subset_tsupport _ (by simp [Function.mem_support, hR_one]),
    subset_tsupport _ (by simp [Function.mem_support, hZ_one])⟩
  simp [initialVorticity_on_upperRing hα_pos hα hY, hR_one, hZ_one]

theorem initialZ_le_geometric (α : ℝ) (hα_pos : 0 < α) (hα : α < 1 / 3)
    (n : ℕ) : initialZ α n ≤ (1 / 2 : ℝ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    linarith only [ih, two_mul_initialZ_succ_lt α hα_pos hα n]

theorem initialR_le_initialZ (α : ℝ) (hα_pos : 0 < α) (hα : α < 1 / 3)
    (n : ℕ) : initialR α n ≤ initialZ α n := by
  have h_lambda := lambda_pos α hα_pos hα
  have hβ : beta α ≤ 1 := by
    unfold beta
    linarith only [hα_pos]
  have h_lambda_ge : 1 ≤ lambda α := by
    have h := mul_le_of_le_one_left h_lambda.le hβ
    linarith only [h, beta_mul_lambda_ge α hα_pos hα]
  have hpow : 1 ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
  have hpow_succ : 1 ≤ (2 : ℝ) ^ (n + 1) - 1 := by
    rw [pow_succ]
    linarith only [hpow]
  have hden : 1 ≤ ((10 : ℝ) ^ 22 * lambda α * ((2 : ℝ) ^ (n + 1) - 1)) ^ 2 :=
    one_le_pow₀ (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) h_lambda_ge) hpow_succ)
  have hexp : Real.exp (-(3 * lambda α) * ((2 : ℝ) ^ n - 1)) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (sub_nonneg.mpr hpow)
  unfold initialR
  have hZ := initialZ_pos α n
  exact (div_le_self (by positivity) hden).trans (mul_le_of_le_one_right hZ.le hexp)

theorem initialZ_tendsto_zero (α : ℝ) (hα_pos : 0 < α) (hα : α < 1 / 3) :
    Tendsto (initialZ α) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num))
    (fun n => (initialZ_pos α n).le) (initialZ_le_geometric α hα_pos hα)

theorem initialR_tendsto_zero (α : ℝ) (hα_pos : 0 < α) (hα : α < 1 / 3) :
    Tendsto (initialR α) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (initialZ_tendsto_zero α hα_pos hα)
    (fun n => (initialR_pos α hα_pos hα n).le) (initialR_le_initialZ α hα_pos hα)

/-- The positive specific vorticity diverges along the lower corner of each core. -/
theorem specificVorticity_on_core_tendsto_atTop (α : ℝ) (χ : RingCutoff)
    (hα_pos : 0 < α) (hα : α < 1 / 3) :
    Tendsto (fun n : ℕ => -initialVorticity α χ ((5 / 4) * initialR α n)
      ((5 / 4) * initialZ α n) / ((5 / 4) * initialR α n)) atTop atTop := by
  let r (n : ℕ) := (5 / 4 : ℝ) * initialR α n
  let z (n : ℕ) := (5 / 4 : ℝ) * initialZ α n
  change Tendsto (fun n => -initialVorticity α χ (r n) (z n) / r n) atTop atTop
  have hr (n : ℕ) : 0 < r n := mul_pos (by norm_num) (initialR_pos α hα_pos hα n)
  have hr_lim : Tendsto r atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall hr⟩
    simpa [r] using (initialR_tendsto_zero α hα_pos hα).const_mul (5 / 4 : ℝ)
  have heq (n : ℕ) : -initialVorticity α χ (r n) (z n) / r n = (r n) ^ (α - 1) := by
    have hR_ratio : r n / initialR α n = 5 / 4 :=
      mul_div_cancel_right₀ _ (initialR_pos α hα_pos hα n).ne'
    have hZ_ratio : z n / initialZ α n = 5 / 4 :=
      mul_div_cancel_right₀ _ (initialZ_pos α n).ne'
    have hcore : initialVorticity α χ (r n) (z n) = -((r n) ^ α) :=
      initialVorticity_on_core hα_pos hα (by rw [hR_ratio]; norm_num [Set.mem_Icc])
        (by rw [hZ_ratio]; norm_num [Set.mem_Icc])
    rw [hcore, neg_neg, Real.rpow_sub_one (hr n).ne']
  simp_rw [heq]
  exact (tendsto_rpow_neg_nhdsGT_zero (by linarith only [hα] : α - 1 < 0)).comp hr_lim

theorem specificVorticity_unbounded (α : ℝ) (χ : RingCutoff)
    (hα_pos : 0 < α) (hα : α < 1 / 3) (M : ℝ) :
    ∃ R Z : ℝ, 0 < R ∧ 0 < Z ∧ M < -initialVorticity α χ R Z / R := by
  obtain ⟨n, hn⟩ := eventually_atTop.mp
    (tendsto_atTop.mp (specificVorticity_on_core_tendsto_atTop α χ hα_pos hα) (M + 1))
  refine ⟨(5 / 4) * initialR α n, (5 / 4) * initialZ α n,
    mul_pos (by norm_num) (initialR_pos α hα_pos hα n),
    mul_pos (by norm_num) (initialZ_pos α n), ?_⟩
  exact (lt_add_of_pos_right M zero_lt_one).trans_le (hn n le_rfl)

end

end EulerBlowup
