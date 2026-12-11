import EulerBlowup.Datum
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # The terminal stopping interval

Step 2 of Proposition 6.3 bounds the transported vorticity if the full clock
has a positive lower bound. The finite flow bound on the coarse rings and
the Lagrangian Beale–Kato–Majda divergence are analytic premises of this step.
-/

namespace EulerBlowup

open Filter MeasureTheory Set
open scoped ENNReal Topology

/-- The supremum in the Lagrangian continuation criterion on positive radial
and axial labels. The extended nonnegative integral can express divergence. -/
noncomputable def lagrangianBKMIntegrand (α : ℝ) (χ : RingCutoff)
    (φ : ℝ × ℝ → ℝ → ℝ × ℝ) (s : ℝ) : ℝ≥0∞ :=
  ⨆ Y : {Y : ℝ × ℝ // 0 < Y.1 ∧ 0 < Y.2},
    ENNReal.ofReal ((φ Y s).1 / Y.val.1 * |initialVorticity α χ Y.val.1 Y.val.2|)

/-- The first fine ring has index `k`, counted from zero. The coarse bound is
the uniform flow estimate obtained from Gronwall. The clock `Jring n` is the
manuscript's `J_{n+1}`, which is the clock before adding the nth Lean ring. -/
structure TerminalRingBounds (α : ℝ) (χ : RingCutoff) (T : ℝ)
    (φ : ℝ × ℝ → ℝ → ℝ × ℝ) (J : ℝ → ℝ) (Jring : ℕ → ℝ → ℝ) (k : ℕ) : Prop where
  coarse : ∃ M : ℝ, 0 ≤ M ∧ ∀ n < k, ∀ s ∈ Ico 0 T,
    ∀ Y ∈ upperRing α χ n, ‖φ Y s‖ ≤ M
  fine : ∀ n ≥ k, ∀ s ∈ Ico 0 T, ∀ Y ∈ upperRing α χ n,
    (φ Y s).1 ≤ 4 * initialR α n / Jring n s ^ 2
  clock_le : ∀ n ≥ k, ∀ s ∈ Ico 0 T, J s ≤ Jring n s

private theorem radial_bounds_on_upperRing {α : ℝ} {χ : RingCutoff} {n : ℕ} {Y : ℝ × ℝ}
    (hα₀ : 0 < α) (hα : α < 1 / 3) (hY : Y ∈ upperRing α χ n) :
    initialR α n ≤ Y.1 ∧ Y.1 ≤ 2 * initialR α n := by
  have hR := initialR_pos α hα₀ hα n
  have hsupport := χ.tsupport_subset hY.2.2.1
  exact ⟨by simpa only [one_mul] using ((lt_div_iff₀ hR).mp hsupport.1).le,
    ((div_lt_iff₀ hR).mp hsupport.2).le⟩

private theorem abs_initialVorticity_on_upperRing_le_two {α : ℝ} {χ : RingCutoff}
    {n : ℕ} {Y : ℝ × ℝ} (hα₀ : 0 < α) (hα : α < 1 / 3) (hY : Y ∈ upperRing α χ n) :
    |initialVorticity α χ Y.1 Y.2| ≤ 2 := by
  have hZ : initialZ α n ≤ 1 := (initialZ_le_geometric α hα₀ hα n).trans
    (pow_le_one₀ (by norm_num) (by norm_num))
  have hR : Y.1 ≤ 2 := (radial_bounds_on_upperRing hα₀ hα hY).2.trans (by
    have h := (initialR_le_initialZ α hα₀ hα n).trans hZ
    linarith)
  have hprod₀ : 0 ≤ χ.toFun (Y.1 / initialR α n) * χ.toFun (Y.2 / initialZ α n) :=
    mul_nonneg (χ.nonneg _) (χ.nonneg _)
  have hprod₁ : χ.toFun (Y.1 / initialR α n) * χ.toFun (Y.2 / initialZ α n) ≤ 1 :=
    mul_le_one₀ (χ.le_one _) (χ.nonneg _) (χ.le_one _)
  rw [initialVorticity_on_upperRing hα₀ hα hY, neg_mul, abs_neg,
    abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hY.1.le _) hprod₀)]
  calc
    _ ≤ Y.1 ^ α := mul_le_of_le_one_right (Real.rpow_nonneg hY.1.le _) hprod₁
    _ ≤ (2 : ℝ) ^ α := Real.rpow_le_rpow hY.1.le hR hα₀.le
    _ ≤ 2 := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
        (show (1 : ℝ) ≤ 2 by norm_num) (show α ≤ 1 by linarith)

private theorem exists_positive_coarse_radius {α : ℝ} (hα₀ : 0 < α) (hα : α < 1 / 3)
    (k : ℕ) : ∃ δ : ℝ, 0 < δ ∧ ∀ n < k, δ ≤ initialR α n := by
  induction k with
  | zero => exact ⟨1, one_pos, fun n hn => (Nat.not_lt_zero n hn).elim⟩
  | succ k ih =>
    obtain ⟨δ, hδ, hlo⟩ := ih
    refine ⟨min δ (initialR α k), lt_min hδ (initialR_pos α hα₀ hα k), ?_⟩
    intro n hn
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hn) with hnk | rfl
    · exact (min_le_left ..).trans (hlo n hnk)
    · exact min_le_right ..

/-- A positive lower bound for the clock makes the integral in the
Lagrangian continuation criterion finite. -/
theorem lagrangianBKMIntegral_lt_top_of_clock_lower {α T : ℝ} {χ : RingCutoff}
    {φ : ℝ × ℝ → ℝ → ℝ × ℝ} {J : ℝ → ℝ} {Jring : ℕ → ℝ → ℝ} {k : ℕ}
    (hα₀ : 0 < α) (hα : α < 1 / 3) (bounds : TerminalRingBounds α χ T φ J Jring k)
    {c : ℝ} (hc : 0 < c) (hJ : ∀ s ∈ Ico 0 T, c ≤ J s) :
    (∫⁻ s in Ico 0 T, lagrangianBKMIntegrand α χ φ s) < ⊤ := by
  obtain ⟨M, hM, hcoarse⟩ := bounds.coarse
  obtain ⟨δ, hδ, hradial⟩ := exists_positive_coarse_radius hα₀ hα k
  let A : ℝ := max (M / δ) (4 / c ^ 2)
  have hA : 0 ≤ A := (show 0 ≤ 4 / c ^ 2 by positivity).trans (le_max_right ..)
  have hratio (n : ℕ) (s : ℝ) (hs : s ∈ Ico 0 T) (Y : ℝ × ℝ) (hY : Y ∈ upperRing α χ n) :
      (φ Y s).1 / Y.1 ≤ A := by
    have hR := initialR_pos α hα₀ hα n
    have hr := (radial_bounds_on_upperRing hα₀ hα hY).1
    by_cases hn : n < k
    · have hδY := (hradial n hn).trans hr
      calc
        (φ Y s).1 / Y.1 ≤ M / Y.1 :=
          div_le_div_of_nonneg_right
            ((le_abs_self _).trans ((norm_fst_le _).trans (hcoarse n hn s hs Y hY))) hY.1.le
        _ ≤ M / δ := div_le_div_of_nonneg_left hM hδ hδY
        _ ≤ A := le_max_left ..
    · have hnk := le_of_not_gt hn
      have hclock := (hJ s hs).trans (bounds.clock_le n hnk s hs)
      have hpow : c ^ 2 ≤ Jring n s ^ 2 := pow_le_pow_left₀ hc.le hclock _
      calc
        (φ Y s).1 / Y.1 ≤ (4 * initialR α n / c ^ 2) / Y.1 :=
          div_le_div_of_nonneg_right
            ((bounds.fine n hnk s hs Y hY).trans
              (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hc) hpow)) hY.1.le
        _ ≤ 4 / c ^ 2 := by
          apply (div_le_iff₀ hY.1).mpr
          calc
            4 * initialR α n / c ^ 2 = (4 / c ^ 2) * initialR α n := by ring
            _ ≤ (4 / c ^ 2) * Y.1 := mul_le_mul_of_nonneg_left hr (by positivity)
        _ ≤ A := le_max_right ..
  have hpoint (s : ℝ) (hs : s ∈ Ico 0 T) :
      lagrangianBKMIntegrand α χ φ s ≤ ENNReal.ofReal (2 * A) := by
    apply iSup_le
    rintro ⟨⟨R, Z⟩, hR, hZ⟩
    apply ENNReal.ofReal_le_ofReal
    by_cases hmem : ∃ n, (R, Z) ∈ upperRing α χ n
    · obtain ⟨n, hn⟩ := hmem
      calc
        _ ≤ A * |initialVorticity α χ R Z| := mul_le_mul_of_nonneg_right
          (hratio n s hs (R, Z) hn) (abs_nonneg _)
        _ ≤ A * 2 := mul_le_mul_of_nonneg_left (abs_initialVorticity_on_upperRing_le_two hα₀ hα hn) hA
        _ = 2 * A := mul_comm ..
    · have hnone : ∀ n, (R, Z) ∉ upperRing α χ n := fun n hn => hmem ⟨n, hn⟩
      have hz : initialVorticity α χ R Z = 0 := by
        rw [initialVorticity_of_pos α χ hR hZ, upperVorticity,
          (ringTerms_hasSum_off_upperRings hR hZ hnone).tsum_eq, mul_zero]
      simpa only [hz, abs_zero, mul_zero] using (show 0 ≤ 2 * A by positivity)
  calc
    (∫⁻ s in Ico 0 T, lagrangianBKMIntegrand α χ φ s) ≤
        ∫⁻ _ in Ico 0 T, ENNReal.ofReal (2 * A) := setLIntegral_mono' measurableSet_Ico hpoint
    _ = ENNReal.ofReal (2 * A) * ENNReal.ofReal T := by
      rw [setLIntegral_const, Real.volume_Ico, sub_zero]
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

/-- In the terminal case, the Lagrangian continuation criterion forces the
positive, nonincreasing full clock to tend to zero from below. -/
theorem tendsto_zero_of_terminal_bounds_if_clock_positive {α T : ℝ} {χ : RingCutoff}
    {φ : ℝ × ℝ → ℝ → ℝ × ℝ} {J : ℝ → ℝ} {Jring : ℕ → ℝ → ℝ}
    (hα₀ : 0 < α) (hα : α < 1 / 3) (hT : 0 < T)
    (hpos : ∀ s ∈ Ico 0 T, 0 < J s) (hmono : AntitoneOn J (Ico 0 T))
    (bounds : ∀ ε : ℝ, 0 < ε → (∀ t ∈ Ico 0 T, ε ≤ J t) → ∃ k, TerminalRingBounds α χ T φ J Jring k)
    (hbkm : (∫⁻ s in Ico 0 T, lagrangianBKMIntegrand α χ φ s) = ⊤) :
    Tendsto J (𝓝[<] T) (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    filter_upwards [Ioo_mem_nhdsLT hT] with s hs
    exact ha.trans (hpos s ⟨hs.1.le, hs.2⟩)
  · intro ε hε
    have hsmall : ∃ s ∈ Ico 0 T, J s < ε := by
      by_contra! hlow
      obtain ⟨k,hk⟩ := bounds ε hε hlow
      exact (lagrangianBKMIntegral_lt_top_of_clock_lower hα₀ hα hk hε hlow).ne hbkm
    obtain ⟨s, hs, hJs⟩ := hsmall
    filter_upwards [Ioo_mem_nhdsLT hs.2] with t ht
    exact (hmono hs ⟨hs.1.trans ht.1.le, ht.2⟩ ht.1.le).trans_lt hJs

theorem tendsto_zero_of_lagrangian_bkm {α T : ℝ} {χ : RingCutoff}
    {φ : ℝ × ℝ → ℝ → ℝ × ℝ} {J : ℝ → ℝ} {Jring : ℕ → ℝ → ℝ} {k : ℕ}
    (hα₀ : 0 < α) (hα : α < 1 / 3) (hT : 0 < T)
    (hpos : ∀ s ∈ Ico 0 T, 0 < J s) (hmono : AntitoneOn J (Ico 0 T))
    (bounds : TerminalRingBounds α χ T φ J Jring k)
    (hbkm : (∫⁻ s in Ico 0 T, lagrangianBKMIntegrand α χ φ s) = ⊤) :
    Tendsto J (𝓝[<] T) (𝓝 0) :=
  tendsto_zero_of_terminal_bounds_if_clock_positive hα₀ hα hT hpos hmono (fun _ _ _ => ⟨k,bounds⟩) hbkm

end EulerBlowup
