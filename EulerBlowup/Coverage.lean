import EulerBlowup.Clock
import EulerBlowup.Scales

/-! # Coverage by the stopping intervals

Stage `i` denotes manuscript stage `i + 1`, so its raw clock is `J_{i+2}`.
The maximal time and the stopping times belong to `WithTop ℝ`. All clock
comparisons and derivatives are at real times strictly before the maximal time.
-/

namespace EulerBlowup

open Set

/-- The left endpoint `σ` of a stage. -/
def stageLeft (τ : ℕ → WithTop ℝ) : ℕ → WithTop ℝ
  | 0 => 0
  | i + 1 => τ i

/-- The manuscript's closed stopping interval intersected with `[0,T)`. -/
def stageInterval (T : WithTop ℝ) (τ : ℕ → WithTop ℝ) (i : ℕ) : Set ℝ :=
  {x | 0 ≤ x ∧ (x : WithTop ℝ) < T ∧ stageLeft τ i ≤ (x : WithTop ℝ) ∧
    (x : WithTop ℝ) ≤ τ i}

/-- Stopping-time and clock estimates used in Step 1 of Proposition 6.3.
The threshold equality is the attainment assertion following Definition 4.1.
The regularity and slope concern the same power of the raw stage clock. -/
structure StoppingClocks (α β₀ : ℝ) (T : WithTop ℝ) (J : ℝ → ℝ) where
  right : ℕ → WithTop ℝ
  clock : ℕ → ℝ → ℝ
  right_nonneg : 0 ≤ right 0
  right_mono : Monotone right
  attains : ∀ i, right i < T →
    ∃ (l : ℕ) (x : ℝ), i ≤ l ∧ 0 ≤ x ∧ right i = (x : WithTop ℝ) ∧
      -Real.log (clock l x) = lambda α * ((2 : ℝ) ^ (l + 1) - 1)
  continuous : ∀ i, ContinuousOn (fun x => clock i x ^ β₀) (stageInterval T right i)
  differentiable : ∀ i (x : ℝ), 0 ≤ x → (x : WithTop ℝ) < T →
    stageLeft right i < (x : WithTop ℝ) → (x : WithTop ℝ) < right i →
    DifferentiableAt ℝ (fun y => clock i y ^ β₀) x
  clock_next_le : ∀ i (x : ℝ), 0 ≤ x → (x : WithTop ℝ) < T →
    clock (i + 1) x ≤ clock i x
  true_pos : ∀ (x : ℝ), 0 ≤ x → (x : WithTop ℝ) < T → 0 < J x
  true_le : ∀ i (x : ℝ), 0 ≤ x → (x : WithTop ℝ) < T → J x ≤ clock i x
  true_antitone : ∀ (x y : ℝ), 0 ≤ x → x ≤ y → (y : WithTop ℝ) < T → J y ≤ J x
  initial : clock 0 0 = 1

/-- The additional estimate from Proposition 6.1 used in Proposition 6.3. -/
structure StoppingStages (α β₀ C : ℝ) (T : WithTop ℝ) (J : ℝ → ℝ)
    extends StoppingClocks α β₀ T J where
  slope : ∀ i (x : ℝ), 0 ≤ x → (x : WithTop ℝ) < T →
    stageLeft right i < (x : WithTop ℝ) → (x : WithTop ℝ) < right i →
    deriv (fun y => clock i y ^ β₀) x ≤ -(β₀ * C / 2)

namespace StoppingStages

variable {α β₀ C : ℝ} {T : WithTop ℝ} {J : ℝ → ℝ}
variable (P : StoppingStages α β₀ C T J)

private theorem left_mono : Monotone (stageLeft P.right) := by
  apply monotone_nat_of_le_succ
  intro i
  cases i with
  | zero => exact P.right_nonneg
  | succ i => exact P.right_mono (Nat.le_succ i)

/-- The threshold bound for every completed stage, including a stage ending
exactly at the observation time. -/
theorem completed_threshold (hLambda : 0 ≤ lambda α) {t : ℝ} (ht : (t : WithTop ℝ) < T)
    {i : ℕ} (hi : P.right i ≤ (t : WithTop ℝ)) :
    lambda α * ((2 : ℝ) ^ (i + 1) - 1) ≤ -Real.log (J t) := by
  obtain ⟨l, x, hil, hx, heq, hhit⟩ := P.attains i (hi.trans_lt ht)
  have hxt : x ≤ t := WithTop.coe_le_coe.mp (heq ▸ hi)
  have hxT : (x : WithTop ℝ) < T := (WithTop.coe_le_coe.mpr hxt).trans_lt ht
  have hJpos := P.true_pos t (hx.trans hxt) ht
  have hJle := (P.true_antitone x t hx hxt ht).trans (P.true_le l x hx hxT)
  have hpow : (2 : ℝ) ^ (i + 1) ≤ 2 ^ (l + 1) :=
    pow_le_pow_right₀ (by norm_num) (Nat.succ_le_succ hil)
  calc
    lambda α * ((2 : ℝ) ^ (i + 1) - 1) ≤ lambda α * ((2 : ℝ) ^ (l + 1) - 1) :=
      mul_le_mul_of_nonneg_left (sub_le_sub_right hpow 1) hLambda
    _ = -Real.log (P.clock l x) := hhit.symm
    _ ≤ -Real.log (J t) := neg_le_neg (Real.log_le_log hJpos hJle)

/-- The indices of all completed stages lie in a finite initial segment. -/
theorem completed_bounded (hLambda : 0 < lambda α) {t : ℝ} (ht : (t : WithTop ℝ) < T) :
    ∃ n : ℕ, ∀ i, P.right i ≤ (t : WithTop ℝ) → i < n := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (1 + (-Real.log (J t)) / lambda α)
    (show (1 : ℝ) < 2 by norm_num)
  refine ⟨n, fun i hi => lt_of_not_ge fun hni => ?_⟩
  have hpow : (2 : ℝ) ^ n ≤ 2 ^ (i + 1) :=
    pow_le_pow_right₀ (by norm_num) (hni.trans (Nat.le_succ i))
  have hbound : (2 : ℝ) ^ (i + 1) - 1 ≤ -Real.log (J t) / lambda α := by
    rw [le_div_iff₀ hLambda, mul_comm]
    exact P.completed_threshold hLambda.le ht hi
  linarith

/-- Local finiteness of the completed stopping intervals. -/
theorem completed_finite (hLambda : 0 < lambda α) {t : ℝ} (ht : (t : WithTop ℝ) < T) :
    Set.Finite {i | P.right i ≤ (t : WithTop ℝ)} := by
  obtain ⟨n, hn⟩ := P.completed_bounded hLambda ht
  exact (Set.finite_lt_nat n).subset fun i hi => hn i hi

/-- The first right endpoint strictly beyond `t` determines the last stage of
the subdivision. Every earlier right endpoint is at most `t`. -/
theorem exists_last (hLambda : 0 < lambda α) {t : ℝ} (ht : (t : WithTop ℝ) < T) :
    ∃ n : ℕ, (t : WithTop ℝ) < P.right n ∧
      ∀ i < n, P.right i ≤ (t : WithTop ℝ) := by
  classical
  obtain ⟨n, hn⟩ := P.completed_bounded hLambda ht
  have hex : ∃ i, (t : WithTop ℝ) < P.right i :=
    ⟨n, lt_of_not_ge fun h => (Nat.lt_irrefl n) (hn n h)⟩
  exact ⟨Nat.find hex, Nat.find_spec hex,
    fun i hi => le_of_not_gt (Nat.find_min hex hi)⟩

theorem exists_stage (hLambda : 0 < lambda α) {t : ℝ} (ht₀ : 0 ≤ t)
    (ht : (t : WithTop ℝ) < T) : ∃ i, t ∈ stageInterval T P.right i := by
  obtain ⟨i, hir, hprev⟩ := P.exists_last hLambda ht
  refine ⟨i, ht₀, ht, ?_, hir.le⟩
  cases i with
  | zero => exact WithTop.coe_le_coe.mpr ht₀
  | succ i => exact hprev i (Nat.lt_succ_self i)

private noncomputable def clip (t : ℝ) (b : WithTop ℝ) : ℝ :=
  (min (t : WithTop ℝ) b).untopD t

private theorem coe_clip (t : ℝ) (b : WithTop ℝ) :
    ((clip t b : ℝ) : WithTop ℝ) = min (t : WithTop ℝ) b := by
  unfold clip
  obtain ⟨x, hx⟩ := WithTop.ne_top_iff_exists.mp
    (ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_left (t : WithTop ℝ) b))
  rw [← hx, WithTop.untopD_coe]

/-- Assemble the subdivision between any two observation times with their
respective stage indices. The real cuts use the earlier of `t` and each right
endpoint, which also defines the cut when the final endpoint is `⊤`. -/
noncomputable def subdivision {s t : ℝ} (hst : s ≤ t) (j n : ℕ)
    (hs : s ∈ stageInterval T P.right j) (ht : t ∈ stageInterval T P.right (j + n)) :
    ClockSubdivision J β₀ C s t := by
  let cut : ℕ → ℝ
    | 0 => s
    | i + 1 => clip t (P.right (j + i))
  have hcut_succ (i : ℕ) : ((cut (i + 1) : ℝ) : WithTop ℝ) =
      min (t : WithTop ℝ) (P.right (j + i)) := coe_clip t _
  have hcut_end : cut (n + 1) = t := WithTop.coe_injective <| by
    rw [hcut_succ, min_eq_left ht.2.2.2]
  have hcut_mono : Monotone cut := by
    apply monotone_nat_of_le_succ
    intro i
    apply WithTop.coe_le_coe.mp
    cases i with
    | zero =>
      rw [hcut_succ]
      exact le_min (WithTop.coe_le_coe.mpr hst) (by simpa only [Nat.add_zero] using hs.2.2.2)
    | succ i =>
      rw [hcut_succ, hcut_succ]
      exact min_le_min_left _ (P.right_mono (Nat.add_le_add_left (Nat.le_succ i) j))
  have hcut_left (i : ℕ) (hi : i ≤ n) :
      stageLeft P.right (j + i) ≤ (cut i : WithTop ℝ) := by
    cases i with
    | zero => simpa only [Nat.add_zero] using hs.2.2.1
    | succ i =>
      rw [hcut_succ, Nat.add_succ, stageLeft, min_eq_right]
      exact (show stageLeft P.right (j + (i + 1)) ≤ (t : WithTop ℝ) from
        (P.left_mono (Nat.add_le_add_left hi j)).trans ht.2.2.1)
  have hclosed (i : ℕ) (hi : i ≤ n) {x : ℝ} (hx : x ∈ Icc (cut i) (cut (i + 1))) :
      x ∈ stageInterval T P.right (j + i) := by
    have hsx : s ≤ x := (hcut_mono (Nat.zero_le i)).trans hx.1
    have hxt : x ≤ t := hx.2.trans (by
      rw [← hcut_end]
      exact hcut_mono (Nat.succ_le_succ hi))
    refine ⟨hs.1.trans hsx, (WithTop.coe_le_coe.mpr hxt).trans_lt ht.2.1,
      (hcut_left i hi).trans (WithTop.coe_le_coe.mpr hx.1), ?_⟩
    exact (WithTop.coe_le_coe.mpr hx.2).trans (by rw [hcut_succ]; exact min_le_right ..)
  have hopen (i : ℕ) (hi : i ≤ n) {x : ℝ} (hx : x ∈ Ioo (cut i) (cut (i + 1))) :
      0 ≤ x ∧ (x : WithTop ℝ) < T ∧ stageLeft P.right (j + i) < (x : WithTop ℝ) ∧
        (x : WithTop ℝ) < P.right (j + i) := by
    have h := hclosed i hi (Ioo_subset_Icc_self hx)
    refine ⟨h.1, h.2.1, (hcut_left i hi).trans_lt (WithTop.coe_lt_coe.mpr hx.1), ?_⟩
    exact (WithTop.coe_lt_coe.mpr hx.2).trans_le (by rw [hcut_succ]; exact min_le_right ..)
  refine {
    last := n
    cut := cut
    clock := fun i => P.clock (j + i)
    start_eq := rfl
    end_eq := hcut_end
    ordered := fun i _ => hcut_mono (Nat.le_succ i)
    continuous := fun i hi => (P.continuous (j + i)).mono fun _ hx => hclosed i hi hx
    differentiable := ?_
    slope := ?_
    next_nonneg := ?_
    next_le := ?_
    true_le := P.true_le (j + n) t ht.1 ht.2.1 }
  · intro i hi x hx
    obtain ⟨hx₀, hxT, hxl, hxr⟩ := hopen i hi hx
    exact (P.differentiable (j + i) x hx₀ hxT hxl hxr).differentiableWithinAt
  · intro i hi x hx
    obtain ⟨hx₀, hxT, hxl, hxr⟩ := hopen i hi hx
    exact P.slope (j + i) x hx₀ hxT hxl hxr
  · intro i hi
    have h := hclosed i hi.le ⟨hcut_mono (Nat.le_succ i), le_rfl⟩
    exact (P.true_pos _ h.1 h.2.1).le.trans (P.true_le _ _ h.1 h.2.1)
  · intro i hi
    have h := hclosed i hi.le ⟨hcut_mono (Nat.le_succ i), le_rfl⟩
    exact P.clock_next_le (j + i) _ h.1 h.2.1

/-- The two comparisons of equation (6.18), with arbitrary initial and
final times in their respective stages. -/
theorem sum {s t : ℝ} {j m : ℕ} (hβ₀ : 0 ≤ β₀) (hst : s ≤ t) (hjm : j ≤ m)
    (hs : s ∈ stageInterval T P.right j) (ht : t ∈ stageInterval T P.right m) :
    J t ^ β₀ + β₀ * C / 2 * (t - s) ≤
      P.clock m t ^ β₀ + β₀ * C / 2 * (t - s) ∧
    P.clock m t ^ β₀ + β₀ * C / 2 * (t - s) ≤ P.clock j s ^ β₀ := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hjm
  simpa only [subdivision, Nat.add_zero] using
    (P.subdivision hst j n hs ht).sum hβ₀ (P.true_pos t ht.1 ht.2.1).le

/-- The pointwise bound in Step 1 for each real `t` in `[0,T)`. -/
theorem true_clock_bound (P : StoppingStages α β₀ C T J)
    (hα₀ : 0 < α) (hα : α < 1 / 3) (hβ₀ : 0 ≤ β₀)
    {t : ℝ} (ht₀ : 0 ≤ t) (ht : (t : WithTop ℝ) < T) :
    0 < J t ^ β₀ ∧ J t ^ β₀ ≤ 1 - β₀ * C / 2 * t := by
  obtain ⟨n, hstage⟩ := P.exists_stage (lambda_pos α hα₀ hα) ht₀ ht
  have hzero : (0 : ℝ) ∈ stageInterval T P.right 0 :=
    ⟨le_rfl, (show (0 : WithTop ℝ) ≤ (t : WithTop ℝ) from WithTop.coe_le_coe.mpr ht₀).trans_lt ht,
      le_rfl, P.right_nonneg⟩
  have hn : t ∈ stageInterval T P.right (0 + n) := by simpa only [Nat.zero_add] using hstage
  exact (P.subdivision ht₀ 0 n hzero hn).true_clock_bound hβ₀ (P.true_pos t ht₀ ht) P.initial

/-- The Step 1 bound forces a finite maximal time. -/
theorem lifetime_le (P : StoppingStages α β₀ C T J)
    (hα₀ : 0 < α) (hα : α < 1 / 3) (hβ₀ : 0 < β₀) (hC : 0 < C) :
    T ≤ ((2 / (β₀ * C) : ℝ) : WithTop ℝ) ∧ T ≠ ⊤ :=
  lifetime_le_of_clock_bound hβ₀ hC (fun _ ht₀ ht => P.true_clock_bound hα₀ hα hβ₀.le ht₀ ht)

end StoppingStages

end EulerBlowup
