import EulerBlowup.BootstrapContact
import EulerBlowup.FineBootstrap
import EulerBlowup.LateFlowGeometry

/-! The simultaneous support bootstrap for the physical Euler flow. -/

namespace EulerBlowup

open Set Filter MeasureTheory Real

noncomputable section

local notation "Plane" => ℝ × ℝ
local notation "Upper" => SProd.sprod (Ioi (0 : ℝ)) (Ioi (0 : ℝ))

private inductive SupportTest
  | weightedRadius | fixedRadius | radius | height
  deriving Fintype

/-- Close the four support inequalities for all rings of index at least `max j 1`
on the full slab from zero. Coarser rings only enter through the gated lower
bound on their preceding stages. -/
theorem euler_stage_support_closure {α b : ℝ} (χ : RingCutoff) (hp : 0 < α) (hα : α < 1/3)
    (j : ℕ) {T : WithTop ℝ} {I : Set ℝ} {u₀ : Space → Space} {u : Space → ℝ → Space}
    {p : Space → ℝ → ℝ} {φ : Plane → ℝ → Plane} {q : ℝ → ℝ → ℝ → ℝ}
    (he : ClassicalEulerOn α I u₀ u p) (hn : NoSwirlOn I u) (hf : IsMeridionalFlowOn I u φ)
    (hI : Icc 0 b ⊆ I)
    (hrep : ∀ s ∈ Icc 0 b, (u · s) = fun x => (4*π)⁻¹ • ∫ y, biotIntegrand (azimuthalVorticity (q s)) x y)
    (hq : ∀ s ∈ Icc 0 b, Measurable (Function.uncurry (q s)) ∧ Continuous (azimuthalVorticity (q s)) ∧
      HasCompactSupport (azimuthalVorticity (q s)) ∧ (∀ r z, q s r (-z) = -q s r z) ∧
      ∃ H : ℝ, 0 ≤ H ∧ ∀ x y, ‖azimuthalVorticity (q s) x-azimuthalVorticity (q s) y‖ ≤ H*‖x-y‖^α)
    (ht : ∀ s ∈ Icc 0 b, ∀ Y ∈ Upper,
      q s (φ Y s).1 (φ Y s).2 = (φ Y s).1/Y.1*initialVorticity α χ Y.1 Y.2)
    (H : ThresholdClocks T (meridionalClock φ) (nextLabelClock α χ φ))
    (hbT : (b : WithTop ℝ) < T)
    (hstop : (b : WithTop ℝ) ≤ thresholdStop α T (nextLabelClock α χ φ) j)
    (hcap : b ≤ 2*((10:ℝ)^22*lambda α)^8)
    (hclock : ∀ s ∈ Icc 0 b, ∀ k, max j 1 ≤ k →
      -log (ringClock (labelStrain (ringMeasure α χ) φ) k s) ≤ lambda α*((2:ℝ)^k-1)+1)
    (hprior : ∀ s ∈ Icc 0 b, ∀ m < j, s ∈ stageInterval T (thresholdStop α T (nextLabelClock α χ φ)) m →
      ∀ l, m ≤ l → 0 < l → l < max j 1 →
      -log (ringClock (labelStrain (ringMeasure α χ) φ) l s) ≤ (1-3*beta α)*lambda α*((2:ℝ)^l-1) →
      ∀ Y ∈ upperRing α χ l, (ringClock (labelStrain (ringMeasure α χ) φ) l s)^2*initialZ α l/5 ≤ (φ Y s).2) :
    let J := ringClock (labelStrain (ringMeasure α χ) φ)
    ∀ s ∈ Icc 0 b, ∀ k, max j 1 ≤ k → ∀ Y ∈ upperRing α χ k,
      J k s^2*(φ Y s).1 < 4*initialR α k ∧
      (φ Y s).1 < 4*supportClockFloor α k*initialZ α k ∧
      meridionalRadius (φ Y s) < 4*max (J k s^2) (supportClockFloor α k)*initialZ α k ∧
      (-log (J k s) ≤ (1-3*beta α)*lambda α*((2:ℝ)^k-1) → J k s^2*initialZ α k/4 < (φ Y s).2) := by
  classical
  let K := Icc (0 : ℝ) b
  let W := labelStrain (ringMeasure α χ) φ
  let J := ringClock W
  let Q := fun k s => -log (J k s)
  let D := fun k : ℕ => (1-3*beta α)*lambda α*((2:ℝ)^k-1)
  let F := supportClockFloor α
  let R := initialR α
  let Z := initialZ α
  let A := fun k => if max j 1 ≤ k then upperRing α χ k else ∅
  let gate (k : ℕ) (i : SupportTest) (s : ℝ) := match i with
    | .height => Q k s - D k
    | _ => 0
  let test (k : ℕ) (i : SupportTest) (Y : Plane) (s : ℝ) := match i with
    | .weightedRadius => J k s^2*(φ Y s).1 - 5*R k
    | .fixedRadius => (φ Y s).1 - 5*F k*Z k
    | .radius => meridionalRadius (φ Y s) - 5*max (J k s^2) (F k)*Z k
    | .height => J k s^2*Z k/5 - (φ Y s).2
  have hJ k s : 0 < J k s := ringClock_pos ..
  have hR k : 0 < R k := initialR_pos α hp hα k
  have hZ k : 0 < Z k := initialZ_pos α k
  have hF k : 0 < F k := exp_pos _
  have hD k : 0 ≤ D k :=
    mul_nonneg (mul_nonneg (by unfold beta; linarith) (lambda_pos α hp hα).le)
      (sub_nonneg.mpr (one_le_pow₀ (by norm_num)))
  have hA k : IsCompact (A k) := by
    by_cases hk : max j 1 ≤ k
    · simpa only [A, if_pos hk] using isCompact_upperRing χ k hp hα
    · simp only [A, if_neg hk, isCompact_empty]
  have ring_mem {k} {Y : Plane} (hk : max j 1 ≤ k) (hY : Y ∈ upperRing α χ k) : Y ∈ A k := by
    simpa only [A, if_pos hk] using hY
  have mem_ring {k} {Y : Plane} (hY : Y ∈ A k) : max j 1 ≤ k ∧ Y ∈ upperRing α χ k := by
    by_cases hk : max j 1 ≤ k
    · exact ⟨hk, by simpa only [A, if_pos hk] using hY⟩
    · simp only [A, if_neg hk, mem_empty_iff_false] at hY
  have hcφ := meridionalFlow_joint_continuous he hf hI
  have plane (s) (hs : s ∈ K) (r : ℝ) : u (meridionalEmbedding (r,0)) s 2 = 0 := by
    change (u · s) _ 2 = 0
    rw [hrep s hs]
    exact biotSavart_equatorial_zero (hq s hs).2.1 (hq s hs).2.2.1 (hq s hs).2.2.2.1 r
  have pos (s) (hs : s ∈ K) (Y : Plane) (hY : Y ∈ Upper) : 0 < (φ Y s).1 ∧ 0 < (φ Y s).2 :=
    meridionalFlow_positive_quadrant he hn hf hI plane hs hY.1 hY.2
  have hcW i : ContinuousOn (W i) K :=
    (labelStrain_continuousOn_interval χ hp hα i hcφ
      (fun y hr hz s hs => (pos s hs y ⟨hr,hz⟩).2)).2
  have hneg i s (hs : s ∈ K) : W i s ≤ 0 := by
    unfold W labelStrain
    apply neg_nonpos.mpr
    apply integral_nonneg_of_ae
    filter_upwards [ringMeasure_ae_mem_upperRing α χ i] with Y hY
    have hz := (pos s hs Y ⟨hY.1, hY.2.1⟩).2
    dsimp [axialKernel]
    positivity
  have hcJ k : ContinuousOn (J k) K := ringClock_continuousOn_slab (fun i _ => hcW i)
  have hcQ k : ContinuousOn (Q k) K := ((hcJ k).log (fun s _ => (hJ k s).ne')).neg
  have hmQ k : MonotoneOn (Q k) K := by
    intro s hs t ht hst
    apply neg_le_neg
    apply log_le_log (hJ k t)
    exact ringClock_le_earlier hs.1 hst (fun i _ => (hcW i).mono (Icc_subset_Icc_right ht.2))
      (fun i _ v hv => hneg i v ⟨hs.1.trans hv.1, hv.2.trans ht.2⟩)
  have hctest k i : ContinuousOn (fun a : Plane × ℝ => test k i a.1 a.2) (A k ×ˢ K) := by
    have hφ' := hcφ.mono (fun _ ha => ⟨mem_univ _, ha.2⟩ : A k ×ˢ K ⊆ univ ×ˢ K)
    have hJ' := (hcJ k).comp continuous_snd.continuousOn (fun _ (ha : _ ∈ A k ×ˢ K) => ha.2)
    cases i
    · exact ((hJ'.pow 2).mul hφ'.fst).sub continuousOn_const
    · exact hφ'.fst.sub continuousOn_const
    · have hmax := continuous_max.continuousOn.comp ((hJ'.pow 2).prodMk continuousOn_const)
        (mapsTo_univ _ _ : MapsTo (fun a : Plane × ℝ => (J k a.2^2, F k)) _ univ)
      exact (continuous_meridionalRadius.continuousOn.comp hφ' (mapsTo_univ _ _)).sub
        ((continuousOn_const.mul hmax).mul continuousOn_const)
    · exact (((hJ'.pow 2).mul continuousOn_const).div_const 5).sub hφ'.snd
  have hcgate k i : ContinuousOn (gate k i) K := by
    cases i
    all_goals first | exact continuousOn_const | exact (hcQ k).sub continuousOn_const
  have hmgate k i : MonotoneOn (gate k i) K := by
    cases i
    all_goals first | exact fun _ _ _ _ _ => le_rfl
                    | exact fun s hs t ht hst => sub_le_sub_right (hmQ k hs ht hst) (D k)
  have hstart k i Y (hY : Y ∈ A k) (_ : gate k i 0 ≤ 0) : test k i Y 0 < 0 := by
    obtain ⟨hk, hY⟩ := mem_ring hY
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
    have hr := (upperRing_radial_bounds hp hα hY).2
    have hz := upperRing_axial_bounds hY
    have hscale : Y.1 < F (n+1)*Z (n+1) := by
      have hd : -log (1:ℝ) ≤ (1-3*beta α)*(lambda α*((2:ℝ)^(n+1)-1)) := by
        simpa only [log_one, neg_zero, D, mul_assoc] using hD (n+1)
      have hl := early_fixed_radius_lt hp hα n one_pos hd (by linarith only [hr, hR (n+1)] : (1:ℝ)*Y.1 < 3*R (n+1))
      exact hl.trans_le (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (hF (n+1)).le
        (exp_le_one_iff.mpr (by norm_num))) (hZ (n+1)).le)
    have hnorm : meridionalRadius Y ≤ Y.1+Y.2 := by
      apply (sq_le_sq₀ (show 0 ≤ meridionalRadius Y from norm_nonneg _) (add_nonneg hY.1.le hY.2.1.le)).mp
      rw [meridionalRadius_sq]
      nlinarith only [mul_nonneg hY.1.le hY.2.1.le]
    cases i
    · simp only [test, hf.1, J, ringClock_initial, one_pow, one_mul]
      linarith only [hr, hR (n+1)]
    · simp only [test, hf.1]
      linarith only [hscale, mul_pos (hF (n+1)) (hZ (n+1))]
    · simp only [test, hf.1, J, ringClock_initial, one_pow]
      nlinarith only [hnorm, hscale, hz.2,
        mul_le_mul_of_nonneg_right (le_max_left 1 (F (n+1))) (hZ (n+1)).le,
        mul_le_mul_of_nonneg_right (le_max_right 1 (F (n+1))) (hZ (n+1)).le, hZ (n+1)]
    · simp only [test, hf.1, J, ringClock_initial, one_pow, one_mul]
      linarith only [hz.1, hZ (n+1)]
  have htail : ∀ᶠ k in atTop, ∀ i s, s ∈ K → gate k i s ≤ 0 → ∀ Y ∈ A k, test k i Y s < 0 := by
    filter_upwards [euler_fine_bootstrap χ hp hα he hn hf hI hrep hq ht] with k hk
    intro i s hs _ Y hY
    obtain ⟨_, hY⟩ := mem_ring hY
    obtain ⟨hr, hfixed, hnorm, hz⟩ := (hk s hs).2.2 Y hY
    change (φ Y s).1 ≤ F k*Z k at hfixed
    cases i
    · exact sub_neg.mpr (hr.trans_lt (by linarith only [hR k]))
    · exact sub_neg.mpr (hfixed.trans_lt (by nlinarith only [mul_pos (hF k) (hZ k)]))
    · apply sub_neg.mpr (hnorm.trans_le _)
      nlinarith only [mul_le_mul_of_nonneg_right (le_max_left (J k s^2) (F k)) (hZ k).le,
        mul_pos (sq_pos_of_pos (hJ k s)) (hZ k)]
    · exact sub_neg.mpr (lt_of_lt_of_le (by nlinarith only [mul_pos (sq_pos_of_pos (hJ k s)) (hZ k)]) hz)
  have hq' s (hs : s ∈ K) : Measurable (Function.uncurry (q s)) ∧ Continuous (azimuthalVorticity (q s)) ∧
      HasCompactSupport (azimuthalVorticity (q s)) ∧ ∀ r z, q s r (-z) = -q s r z :=
    ⟨(hq s hs).1, (hq s hs).2.1, (hq s hs).2.2.1, (hq s hs).2.2.2.1⟩
  have improve (t) (ht' : t ∈ K)
      (weak : ∀ s ∈ Icc 0 t, ∀ k i, gate k i s ≤ 0 → ∀ Y ∈ A k, test k i Y s ≤ 0)
      (k) (hk : max j 1 ≤ k) (Y) (hY : Y ∈ upperRing α χ k) :
      J k t^2*(φ Y t).1 < 4*R k ∧ (φ Y t).1 < 4*F k*Z k ∧
      meridionalRadius (φ Y t) < 4*max (J k t^2) (F k)*Z k ∧
      (Q k t ≤ D k → J k t^2*Z k/4 < (φ Y t).2) := by
    have hsub : Icc 0 t ⊆ K := Icc_subset_Icc_right ht'.2
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
    have hsource (s) (hs : s ∈ Icc 0 t) :
        let ρ := stageInteriorRadius α n (J (n+1) s)
        let M := 5*(4000*sqrt (lambda α*((2:ℝ)^(n+2)-1)))*(R n^(α-1)*F n*Z (n+1))
        ∀ x ∈ reflectedCylindricalRing (coarseInteriorImage α χ (φ · s) n ρ),
          ‖x‖ < ρ ∧ ‖azimuthalVorticity (q s) x‖*ρ ≤ M*cylindricalRadius x := by
      have hsT := (WithTop.coe_le_coe.mpr (hsub hs).2).trans_lt hbT
      have hsStop := (WithTop.coe_le_coe.mpr (hsub hs).2).trans hstop
      refine coarseInteriorImage_source_bound hp hα H (j := j) (n := n) (show j ≤ n+1 by omega)
        hs.1 hsT hsStop (fun i => (hcW i).mono (Icc_subset_Icc_right (hsub hs).2))
        (fun i _ hv => hneg i _ (Icc_subset_Icc_right (hsub hs).2 hv)) χ φ ?_
        (q := q s) (hq s (hsub hs)).2.2.2.1 ?_ ?_
      · intro m hm hm' l hl hml hl₀ hgate X hX
        by_cases hkl : max j 1 ≤ l
        · exact sub_nonpos.mp (weak s hs l .height (sub_nonpos.mpr hgate) X (ring_mem hkl hX))
        · exact hprior s (hsub hs) m (by omega) hm' l hml hl₀ (lt_of_not_ge hkl) hgate X hX
      · exact fun l _ X hX => pos s (hsub hs) X ⟨hX.1, hX.2.1⟩
      · exact fun l _ X hX => ht s (hsub hs) X ⟨hX.1, hX.2.1⟩
    obtain ⟨hr, hfixed, hnorm, _, hz⟩ := euler_active_flow_geometry χ hp hα n he hn hf (hsub.trans hI)
      (fun s hs => hrep s (hsub hs)) (fun s hs => hq' s (hsub hs)) (fun s hs => ht s (hsub hs))
      (fun s hs => hclock s (hsub hs) (n+1) hk)
      (fun s hs l hl X hX => sub_nonpos.mp (weak s hs l .fixedRadius le_rfl X (ring_mem (hk.trans hl.le) hX)))
      hsource (fun s hs X hX => sub_nonpos.mp (weak s hs (n+1) .radius le_rfl X (ring_mem hk hX)))
      (ht'.2.trans hcap) t (right_mem_Icc.mpr ht'.1) Y hY
    refine ⟨hr.trans (by linarith only [hR (n+1)]), hfixed.trans_le ?_, hnorm.trans ?_, ?_⟩
    · have he := exp_le_one_iff.mpr (by norm_num : (-40:ℝ) ≤ 0)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (he.trans (by norm_num))
        (hF (n+1)).le) (hZ (n+1)).le
    · exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right (by norm_num)
        ((sq_pos_of_pos (hJ (n+1) t)).trans_le (le_max_left ..))) (hZ (n+1))
    · intro hgate
      have hgate' : Q (n+1) t ≤ (1-3*beta α)*(lambda α*((2:ℝ)^(n+1)-1)) := by
        simpa only [D, mul_assoc] using hgate
      exact (show J (n+1) t^2*Z (n+1)/4 < (1/2)*J (n+1) t^2*Z (n+1) by
        nlinarith only [mul_pos (sq_pos_of_pos (hJ (n+1) t)) (hZ (n+1))]).trans (hz hgate')
  have closed := close_indexed_flow_bounds (a := 0) (b := b) (A := A) (f := test) (g := gate)
    hA hctest hcgate hmgate hstart htail (by
      intro t ht' weak k i hg Y hY
      obtain ⟨hk, hY⟩ := mem_ring hY
      obtain ⟨hr, hfixed, hnorm, hz⟩ := improve t ht' weak k hk Y hY
      cases i
      · exact sub_neg.mpr (hr.trans (by linarith only [hR k]))
      · exact sub_neg.mpr (hfixed.trans (by nlinarith only [mul_pos (hF k) (hZ k)]))
      · exact sub_neg.mpr (hnorm.trans (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right (by norm_num)
          ((sq_pos_of_pos (hJ k t)).trans_le (le_max_left ..))) (hZ k)))
      · exact sub_neg.mpr ((show J k t^2*Z k/5 < J k t^2*Z k/4 by
          nlinarith only [mul_pos (sq_pos_of_pos (hJ k t)) (hZ k)]).trans (hz (sub_nonpos.mp hg))))
  intro J' t ht' k hk Y hY
  exact improve t ht' (fun s hs l i hg X hX =>
    (closed s ⟨hs.1, hs.2.trans ht'.2⟩ l i hg X hX).le) k hk Y hY

end
end EulerBlowup
