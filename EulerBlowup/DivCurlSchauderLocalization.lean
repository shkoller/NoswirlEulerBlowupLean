import EulerBlowup.SchauderAnnulusKernel

/-! Uniform source bounds for the unit cutoff and the interpolation estimate
used to absorb its derivative terms. -/

namespace EulerBlowup
open Set Metric Filter ContinuousLinearMap
open scoped ContDiff Topology
noncomputable section

local notation "G" => Space →L[ℝ] Space

private theorem cutoff_support_subset : tsupport schauderCutoff ⊆ closedBall (0 : Space) 2 := by
  apply closure_minimal _ isClosed_closedBall
  intro x hx
  by_contra hn
  have h : 2 ≤ ‖x‖ := (not_le.mp (by simpa [mem_closedBall_zero_iff] using hn)).le
  exact hx (schauderCutoff_eq_zero h)

/-- A cutoff field has its support in the same closed ball as the cutoff. -/
theorem divCurl_cutoff_support (w : Space → Space) :
    tsupport (fun x => schauderCutoff x • w x) ⊆ closedBall (0 : Space) 2 :=
  tsupport_smul_subset_left schauderCutoff w |>.trans cutoff_support_subset

/-- The cutoff preserves both the value and derivative inside the unit ball. -/
theorem divCurl_cutoff_fderiv {w : Space → Space} {x : Space} (hx : ‖x‖ < 1) :
    fderiv ℝ (fun y => schauderCutoff y • w y) x = fderiv ℝ w x := by
  apply Filter.EventuallyEq.fderiv_eq
  filter_upwards [continuous_norm.continuousAt.eventually_lt_const hx] with y hy
  rw [schauderCutoff_eq_one hy.le, one_smul]

private theorem holder_of_uniform_and_lipschitz {E : Type*} [NormedAddCommGroup E]
    {f : Space → E} {α B : ℝ} (hα : 0 ≤ α) (hα₁ : α ≤ 1) (hB : 0 ≤ B)
    (hb : ∀ x, ‖f x‖ ≤ B) (hl : ∀ x y, ‖f x-f y‖ ≤ B*‖x-y‖) (x y : Space) :
    ‖f x-f y‖ ≤ (2*B)*‖x-y‖^α := by
  by_cases h : ‖x-y‖ ≤ 1
  · have hr := Real.rpow_le_rpow_of_exponent_ge' (norm_nonneg (x-y)) h hα hα₁
    rw [Real.rpow_one] at hr
    exact (hl x y).trans (mul_le_mul (by linarith) hr (norm_nonneg _) (by positivity))
  · calc
      _ ≤ ‖f x‖ + ‖f y‖ := norm_sub_le ..
      _ ≤ B+B := add_le_add (hb x) (hb y)
      _ ≤ _ := by
        rw [← two_mul]
        exact le_mul_of_one_le_right (by positivity) (Real.one_le_rpow (le_of_not_ge h) hα)

private theorem compact_derivative_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Space → E} (hf : ContDiff ℝ 1 f) (hsf : HasCompactSupport f) :
    ∃ B : ℝ, ∀ x, ‖fderiv ℝ f x‖ ≤ B :=
  HasCompactSupport.exists_bound_of_continuous (f := fderiv ℝ f) (hsf.fderiv ℝ)
    (hf.continuous_fderiv one_ne_zero)

private theorem cutoff_bounds {α : ℝ} (hα : 0 ≤ α) (hα₁ : α ≤ 1) :
    ∃ B : ℝ, 1 ≤ B ∧ (∀ x, ‖fderiv ℝ schauderCutoff x‖ ≤ B) ∧
      (∀ x y, ‖schauderCutoff x-schauderCutoff y‖ ≤ (2*B)*‖x-y‖^α) ∧
      ∀ x y, ‖fderiv ℝ schauderCutoff x-fderiv ℝ schauderCutoff y‖ ≤ (2*B)*‖x-y‖^α := by
  have hs : HasCompactSupport schauderCutoff := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall 0 2) ((subset_tsupport _).trans cutoff_support_subset)
  have hd : ContDiff ℝ 1 schauderCutoff := schauderCutoff_contDiff.of_le (WithTop.coe_le_coe.mpr le_top)
  have hdd : ContDiff ℝ 1 (fderiv ℝ schauderCutoff) :=
    schauderCutoff_contDiff.fderiv_right (m := 1) (WithTop.coe_le_coe.mpr le_top)
  have hsD : HasCompactSupport (fderiv ℝ schauderCutoff) := hs.fderiv ℝ
  obtain ⟨U, hU⟩ := compact_derivative_bound (f := schauderCutoff) hd hs
  obtain ⟨V, hV⟩ := compact_derivative_bound (f := fderiv ℝ schauderCutoff) hdd hsD
  let B := max 1 (max U V)
  have hB : 1 ≤ B := le_max_left _ _
  have hD (x : Space) : ‖fderiv ℝ schauderCutoff x‖ ≤ B :=
    (hU x).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hDD (x : Space) : ‖fderiv ℝ (fderiv ℝ schauderCutoff) x‖ ≤ B :=
    (hV x).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hχ (x : Space) : ‖schauderCutoff x‖ ≤ 1 :=
    (Real.norm_of_nonneg (schauderCutoff_nonneg x)).symm ▸ schauderCutoff_le_one x
  have hLip (x y : Space) : ‖schauderCutoff x-schauderCutoff y‖ ≤ B*‖x-y‖ :=
    convex_univ.norm_image_sub_le_of_norm_fderiv_le (f := schauderCutoff)
      (fun z _ => hd.differentiable one_ne_zero z) (fun z _ => hD z) (mem_univ y) (mem_univ x)
  have hLipD (x y : Space) : ‖fderiv ℝ schauderCutoff x-fderiv ℝ schauderCutoff y‖ ≤ B*‖x-y‖ :=
    convex_univ.norm_image_sub_le_of_norm_fderiv_le (f := fderiv ℝ schauderCutoff)
      (fun z _ => hdd.differentiable one_ne_zero z) (fun z _ => hDD z) (mem_univ y) (mem_univ x)
  exact ⟨B, hB, hD,
    holder_of_uniform_and_lipschitz hα hα₁ (by linarith) (fun x => (hχ x).trans hB) hLip,
    holder_of_uniform_and_lipschitz hα hα₁ (by linarith) hD hLipD⟩

private theorem norm_bilinear_difference_le {E F H : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup H] [NormedSpace ℝ H] (L : E →L[ℝ] F →L[ℝ] H)
    (a a' : E) (b b' : F) :
    ‖L a b-L a' b'‖ ≤ ‖L‖*(‖a-a'‖*‖b‖+‖a'‖*‖b-b'‖) := by
  have heq : L a b-L a' b' = L (a-a') b+L a' (b-b') := by
    rw [map_sub, ContinuousLinearMap.sub_apply, map_sub]
    abel
  rw [heq]
  calc
    _ ≤ ‖L (a-a') b‖+‖L a' (b-b')‖ := norm_add_le ..
    _ ≤ ‖L‖*‖a-a'‖*‖b‖+‖L‖*‖a'‖*‖b-b'‖ :=
      add_le_add (L.le_opNorm₂ ..) (L.le_opNorm₂ ..)
    _ = _ := by ring

/-- Bounds for either linear div–curl source after multiplying a field by the unit cutoff. -/
theorem divCurl_cutoff_sources {α : ℝ} (hα : 0 ≤ α) (hα₁ : α ≤ 1) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (L : G →L[ℝ] E) {w : Space → Space} {M S H J : ℝ}, ContDiff ℝ 1 w →
      0 ≤ M → 0 ≤ S → 0 ≤ H → 0 ≤ J →
      (∀ x, ‖w x‖ ≤ M) → (∀ x y, ‖w x-w y‖ ≤ J*‖x-y‖^α) →
      (∀ x, ‖L (fderiv ℝ w x)‖ ≤ S) →
      (∀ x y, ‖L (fderiv ℝ w x)-L (fderiv ℝ w y)‖ ≤ H*‖x-y‖^α) →
      let F (x : Space) := L (fderiv ℝ (fun y => schauderCutoff y • w y) x)
      (∀ x, ‖F x‖ ≤ (1+‖L‖)*B*(M+S+H+J)) ∧
      ∀ x y, ‖F x-F y‖ ≤ (1+‖L‖)*B*(M+S+H+J)*‖x-y‖^α := by
  obtain ⟨B, hB, hD, hχh, hDh⟩ := cutoff_bounds hα hα₁
  refine ⟨2*B, by linarith, ?_⟩
  intro E _ _ L w M S H J hw hM hS hH hJ hMw hHw hSb hHb F
  have hχd : ContDiff ℝ 1 schauderCutoff := schauderCutoff_contDiff.of_le (WithTop.coe_le_coe.mpr le_top)
  have hχ (x : Space) : ‖schauderCutoff x‖ ≤ 1 :=
    (Real.norm_of_nonneg (schauderCutoff_nonneg x)).symm ▸ schauderCutoff_le_one x
  let D := fderiv ℝ schauderCutoff
  let V := smulRightL ℝ Space Space
  have hV : ‖V‖ ≤ 1 := norm_smulRightL_le ..
  have eq (x : Space) : F x = schauderCutoff x • L (fderiv ℝ w x) + L (V (D x) (w x)) := by
    change L (fderiv ℝ (fun y => schauderCutoff y • w y) x) = _
    have hd := (((hχd.differentiable one_ne_zero x).hasFDerivAt).smul
      (hw.differentiable one_ne_zero x).hasFDerivAt).fderiv
    change fderiv ℝ (fun y => schauderCutoff y • w y) x = _ at hd
    rw [hd, map_add, map_smul]
    rfl
  have hO (x : Space) : ‖V (D x) (w x)‖ ≤ B*M := by
    calc
      _ ≤ ‖V‖*‖D x‖*‖w x‖ := V.le_opNorm₂ ..
      _ ≤ 1*B*M := mul_le_mul (mul_le_mul hV (hD x) (norm_nonneg _) zero_le_one)
        (hMw x) (norm_nonneg _) (by linarith)
      _ = _ := by rw [one_mul]
  let T := M+S+H+J
  have hT₀ : 0 ≤ T := by dsimp [T]; positivity
  have hT₁ : M ≤ T := by dsimp [T]; linarith
  have hT₂ : S ≤ T := by dsimp [T]; linarith
  refine ⟨fun x => ?_, fun x y => ?_⟩
  · rw [eq]
    calc
      _ ≤ ‖schauderCutoff x • L (fderiv ℝ w x)‖ + ‖L (V (D x) (w x))‖ := norm_add_le ..
      _ ≤ 1*S + ‖L‖*(B*M) := by
        rw [norm_smul]
        exact add_le_add (mul_le_mul (hχ x) (hSb x) (norm_nonneg _) zero_le_one)
          ((L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hO x) (norm_nonneg _)))
      _ ≤ B*T+‖L‖*(B*T) := add_le_add (mul_le_mul hB hT₂ hS (by linarith))
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hT₁ (by linarith)) (norm_nonneg L))
      _ ≤ (1+‖L‖)*(2*B)*T := by
        have h : B*T+‖L‖*(B*T) = ((1+‖L‖)*B)*T := by ring
        rw [h]
        gcongr
        linarith
  · let r := ‖x-y‖^α
    have hr : 0 ≤ r := Real.rpow_nonneg (norm_nonneg _) _
    have h₁ : ‖schauderCutoff x • L (fderiv ℝ w x)-schauderCutoff y • L (fderiv ℝ w y)‖
        ≤ (2*B*S+H)*r := by
      have split : schauderCutoff x • L (fderiv ℝ w x)-schauderCutoff y • L (fderiv ℝ w y) =
          (schauderCutoff x-schauderCutoff y) • L (fderiv ℝ w x) +
            schauderCutoff y • (L (fderiv ℝ w x)-L (fderiv ℝ w y)) := by
        rw [sub_smul, smul_sub]; abel
      rw [split]
      refine (norm_add_le ..).trans ?_
      rw [norm_smul, norm_smul]
      calc
        _ ≤ (2*B*r)*S+1*(H*r) := add_le_add
          (mul_le_mul (hχh x y) (hSb x) (norm_nonneg _) (by positivity))
          (mul_le_mul (hχ y) (hHb x y) (norm_nonneg _) zero_le_one)
        _ = _ := by ring
    have h₂ : ‖L (V (D x) (w x))-L (V (D y) (w y))‖ ≤ (‖L‖*(2*B*M+B*J))*r := by
      rw [← map_sub]
      refine (L.le_opNorm _).trans ?_
      have hm : ‖D x-D y‖*‖w x‖+‖D y‖*‖w x-w y‖ ≤ (2*B*r)*M+B*(J*r) :=
        add_le_add (mul_le_mul (hDh x y) (hMw x) (norm_nonneg _) (by positivity))
          (mul_le_mul (hD y) (hHw x y) (norm_nonneg _) (by linarith))
      calc
        _ ≤ ‖L‖*(‖V‖*(‖D x-D y‖*‖w x‖+‖D y‖*‖w x-w y‖)) :=
          mul_le_mul_of_nonneg_left (norm_bilinear_difference_le V ..) (norm_nonneg L)
        _ ≤ ‖L‖*(1*((2*B*r)*M+B*(J*r))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hV hm (by positivity) zero_le_one) (norm_nonneg L)
        _ = _ := by ring
    rw [eq, eq, add_sub_add_comm]
    refine (norm_add_le ..).trans ((add_le_add h₁ h₂).trans ?_)
    rw [← add_mul]
    apply mul_le_mul_of_nonneg_right _ hr
    have h2B : 1 ≤ 2*B := by linarith
    have h₁' : 2*B*S+H ≤ (2*B)*T := by
      calc
        _ ≤ (2*B)*S+(2*B)*H := add_le_add le_rfl (le_mul_of_one_le_left hH h2B)
        _ = (2*B)*(S+H) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (by dsimp [T]; linarith) (by linarith)
    have h₂' : 2*B*M+B*J ≤ (2*B)*T := by
      calc
        _ ≤ (2*B)*M+(2*B)*J := add_le_add le_rfl (mul_le_mul_of_nonneg_right (by linarith) hJ)
        _ = (2*B)*(M+J) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (by dsimp [T]; linarith) (by linarith)
    calc
      _ ≤ (2*B)*T+‖L‖*((2*B)*T) := add_le_add h₁' (mul_le_mul_of_nonneg_left h₂' (norm_nonneg L))
      _ = _ := by change _ = (1+‖L‖)*(2*B)*T; ring

/-- The Hölder seminorm of a bounded differentiable field can be controlled
by an arbitrarily small multiple of its derivative bound and a multiple of its size. -/
theorem divCurl_holder_interpolation {α : ℝ} (hα : 0 < α) (hα₁ : α < 1)
    {w : Space → Space} (hw : Differentiable ℝ w) {M D : ℝ}
    (hM : 0 ≤ M) (hD : 0 ≤ D) (hMw : ∀ x, ‖w x‖ ≤ M)
    (hDw : ∀ x, ‖fderiv ℝ w x‖ ≤ D) {r : ℝ} (hr : 0 < r) (x y : Space) :
    ‖w x-w y‖ ≤ (D*r^(1-α)+2*M*r^(-α))*‖x-y‖^α := by
  let s := ‖x-y‖
  have hs : 0 ≤ s := norm_nonneg _
  have hsα : 0 ≤ s^α := Real.rpow_nonneg hs _
  by_cases h : s ≤ r
  · have hLip : ‖w x-w y‖ ≤ D*s := convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hw z) (fun z _ => hDw z) (mem_univ y) (mem_univ x)
    have hpow : s ≤ r^(1-α)*s^α := by
      calc
        s = s^(1-α)*s^α := by
          rw [← Real.rpow_add' hs (by linarith : 1-α+α ≠ 0),
            sub_add_cancel, Real.rpow_one]
        _ ≤ _ := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hs h (by linarith)) hsα
    exact hLip.trans ((mul_le_mul_of_nonneg_left hpow hD).trans (by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hsα))
  · have hpow : 1 ≤ r^(-α)*s^α := by
      rw [Real.rpow_neg hr.le]
      exact (inv_mul_cancel₀ (Real.rpow_pos_of_pos hr α).ne').symm.le.trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hr.le (le_of_not_ge h) hα.le) (by positivity))
    calc
      _ ≤ ‖w x‖+‖w y‖ := norm_sub_le ..
      _ ≤ 2*M := by linarith [hMw x, hMw y]
      _ ≤ (2*M)*(r^(-α)*s^α) := le_mul_of_one_le_right (by positivity) hpow
      _ = (2*M*r^(-α))*s^α := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) hsα

end
end EulerBlowup
