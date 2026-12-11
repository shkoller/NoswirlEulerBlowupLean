import EulerBlowup.DivCurlSchauderInversion
import EulerBlowup.DivCurlSchauderLocalization
import EulerBlowup.SchauderQuantitative

/-! The static inhomogeneous div–curl Schauder estimate on the whole space. -/

namespace EulerBlowup
open Set Metric ContinuousLinearMap
noncomputable section

local notation "G" => Space →L[ℝ] Space
local notation "e" => fun i : Fin 3 => (EuclideanSpace.single i (1 : ℝ) : Space)

private theorem compact_div_curl_schauder {α : ℝ} (hα : 0 < α) (hα₁ : α < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {w : Space → Space} {A : ℝ}, ContDiff ℝ 1 w →
      tsupport w ⊆ closedBall (0 : Space) 2 → 0 ≤ A →
      (∀ x, ‖(fderiv ℝ w x).trace ℝ Space‖ ≤ A ∧ ‖velocityCurl w x‖ ≤ A) →
      (∀ x y, ‖(fderiv ℝ w x).trace ℝ Space-(fderiv ℝ w y).trace ℝ Space‖ ≤ A*‖x-y‖^α ∧
        ‖velocityCurl w x-velocityCurl w y‖ ≤ A*‖x-y‖^α) →
      (∀ x, ‖fderiv ℝ w x‖ ≤ C*A) ∧
        ∀ x y, ‖fderiv ℝ w x-fderiv ℝ w y‖ ≤ (C*A)*‖x-y‖^α := by
  obtain ⟨C, hC, hBS⟩ := biotSavart_uniform_holder_estimates hα hα₁ 2
  refine ⟨5*C, by positivity, ?_⟩
  intro w A hw hs hA hSize hHold
  have hs' : HasCompactSupport w := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall _ _) ((subset_tsupport _).trans hs)
  have hsD : tsupport (fderiv ℝ w) ⊆ closedBall (0 : Space) 2 :=
    (tsupport_fderiv_subset ℝ).trans hs
  let d (x : Space) : ℝ := divCurlTrace (fderiv ℝ w x)
  let v := divCurlBiotSavart (velocityCurl w)
  let Q (j : Fin 3) := cartesianCrossCLM (e j)
  let u (j : Fin 3) := divCurlBiotSavart (fun x => d x • e j)
  have hdc : Continuous (fderiv ℝ w) := hw.continuous_fderiv one_ne_zero
  have hc := curlOfGradient.continuous.comp hdc
  have hcs := (tsupport_comp_subset (map_zero curlOfGradient) (fderiv ℝ w)).trans hsD
  obtain ⟨hv, hvd, hvh⟩ := hBS hc hcs hA hA (fun x => (hSize x).2) (fun x y => (hHold x y).2)
  have hv₁ : ContDiff ℝ 1 v := hv
  have heb (j : Fin 3) : ‖e j‖ = 1 := by
    exact (PiLp.norm_single 2 (fun _ : Fin 3 => ℝ) j (1 : ℝ)).trans norm_one
  have hQ (j : Fin 3) : ‖Q j‖ ≤ 1 := by
    calc
      _ ≤ ‖cartesianCrossCLM‖*‖e j‖ := cartesianCrossCLM.le_opNorm _
      _ ≤ 1 := by rw [heb, mul_one]; exact norm_cartesianCrossCLM_le
  have hu (j : Fin 3) : ContDiff ℝ 1 (u j) ∧
      (∀ x, ‖fderiv ℝ (u j) x‖ ≤ C*(A+A)) ∧
      ∀ x y, ‖fderiv ℝ (u j) x-fderiv ℝ (u j) y‖ ≤ C*(A+A)*‖x-y‖^α := by
    have hdc' : Continuous d := divCurlTrace.continuous.comp hdc
    have hds : tsupport d ⊆ closedBall (0 : Space) 2 :=
      (tsupport_comp_subset (map_zero divCurlTrace) (fderiv ℝ w)).trans hsD
    have hSu : tsupport (fun x => d x • e j) ⊆ closedBall (0 : Space) 2 :=
      (tsupport_smul_subset_left d (fun _ => e j)).trans hds
    have hbu (x : Space) : ‖d x • e j‖ ≤ A := by
      rw [norm_smul, heb, mul_one]
      exact (hSize x).1
    have hhu (x y : Space) : ‖d x • e j-d y • e j‖ ≤ A*‖x-y‖^α := by
      rw [← sub_smul, norm_smul, heb, mul_one]
      exact (hHold x y).1
    obtain ⟨hu₁, hud, huh⟩ := hBS (hdc'.smul continuous_const) hSu hA hA hbu hhu
    exact ⟨hu₁, fun x => (hud x).2, huh⟩
  let U (j : Fin 3) (x : Space) := (Q j).comp (fderiv ℝ (u j) x)
  let V (x : Space) := fderiv ℝ v x
  have hU₁ (j : Fin 3) (x : Space) : ‖U j x‖ ≤ C*(A+A) :=
    (opNorm_comp_le ..).trans ((mul_le_mul (hQ j) ((hu j).2.1 x) (norm_nonneg _) zero_le_one).trans_eq
      (one_mul _))
  have hU₂ (j : Fin 3) (x y : Space) : ‖U j x-U j y‖ ≤ C*(A+A)*‖x-y‖^α := by
    have he : U j x-U j y = (Q j).comp (fderiv ℝ (u j) x-fderiv ℝ (u j) y) := by
      ext z
      simp [U]
    rw [he]
    exact (opNorm_comp_le ..).trans ((mul_le_mul (hQ j) ((hu j).2.2 x y) (norm_nonneg _) zero_le_one).trans_eq
      (one_mul _))
  have hD (x : Space) : fderiv ℝ w x = V x-(1/2 : ℝ) • ∑ j : Fin 3, U j x := by
    have hSum : HasFDerivAt (fun z => ∑ j : Fin 3, Q j (u j z)) (∑ j : Fin 3, U j x) x :=
      HasFDerivAt.fun_sum (fun j _ => (Q j).hasFDerivAt.comp x (((hu j).1.differentiable one_ne_zero x).hasFDerivAt))
    have hh := (hv₁.differentiable one_ne_zero x).hasFDerivAt.sub (hSum.const_smul (1/2 : ℝ))
    change HasFDerivAt (fun z => v z-(1/2 : ℝ) • ∑ j : Fin 3, Q j (u j z)) _ x at hh
    rw [divCurlBiotSavart_reconstruct hw hs']
    exact hh.fderiv
  have hSumBound (F : Fin 3 → G) (b : ℝ) (h : ∀ j, ‖F j‖ ≤ b) :
      ‖∑ j, F j‖ ≤ 3*b := by
    refine (norm_sum_le ..).trans ?_
    simp only [Fin.sum_univ_three]
    linarith [h 0, h 1, h 2]
  have hhalf : ‖(1/2 : ℝ)‖ = 1/2 := by norm_num
  refine ⟨fun x => ?_, fun x y => ?_⟩
  · rw [hD]
    calc
      _ ≤ ‖V x‖+‖(1/2 : ℝ) • ∑ j : Fin 3, U j x‖ := norm_sub_le ..
      _ ≤ C*(A+A)+(1/2)*(3*(C*(A+A))) := by
        rw [norm_smul, hhalf]
        exact add_le_add (hvd x).2 (mul_le_mul_of_nonneg_left (hSumBound _ _ (fun j => hU₁ j x)) (by norm_num))
      _ = _ := by ring
  · have hsums : (1/2 : ℝ) • (∑ j : Fin 3, U j x) - (1/2 : ℝ) • (∑ j : Fin 3, U j y) =
        (1/2 : ℝ) • ∑ j : Fin 3, (U j x-U j y) := by
      rw [Finset.sum_sub_distrib, smul_sub]
    rw [hD, hD, sub_sub_sub_comm, hsums]
    calc
      _ ≤ ‖V x-V y‖+‖(1/2 : ℝ) • ∑ j : Fin 3, (U j x-U j y)‖ := norm_sub_le ..
      _ ≤ C*(A+A)*‖x-y‖^α+(1/2)*(3*(C*(A+A)*‖x-y‖^α)) := by
        rw [norm_smul, hhalf]
        exact add_le_add (hvh x y) (mul_le_mul_of_nonneg_left (hSumBound _ _ (fun j => hU₂ j x y)) (by norm_num))
      _ = _ := by ring

/-- Uniform control of the derivative and its Hölder seminorm in terms of
velocity size and the sizes and Hölder seminorms of its divergence and curl.
The derivative is assumed bounded so the cutoff error can be absorbed in the estimate. -/
theorem div_curl_schauder {α : ℝ} (hα : 0 < α) (hα₁ : α < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {w : Space → Space} {M S H : ℝ}, ContDiff ℝ 1 w →
      (∃ D : ℝ, ∀ x, ‖fderiv ℝ w x‖ ≤ D) → 0 ≤ M → 0 ≤ S → 0 ≤ H →
      (∀ x, ‖w x‖ ≤ M) →
      (∀ x, ‖(fderiv ℝ w x).trace ℝ Space‖ ≤ S ∧ ‖velocityCurl w x‖ ≤ S) →
      (∀ x y, ‖(fderiv ℝ w x).trace ℝ Space-(fderiv ℝ w y).trace ℝ Space‖ ≤ H*‖x-y‖^α ∧
        ‖velocityCurl w x-velocityCurl w y‖ ≤ H*‖x-y‖^α) →
      (∀ x, ‖fderiv ℝ w x‖ ≤ C*(M+S+H)) ∧
        ∀ x y, ‖fderiv ℝ w x-fderiv ℝ w y‖ ≤ (C*(M+S+H))*‖x-y‖^α := by
  obtain ⟨K, hK, hCompact⟩ := compact_div_curl_schauder hα hα₁
  obtain ⟨B, hB, hCutoff⟩ := divCurl_cutoff_sources hα.le hα₁.le
  let L := max ‖divCurlTrace‖ ‖curlOfGradient‖
  have hL : 0 ≤ L := (norm_nonneg divCurlTrace).trans (le_max_left ..)
  let A := (1+L)*B
  have hA : 0 < A := mul_pos (by linarith) (by linarith)
  let P := K*A
  have hP : 0 < P := mul_pos hK hA
  let r := (1/(2*P))^((1-α)⁻¹)
  have hr : 0 < r := Real.rpow_pos_of_pos (by positivity) _
  have hr' : r^(1-α) = 1/(2*P) :=
    Real.rpow_inv_rpow (by positivity) (by linarith : 1-α ≠ 0)
  let C₀ := 2*P*(1+2*r^(-α))
  have hC₀ : 0 < C₀ := by dsimp [C₀]; positivity
  refine ⟨2*C₀, by positivity, ?_⟩
  intro w M S H hw hBound hM hS hH hMw hSources hHolder
  let D := sSup (range fun x => ‖fderiv ℝ w x‖)
  have hBA : BddAbove (range fun x => ‖fderiv ℝ w x‖) := by
    obtain ⟨d, hd⟩ := hBound
    exact ⟨d, fun _ ⟨x, hx⟩ => hx ▸ hd x⟩
  have hDw (x : Space) : ‖fderiv ℝ w x‖ ≤ D := le_csSup hBA (mem_range_self x)
  have hD : 0 ≤ D := (norm_nonneg _).trans (hDw 0)
  let J := D*r^(1-α)+2*M*r^(-α)
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  have hJw (x y : Space) : ‖w x-w y‖ ≤ J*‖x-y‖^α :=
    divCurl_holder_interpolation hα hα₁ (hw.differentiable one_ne_zero) hM hD hMw hDw hr x y
  let T := M+S+H+J
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have loc (x : Space) : ‖fderiv ℝ w x‖ ≤ P*T ∧
      ∀ y, ‖x-y‖ < 1 → ‖fderiv ℝ w x-fderiv ℝ w y‖ ≤ (P*T)*‖x-y‖^α := by
    let w₀ := fun z : Space => w (z+x)
    let W := fun z : Space => schauderCutoff z • w₀ z
    have hw₀ : ContDiff ℝ 1 w₀ := hw.comp (contDiff_id.add contDiff_const)
    have hW : ContDiff ℝ 1 W :=
      (schauderCutoff_contDiff.of_le (WithTop.coe_le_coe.mpr le_top)).smul hw₀
    have hder (z : Space) : fderiv ℝ w₀ z = fderiv ℝ w (z+x) := by
      have hd := (hw.differentiable one_ne_zero (z+x)).hasFDerivAt.comp z
        ((hasFDerivAt_id (𝕜 := ℝ) z).add_const x)
      simpa [w₀] using hd.fderiv
    have hb (F : G →L[ℝ] ℝ) (hF : ‖F‖ ≤ L)
        (hS₀ : ∀ z, ‖F (fderiv ℝ w₀ z)‖ ≤ S)
        (hH₀ : ∀ z z', ‖F (fderiv ℝ w₀ z)-F (fderiv ℝ w₀ z')‖ ≤ H*‖z-z'‖^α) :=
      hCutoff F hw₀ hM hS hH hJ (fun z => hMw (z+x)) (fun z z' => by
        simpa [w₀] using hJw (z+x) (z'+x)) hS₀ hH₀
    have hdiv := hb divCurlTrace (le_max_left ..)
      (fun z => by rw [hder]; exact (hSources (z+x)).1)
      (fun z z' => by rw [hder, hder]; simpa using (hHolder (z+x) (z'+x)).1)
    have hcurl := hCutoff curlOfGradient hw₀ hM hS hH hJ (fun z => hMw (z+x))
      (fun z z' => by simpa [w₀] using hJw (z+x) (z'+x))
      (fun z => by rw [hder]; exact (hSources (z+x)).2)
      (fun z z' => by rw [hder, hder]; simpa using (hHolder (z+x) (z'+x)).2)
    have hCmp {U : ℝ} (hU : U ≤ L) : (1+U)*B*T ≤ A*T :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (add_le_add le_rfl hU) (by linarith)) hT
    have hWs (z : Space) : ‖(fderiv ℝ W z).trace ℝ Space‖ ≤ A*T ∧ ‖velocityCurl W z‖ ≤ A*T :=
      ⟨(hdiv.1 z).trans (hCmp (le_max_left ..)), (hcurl.1 z).trans (hCmp (le_max_right ..))⟩
    have hWh (z z' : Space) :
        ‖(fderiv ℝ W z).trace ℝ Space-(fderiv ℝ W z').trace ℝ Space‖ ≤ (A*T)*‖z-z'‖^α ∧
        ‖velocityCurl W z-velocityCurl W z'‖ ≤ (A*T)*‖z-z'‖^α :=
      ⟨(hdiv.2 z z').trans (mul_le_mul_of_nonneg_right (hCmp (le_max_left ..)) (by positivity)),
        (hcurl.2 z z').trans (mul_le_mul_of_nonneg_right (hCmp (le_max_right ..)) (by positivity))⟩
    obtain ⟨h1, h2⟩ := hCompact hW (divCurl_cutoff_support w₀) (mul_nonneg hA.le hT) hWs hWh
    have h0 : fderiv ℝ W 0 = fderiv ℝ w x := by
      change fderiv ℝ (fun z => schauderCutoff z • w₀ z) 0 = _
      rw [divCurl_cutoff_fderiv (by simp : ‖(0 : Space)‖ < 1), hder, zero_add]
    have hPT : K*(A*T) = P*T := by dsimp [P]; ring
    refine ⟨by simpa only [h0, hPT] using h1 0, fun y hy => ?_⟩
    have hRy : ‖y-x‖ < 1 := by simpa only [norm_sub_rev] using hy
    have hY : fderiv ℝ W (y-x) = fderiv ℝ w y := by
      change fderiv ℝ (fun z => schauderCutoff z • w₀ z) (y-x) = _
      rw [divCurl_cutoff_fderiv hRy, hder, sub_add_cancel]
    simpa only [h0, hY, hPT, zero_sub, neg_sub] using h2 0 (y-x)
  have hDT : D ≤ P*T := csSup_le (range_nonempty _) (fun _ ⟨x, hx⟩ => hx ▸ (loc x).1)
  have hPTeq : P*T = P*((M+S+H)+2*M*r^(-α)) + D/2 := by
    dsimp only [T, J]
    rw [hr']
    field_simp [hP.ne']
    ring
  have hPTest : P*T ≤ (C₀/2)*(M+S+H)+D/2 := by
    rw [hPTeq]
    refine add_le_add ?_ le_rfl
    have hBase : M ≤ M+S+H := by linarith
    calc
      _ ≤ P*((M+S+H)+2*(M+S+H)*r^(-α)) := by gcongr
      _ = (C₀/2)*(M+S+H) := by dsimp only [C₀]; ring
  have hDA : D ≤ C₀*(M+S+H) := by linarith only [hDT, hPTest]
  have hPA : P*T ≤ C₀*(M+S+H) := by linarith only [hPTest, hDA]
  have hN : 0 ≤ C₀*(M+S+H) := by positivity
  refine ⟨fun x => (hDw x).trans (hDA.trans (by linarith)), fun x y => ?_⟩
  by_cases hn : ‖x-y‖ < 1
  · exact ((loc x).2 y hn).trans (mul_le_mul_of_nonneg_right (hPA.trans (by linarith)) (by positivity))
  · calc
      _ ≤ ‖fderiv ℝ w x‖+‖fderiv ℝ w y‖ := norm_sub_le ..
      _ ≤ C₀*(M+S+H)+C₀*(M+S+H) := add_le_add ((hDw x).trans hDA) ((hDw y).trans hDA)
      _ ≤ (C₀*(M+S+H)+C₀*(M+S+H))*‖x-y‖^α :=
        le_mul_of_one_le_right (add_nonneg hN hN) (Real.one_le_rpow (le_of_not_gt hn) hα.le)
      _ = _ := by ring

end
end EulerBlowup
