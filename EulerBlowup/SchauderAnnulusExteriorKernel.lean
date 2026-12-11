import EulerBlowup.SchauderAnnulusKernel

/-! Uniform bounds for the far kernel and its first two derivatives. -/

namespace EulerBlowup

open Set Metric
open scoped ContDiff

noncomputable section

private theorem fderiv_homogeneous_neg_nat {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Space → E} {d : ℕ} (hf : ∀ {t : ℝ}, 0 < t → ∀ z, f (t • z) = (t^d)⁻¹ • f z)
    {t : ℝ} (ht : 0 < t) (z : Space) :
    fderiv ℝ f (t • z) = (t^(d+1))⁻¹ • fderiv ℝ f z := by
  have hfun : (fun w => f (t • w)) = (t^d)⁻¹ • f := funext (hf ht)
  have hD : t • fderiv ℝ f (t • z) = (t^d)⁻¹ • fderiv ℝ f z := by
    rw [← fderiv_comp_smul, hfun, fderiv_const_smul_field, Pi.smul_apply]
  calc
    _ = t⁻¹ • (t • fderiv ℝ f (t • z)) := by rw [smul_smul, inv_mul_cancel₀ ht.ne', one_smul]
    _ = (t⁻¹ * (t^d)⁻¹) • fderiv ℝ f z := by rw [hD, smul_smul]
    _ = _ := by rw [pow_succ, mul_inv, mul_comm t⁻¹]

private theorem exists_bound_of_eq_homogeneous_outside_ball {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : Space → E} {d : ℕ}
    (hc : Continuous f) (he : ∀ z, 2 < ‖z‖ → f z = g z)
    (hg : ContinuousOn g (sphere (0 : Space) 1))
    (hh : ∀ {t : ℝ}, 0 < t → ∀ z, g (t • z) = (t^d)⁻¹ • g z) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z, ‖f z‖ ≤ B := by
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : Space) 2).exists_bound_of_continuousOn hc.continuousOn
  obtain ⟨M, hM⟩ := (isCompact_sphere (0 : Space) 1).exists_bound_of_continuousOn hg
  refine ⟨max (max B M) 0, le_max_right _ _, fun z => ?_⟩
  by_cases hz : ‖z‖ ≤ 2
  · exact (hB z (by simpa only [mem_closedBall, dist_zero_right] using hz)).trans
      ((le_max_left B M).trans (le_max_left _ _))
  · let t := ‖z‖
    have ht : 0 < t := by dsimp only [t]; linarith [lt_of_not_ge hz]
    have ht₁ : 1 ≤ t := by dsimp only [t]; linarith [lt_of_not_ge hz]
    let u := t⁻¹ • z
    have hu : u ∈ sphere (0 : Space) 1 := by
      rw [mem_sphere, dist_zero_right]
      dsimp only [u]
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr ht.le), inv_mul_cancel₀ ht.ne']
    have htu : t • u = z := by
      dsimp only [u]
      rw [smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
    rw [he z (lt_of_not_ge hz), ← htu, hh ht, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
    have hi : (t^d)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ ht₁)
    exact (mul_le_of_le_one_left (norm_nonneg (g u)) hi).trans
      ((hM u hu).trans ((le_max_right B M).trans (le_max_left _ _)))

private theorem ne_zero_of_mem_unitSphere {z : Space} (hz : z ∈ sphere (0 : Space) 1) : z ≠ 0 := by
  intro h
  rw [h, mem_sphere, dist_self] at hz
  exact zero_ne_one hz

/-- The kernel with its singularity removed, and both of its derivatives,
are bounded on the whole space. -/
theorem schauderFarKernel_uniform_bounds : ∃ B : ℝ, 0 ≤ B ∧
    ∀ z : Space, ‖schauderFarKernel z‖ ≤ B ∧ ‖fderiv ℝ schauderFarKernel z‖ ≤ B ∧
      ‖fderiv ℝ (fderiv ℝ schauderFarKernel) z‖ ≤ B := by
  have hc : ContDiff ℝ 2 schauderFarKernel :=
    schauderFarKernel_contDiff.of_le (WithTop.coe_le_coe.mpr le_top)
  have hD : ContDiff ℝ 1 (fderiv ℝ schauderFarKernel) := hc.fderiv_right (by norm_num)
  have hχ {z : Space} (hz : z ∈ sphere (0 : Space) 1) : ContDiffAt ℝ 2 newtonGradientKernel z :=
    newtonGradientKernel_contDiffAt_ne (ne_zero_of_mem_unitSphere hz)
  have hχD {z : Space} (hz : z ∈ sphere (0 : Space) 1) :
      ContDiffAt ℝ 1 (fderiv ℝ newtonGradientKernel) z := (hχ hz).fderiv_right (by norm_num)
  obtain ⟨B₀, hB₀, hb₀⟩ := exists_bound_of_eq_homogeneous_outside_ball hc.continuous
    (fun _ hz => (schauderFarKernel_eventuallyEq hz).eq_of_nhds)
    (fun _ hz => (hχ hz).continuousAt.continuousWithinAt) newtonGradientKernel_homogeneous
  have hhom₁ {t : ℝ} (ht : 0 < t) (z : Space) :
      fderiv ℝ newtonGradientKernel (t • z) = (t^3)⁻¹ • fderiv ℝ newtonGradientKernel z :=
    fderiv_homogeneous_neg_nat (d := 2) newtonGradientKernel_homogeneous ht z
  obtain ⟨B₁, _, hb₁⟩ := exists_bound_of_eq_homogeneous_outside_ball hD.continuous
    (fun _ hz => (schauderFarKernel_eventuallyEq hz).fderiv_eq)
    (fun _ hz => (hχD hz).continuousAt.continuousWithinAt) hhom₁
  have hhom₂ {t : ℝ} (ht : 0 < t) (z : Space) : fderiv ℝ (fderiv ℝ newtonGradientKernel) (t • z) =
      (t^4)⁻¹ • fderiv ℝ (fderiv ℝ newtonGradientKernel) z :=
    fderiv_homogeneous_neg_nat (d := 3) hhom₁ ht z
  obtain ⟨B₂, _, hb₂⟩ := exists_bound_of_eq_homogeneous_outside_ball
    (hD.continuous_fderiv one_ne_zero)
    (fun _ hz => ((schauderFarKernel_eventuallyEq hz).fderiv (𝕜 := ℝ)).fderiv_eq)
    (fun _ hz => ((hχD hz).fderiv_right (m := 0) (by norm_num)).continuousAt.continuousWithinAt)
    hhom₂
  refine ⟨max B₀ (max B₁ B₂), hB₀.trans (le_max_left _ _), fun z => ⟨?_, ?_, ?_⟩⟩
  · exact (hb₀ z).trans (le_max_left _ _)
  · exact (hb₁ z).trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact (hb₂ z).trans ((le_max_right _ _).trans (le_max_right _ _))

end

end EulerBlowup
