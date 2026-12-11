import EulerBlowup.NewtonPotential
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Local uniform convergence of a convolution of a compact source with
kernels converging in the integral norm on each closed ball. -/

namespace EulerBlowup
open MeasureTheory Filter Set Metric
open scoped Topology Convolution
noncomputable section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem convolution_tendstoUniformlyOn_ball (L : E →L[ℝ] Space →L[ℝ] F)
    {ω : Space → Space} (hc : Continuous ω) (hs : HasCompactSupport ω)
    {K : ℕ → Space → E} {K₀ : Space → E}
    (hi : ∀ n, LocallyIntegrable (K n) volume) (hi₀ : LocallyIntegrable K₀ volume)
    (hconv : ∀ A : ℝ, Tendsto (fun n => ∫ z in closedBall (0 : Space) A,
      ‖K n z - K₀ z‖) atTop (𝓝 0)) (a : Space) :
    TendstoUniformlyOn (fun n => (K n ⋆[L, volume] ω)) (K₀ ⋆[L, volume] ω)
      atTop (ball a 1) := by
  obtain ⟨R, hR⟩ := hs.isBounded.subset_closedBall (0 : Space)
  obtain ⟨M, hM⟩ := hs.exists_bound_of_continuous hc
  let A := ‖a‖ + 1 + R
  let S := closedBall (0 : Space) A
  have hsup (x : Space) (hx : x ∈ ball a 1) (z : Space) (hz : z ∉ S) :
      ω (x-z) = 0 := by
    by_contra hw
    have hb := hR (subset_tsupport _ hw)
    rw [mem_closedBall_zero_iff] at hb
    have hx' : ‖x-a‖ < 1 := by simpa [dist_eq_norm] using hx
    have hnx := norm_sub_norm_le x a
    have hzx := norm_sub_norm_le z x
    rw [norm_sub_rev z x] at hzx
    exact hz (mem_closedBall_zero_iff.mpr (by dsimp [A]; linarith))
  have hbound (n : ℕ) (x : Space) (hx : x ∈ ball a 1) :
      dist ((K₀ ⋆[L, volume] ω) x) ((K n ⋆[L, volume] ω) x) ≤
        (‖L‖ * M) * ∫ z in S, ‖K n z - K₀ z‖ := by
    rw [dist_comm, dist_eq_norm, convolution_def, convolution_def,
      ← integral_sub (hs.convolutionExists_right L (hi n) hc x)
        (hs.convolutionExists_right L hi₀ hc x)]
    have hiS := ((hi n).sub hi₀).integrableOn_isCompact (isCompact_closedBall (0 : Space) A)
    rw [← integral_const_mul]
    rw [← integral_indicator measurableSet_closedBall]
    apply norm_integral_le_of_norm_le ((integrable_indicator_iff measurableSet_closedBall).2 (hiS.norm.const_mul _))
    filter_upwards with z
    by_cases hz : z ∈ S
    · rw [indicator_of_mem hz, ← ContinuousLinearMap.sub_apply, ← map_sub]
      calc
        _ ≤ ‖L‖ * ‖K n z - K₀ z‖ * ‖ω (x-z)‖ := L.le_opNorm₂ _ _
        _ ≤ _ := by
          calc
            _ ≤ ‖L‖ * ‖K n z - K₀ z‖ * M := by gcongr; exact hM _
            _ = _ := by simp only [Pi.sub_apply]; ring
    · change z ∉ closedBall 0 A at hz
      simp [hsup x hx z hz, hz]
  have hto := (hconv A).const_mul (‖L‖ * M)
  rw [mul_zero] at hto
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [hto.eventually_lt_const hε] with n hn x hx
  exact (hbound n x hx).trans_lt hn

omit [NormedSpace ℝ E] in
/-- Dominated convergence gives integral-norm convergence on every closed ball. -/
theorem kernel_integral_norm_tendsto_zero {K : ℕ → Space → E} {K₀ : Space → E}
    {b : Space → ℝ} (hi : ∀ n, LocallyIntegrable (K n) volume)
    (hi₀ : LocallyIntegrable K₀ volume) (hb : LocallyIntegrable b volume)
    (hbound : ∀ n, ∀ᵐ z ∂volume, ‖K n z‖ ≤ b z ∧ ‖K₀ z‖ ≤ b z)
    (hlim : ∀ᵐ z ∂volume, Tendsto (fun n => K n z) atTop (𝓝 (K₀ z))) (A : ℝ) :
    Tendsto (fun n => ∫ z in closedBall (0 : Space) A, ‖K n z - K₀ z‖) atTop (𝓝 0) := by
  let μ := volume.restrict (closedBall (0 : Space) A)
  have ht := tendsto_integral_of_dominated_convergence (μ := μ) (fun z => b z + b z)
    (F := fun n z => ‖K n z - K₀ z‖) (f := fun _ => (0 : ℝ))
    (fun n => (((hi n).sub hi₀).integrableOn_isCompact (isCompact_closedBall _ A)).norm.aestronglyMeasurable)
    ((hb.add hb).integrableOn_isCompact (isCompact_closedBall _ A))
    (fun n => (ae_restrict_of_ae (s := closedBall (0 : Space) A) (hbound n)).mono
      (fun z hz => by simpa only [Real.norm_of_nonneg (norm_nonneg _)] using
        (norm_sub_le (K n z) (K₀ z)).trans (add_le_add hz.1 hz.2)))
    ((ae_restrict_of_ae (s := closedBall (0 : Space) A) hlim).mono
      (fun z hz => by simpa using (hz.sub_const (K₀ z)).norm))
  simpa only [integral_zero] using ht

end
end EulerBlowup
