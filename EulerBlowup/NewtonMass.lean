import EulerBlowup.NewtonPotential
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! The radial density obtained by applying the negative Laplacian to
the regularized inverse distance. -/

namespace EulerBlowup
open MeasureTheory Filter Set Metric
open scoped Topology
noncomputable section

def newtonMassKernel (e : ℝ) (z : Space) : ℝ := 3 * e / Real.sqrt (‖z‖^2 + e)^5

private def radialPrimitive (e r : ℝ) := (r / Real.sqrt (r^2+e))^3

private theorem radialPrimitive_hasDerivAt {e : ℝ} (he : 0 < e) (r : ℝ) :
    HasDerivAt (radialPrimitive e) (r^2 * (3 * e / Real.sqrt (r^2+e)^5)) r := by
  have hp : 0 < r^2+e := by positivity
  have hd := (((hasDerivAt_id r).pow 2).add_const e).sqrt hp.ne'
  have h := ((hasDerivAt_id r).div hd (Real.sqrt_pos.2 hp).ne').pow 3
  apply h.congr_deriv
  simp only [Pi.pow_apply, Pi.div_apply, id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one]
  have hn := (Real.sqrt_pos.2 hp).ne'
  field_simp
  nlinarith [Real.sq_sqrt hp.le, sq_nonneg r]

private theorem radialPrimitive_tendsto {e : ℝ} (he : 0 < e) :
    Tendsto (radialPrimitive e) atTop (𝓝 1) := by
  have h : Tendsto (fun r : ℝ => (Real.sqrt (1 + e * (r⁻¹)^2))⁻¹ ^ 3) atTop (𝓝 1) := by
    have h₀ := ((tendsto_inv_atTop_zero (𝕜 := ℝ)).pow 2).const_mul e
    have h₁ := (tendsto_const_nhds (x := (1:ℝ))).add h₀
    simpa using (h₁.sqrt.inv₀ (by simp)).pow 3
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
  have hsq : 1 + e * r⁻¹ ^ 2 = (r^2+e)/r^2 := by field_simp
  rw [hsq, Real.sqrt_div (by positivity), Real.sqrt_sq hr.le, inv_div]
  rfl

private theorem newtonMassKernel_radial_integrable {e : ℝ} (he : 0 < e) :
    IntegrableOn (fun r : ℝ => r^2*(3*e / Real.sqrt (r^2+e)^5)) (Ioi 0) :=
  integrableOn_Ioi_deriv_of_nonneg' (fun r _ => radialPrimitive_hasDerivAt he r)
    (fun r _ => by positivity) (radialPrimitive_tendsto he)

theorem newtonMassKernel_integrable {e : ℝ} (he : 0 < e) :
    Integrable (newtonMassKernel e) volume := by
  apply (integrable_fun_norm_addHaar (volume : Measure Space)
    (f := fun r : ℝ => 3 * e / Real.sqrt (r^2+e)^5)).2
  simpa using newtonMassKernel_radial_integrable he

theorem integral_newtonMassKernel {e : ℝ} (he : 0 < e) :
    ∫ z, newtonMassKernel e z = 4 * Real.pi := by
  have hm := integral_Ioi_of_hasDerivAt_of_nonneg' (a := 0)
    (fun r _ => radialPrimitive_hasDerivAt he r) (fun r _ => by positivity) (radialPrimitive_tendsto he)
  change (∫ z : Space, (fun r : ℝ => 3*e/Real.sqrt (r^2+e)^5) ‖z‖) = _
  rw [integral_fun_norm_addHaar (volume : Measure Space) (fun r : ℝ => 3*e/Real.sqrt (r^2+e)^5)]
  simp only [finrank_euclideanSpace_fin, Nat.reduceSub, nsmul_eq_mul, smul_eq_mul] at *
  rw [hm]
  simp [Measure.real, radialPrimitive, ENNReal.toReal_ofReal (by positivity : 0 ≤ Real.pi*4/3)]
  ring

private theorem newtonMassKernel_scale {δ : ℝ} (hδ : 0 < δ) (z : Space) :
    newtonMassKernel (δ^2) (δ • z) = (δ^3)⁻¹ * newtonMassKernel 1 z := by
  unfold newtonMassKernel
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hδ]
  rw [show (δ * ‖z‖)^2 + δ^2 = δ^2 * (‖z‖^2+1) by ring,
    Real.sqrt_mul (sq_nonneg δ), Real.sqrt_sq hδ.le]
  have hp : 0 < Real.sqrt (‖z‖^2+1) := by positivity
  field_simp

theorem newtonMassKernel_approximation {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {ω : Space → E} (hc : Continuous ω)
    (hb : ∃ M : ℝ, ∀ y, ‖ω y‖ ≤ M) (x : Space) {δ : ℕ → ℝ}
    (hp : ∀ n, 0 < δ n) (ht : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun n => ∫ z, newtonMassKernel ((δ n)^2) z • ω (x-z)) atTop
      (𝓝 ((4*Real.pi) • ω x)) := by
  obtain ⟨M, hM⟩ := hb
  let f := fun n (z : Space) => newtonMassKernel 1 z • ω (x - δ n • z)
  have hkernel : Continuous (newtonMassKernel 1) := by
    unfold newtonMassKernel
    apply Continuous.div continuous_const
    · fun_prop
    · intro z
      positivity
  have h := tendsto_integral_of_dominated_convergence (μ := volume)
    (fun z => newtonMassKernel 1 z * M) (F := f) (f := fun z => newtonMassKernel 1 z • ω x)
    (fun n => (hkernel.smul (hc.comp (continuous_const.sub (continuous_id.const_smul (δ n))))).aestronglyMeasurable)
    ((newtonMassKernel_integrable zero_lt_one).mul_const M)
    (fun n => .of_forall fun z => by
      have hpos : 0 ≤ newtonMassKernel 1 z := by unfold newtonMassKernel; positivity
      simp only [f, norm_smul, Real.norm_eq_abs, abs_of_nonneg hpos]
      exact mul_le_mul_of_nonneg_left (hM _) hpos)
    (.of_forall fun z => by simpa only [zero_smul, sub_zero] using
      ((hc.continuousAt.tendsto.comp (tendsto_const_nhds.sub (ht.smul_const z))).const_smul (newtonMassKernel 1 z)))
  rw [integral_smul_const, integral_newtonMassKernel zero_lt_one] at h
  apply h.congr
  intro n
  let g := fun z : Space => newtonMassKernel ((δ n)^2) z • ω (x-z)
  have he := volume.integral_comp_smul_of_nonneg g (δ n) (hR := (hp n).le)
  have hscale : (fun z => g (δ n • z)) = fun z => ((δ n)^3)⁻¹ • f n z := by
    funext z
    simp only [g, f, newtonMassKernel_scale (hp n), smul_smul]
  rw [hscale, integral_smul, finrank_euclideanSpace_fin] at he
  exact (smul_right_injective _ (inv_ne_zero (pow_ne_zero 3 (hp n).ne'))) he

end
end EulerBlowup
