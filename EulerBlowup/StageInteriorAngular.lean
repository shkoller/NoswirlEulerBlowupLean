import EulerBlowup.GreenStageVariation
import EulerBlowup.FinerAngular

/-! Angular transport by the coarser vorticity strictly inside the moving sphere. -/
namespace EulerBlowup
open Set MeasureTheory Real
noncomputable section
local notation "Plane" => ℝ × ℝ

/-- The division by the distance of the observing particle cancels against
the zero of the interior velocity at the origin. -/
theorem interior_angular_integral {α ρ K : ℝ} (χ : RingCutoff) (hp : 0<α) (hα : α<1/3)
    (n : ℕ) {φ : Plane → Plane} {q : ℝ → ℝ → ℝ} (hφ : Continuous φ)
    (hc : Continuous (azimuthalVorticity q)) (hsp : HasCompactSupport (azimuthalVorticity q))
    (ho : ∀ r z, q r (-z) = -q r z) (hρ : 0<ρ) (hK : 0≤K)
    (hsource : ∀ y∈reflectedCylindricalRing (coarseInteriorImage α χ φ n ρ),
      ‖y‖<ρ ∧ ‖azimuthalVorticity q y‖*ρ ≤ K*cylindricalRadius y)
    (hx : ∀ Y∈upperRing α χ (n+1), 0<(φ Y).1 ∧ 0<(φ Y).2 ∧ meridionalRadius (φ Y)≤ρ/2) :
    let μ := ringMeasure α χ (n+1)
    let v := fun Y => reflectedCutVelocity q (coarseInteriorImage α χ φ n ρ) (meridionalEmbedding (φ Y))
    let f := fun Y => angularMultiplier ((φ Y).1/(φ Y).2)*
        (((φ Y).2*v Y 0-(φ Y).1*v Y 2)/(φ Y).2^2)
    Integrable f μ ∧ |∫ Y, f Y ∂μ| ≤ 260*K*μ.real univ := by
  let μ := ringMeasure α χ (n+1)
  letI := ringMeasure_isFiniteMeasure α χ (n+1) hp hα
  let v := fun Y => reflectedCutVelocity q (coarseInteriorImage α χ φ n ρ) (meridionalEmbedding (φ Y))
  let f := fun Y => angularMultiplier ((φ Y).1/(φ Y).2)*
        (((φ Y).2*v Y 0-(φ Y).1*v Y 2)/(φ Y).2^2)
  have hv : Measurable v := (measurable_reflectedCutVelocity hc _).comp
    (meridionalEmbedding.continuous.comp hφ).measurable
  have coord i := (PiLp.continuous_apply 2 _ i).measurable.comp hv
  have hf : Measurable f := (angularMultiplier_continuous.measurable.comp (hφ.fst.measurable.div hφ.snd.measurable)).mul
    (((hφ.snd.measurable.mul (coord 0)).sub (hφ.fst.measurable.mul (coord 2))).div (hφ.snd.measurable.pow_const 2))
  have bound : ∀ᵐ Y ∂μ, ‖f Y‖≤260*K := by
    filter_upwards [ringMeasure_ae_mem_upperRing α χ (n+1)] with Y hy
    obtain ⟨hr,hz,hb⟩ := hx Y hy
    have hrad := meridionalRadius_pos (x:=φ Y) (fun e => hz.ne' (by simp [e]))
    have hw := (coarseInterior_velocity_bounds χ hp hα n hφ hc hsp ho hρ hK hsource (φ Y)
      hr.le hz.le ((exterior_embedding_norm _).le.trans hb)).1
    rw [exterior_embedding_norm] at hw
    rw [Real.norm_eq_abs]
    calc _ ≤ 13*‖v Y‖*(meridionalRadius (φ Y))⁻¹ := angular_velocity_bound _ hz _
         _ ≤ 13*(20*K*meridionalRadius (φ Y))*(meridionalRadius (φ Y))⁻¹ := by gcongr
         _ = _ := by field_simp;ring
  have hi := integrable_const (μ:=μ) (260*K)
  refine ⟨hi.mono' hf.aestronglyMeasurable bound,?_⟩
  simpa only [Real.norm_eq_abs,integral_const,smul_eq_mul,mul_comm (μ.real univ)] using
    norm_integral_le_of_norm_le hi bound

/-- Uniform time cost, including the full first trial time. -/
theorem interior_angular_time_bound {α s : ℝ} (hp : 0<α) (hα : α<1/3) (n : ℕ)
    (hs : 0≤s) (hcap : s ≤ 2*((10:ℝ)^22*lambda α)^8) :
    let K := 5*(4000*sqrt (lambda α*((2:ℝ)^(n+2)-1)))*
      (initialR α n^(α-1)*supportClockFloor α n*initialZ α (n+1))
    s*(260*K) < exp (-103:ℝ) := by
  let K := 5*(4000*sqrt (lambda α*((2:ℝ)^(n+2)-1)))*
      (initialR α n^(α-1)*supportClockFloor α n*initialZ α (n+1))
  have hK : 0≤K := by dsimp [K,supportClockFloor];positivity [initialR_pos α hp hα n,initialZ_pos α (n+1)]
  have hR := initialR_pos α hp hα (n+1)
  have hR₁ := (initialR_le_initialZ α hp hα (n+1)).trans ((initialZ_le_geometric α hp hα (n+1)).trans
    (pow_le_one₀ (by norm_num) (by norm_num)))
  have hlog := log_nonneg ((one_le_div hR).mpr hR₁)
  have H := stage_interior_coefficient hp hα n hs hcap
  change s*(260*K) < _
  have hl : 528*s*K*(1+8*log (1/initialR α (n+1))) < exp (-103:ℝ) := by
    simpa only [K,supportClockFloor,mul_assoc] using H
  nlinarith only [hl,mul_nonneg hs hK,mul_nonneg (mul_nonneg hs hK) hlog]

end
end EulerBlowup
