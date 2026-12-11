import EulerBlowup.GreenPairEvolution
import EulerBlowup.InteriorComponents

/-! Absolute integrability and Fubini for the first variation induced by a
bounded measurable velocity on a single transported vortex ring. -/
namespace EulerBlowup
open Set MeasureTheory MeasureTheory.Measure Real
noncomputable section
local notation "Plane" => ℝ × ℝ

theorem measurable_reflectedCutVelocity {q : ℝ → ℝ → ℝ} (hc : Continuous (azimuthalVorticity q))
    (B : Set Plane) : Measurable (reflectedCutVelocity q B) := by
  unfold reflectedCutVelocity
  exact (measurable_const.smul ((biotIntegrand_measurable hc).stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict (reflectedCylindricalRing B))).measurable)

/-- The field V is expressed in initial labels and may have a discontinuity
at a cut in the inducing labels. Only measurability and a bound at the
observing labels are needed for the exchange. -/
theorem ring_green_field_variation {α c : ℝ} (χ : RingCutoff) (hp : 0<α) (hα : α<1/3) (n : ℕ)
    {φ : Plane → Plane} {q : ℝ → ℝ → ℝ} (hc : Continuous (azimuthalVorticity q))
    (hs : HasCompactSupport (azimuthalVorticity q)) (ho : ∀ r z, q r (-z) = -q r z)
    (hφ : Continuous φ) (hd : ∀ Y∈upperRing α χ n, DifferentiableAt ℝ φ Y)
    (hpos : ∀ Y∈upperRing α χ n, 0<(φ Y).1 ∧ 0<(φ Y).2)
    (hj : ∀ Y∈upperRing α χ n, (φ Y).1*LinearMap.det (fderiv ℝ φ Y).toLinearMap=Y.1)
    (ht : ∀ Y∈upperRing α χ n, q (φ Y).1 (φ Y).2=(φ Y).1/Y.1*initialVorticity α χ Y.1 Y.2)
    (hsep₀ : 0<c) (hsep : ∀ Y∈upperRing α χ n, ∀ Z∈upperRing α χ n, c*‖Y-Z‖≤‖φ Y-φ Z‖)
    (V : Plane → Plane) (hV : Measurable V) {B : ℝ} (hB : ∀ Y∈upperRing α χ n, ‖V Y‖≤B) :
    let μ := ringMeasure α χ n
    let F := fun Y Z => greenSpatialD (φ Y) (φ Z) (V Y)
    let W := fun Y => transportedRingVelocity α χ φ q n (meridionalEmbedding (φ Y))
    let f := fun Y => (φ Y).1*(-W Y 2*(V Y).1+W Y 0*(V Y).2)
    Integrable (fun p : Plane × Plane => F p.1 p.2) (μ.prod μ) ∧ Integrable f μ ∧
      2*π*(∫ Y, ∫ Z, F Y Z+F Z Y ∂μ ∂μ) = 4*π*(∫ Y, f Y ∂μ) := by
  let μ := ringMeasure α χ n
  letI := ringMeasure_isFiniteMeasure α χ n hp hα
  let A := upperRing α χ n
  let D := fun yz : Plane × Plane => greenSpatialD (φ yz.1) (φ yz.2)
  let F := fun yz : Plane × Plane => D yz (V yz.1)
  let W := fun Y => transportedRingVelocity α χ φ q n (meridionalEmbedding (φ Y))
  let f := fun Y => (φ Y).1*(-W Y 2*(V Y).1+W Y 0*(V Y).2)
  have hA : ∀ᵐ Y ∂μ, Y∈A := ringMeasure_ae_mem_upperRing α χ n
  have hnon : A.Nonempty := by
    by_contra H
    have hm := ringMeasure_mass_lower α χ n hp hα
    have eq : (fun _ : Plane => (1:ℝ)) =ᵐ[μ] fun _ => 0 :=
      hA.mono fun Y hy => (H ⟨Y,hy⟩).elim
    have hm0 := integral_congr_ae eq
    simp [smul_eq_mul] at hm0
    change _ ≤ μ.real univ at hm
    rw [hm0] at hm
    have hh := rpow_pos_of_pos (initialR_pos α hp hα n) (1+α)
    have hZ := initialZ_pos α n
    linarith only [mul_pos hh hZ,hm]
  have hK := isCompact_upperRing χ n hp hα
  obtain ⟨y,hy,hmin⟩ := hK.exists_isMinOn hnon (continuous_fst.comp hφ).continuousOn
  obtain ⟨R,hR⟩ := hK.exists_bound_of_continuousOn (continuous_fst.comp hφ).continuousOn
  obtain ⟨C,hC⟩ := ringMeasure_le_smul_volume χ n hp hα
  have hi : Integrable D (μ.prod μ) := integrable_greenSpatialD_transport hC hA hφ.measurable hsep₀ (hpos _ hy).1
    (fun Y hY => ⟨hmin hY,(hpos Y hY).2⟩) (fun Y hY => (le_abs_self _).trans (hR Y hY)) hsep
  have hmD := measurable_greenSpatialD.comp ((hφ.measurable.comp measurable_fst).prodMk (hφ.measurable.comp measurable_snd))
  have hme : Continuous (fun p : (Plane →L[ℝ] ℝ) × Plane => p.1 p.2) := continuous_fst.clm_apply continuous_snd
  have hiF : Integrable F (μ.prod μ) := by
    apply (hi.norm.mul_const B).mono' ((hme.measurable.comp (hmD.prodMk (hV.comp measurable_fst))).aestronglyMeasurable)
    filter_upwards [quasiMeasurePreserving_fst.ae hA] with p hp'
    exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_left (hB _ hp') (norm_nonneg _))
  have hi' : (fun Y => ∫ Z, F (Y,Z) ∂μ) =ᵐ[μ] f :=
    (transportedRingVelocity_greenSpatialD_eq χ hp hα n hc hs ho hφ hd hpos hj ht hsep₀ hsep).mono
      (fun Y hh => hh.2 (V Y))
  refine ⟨hiF,hiF.integral_prod_left.congr hi',?_⟩
  have hsum : Integrable (fun p : Plane × Plane => F p+F p.swap) (μ.prod μ) := hiF.add hiF.swap
  change 2*π*(∫ Y, ∫ Z, F (Y,Z)+F (Z,Y) ∂μ ∂μ)=4*π*(∫ Y, f Y ∂μ)
  have HP := integral_prod _ hsum
  simp only [Prod.swap_prod_mk] at HP
  have hswap : Integrable (fun p : Plane × Plane => F p.swap) (μ.prod μ) := hiF.swap
  rw [←HP,integral_add hiF hswap,integral_prod_swap F,integral_prod _ hiF,integral_congr_ae hi']
  ring
end
end EulerBlowup
