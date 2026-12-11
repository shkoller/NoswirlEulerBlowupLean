import EulerBlowup.AngularCoordinates
import EulerBlowup.AxialBiotSavartKernel
import EulerBlowup.VerticalPair
import EulerBlowup.TransportedRing

/-! The vertical component of the Cartesian Biot–Savart integral in source angle and radius. -/
namespace EulerBlowup
open Set MeasureTheory Filter
noncomputable section
local notation "Plane" => ℝ × ℝ

private theorem cylindricalPoint_coords (y : Plane) (θ : ℝ) :
    cylindricalPoint y θ = WithLp.toLp 2 ![y.1*Real.cos θ,y.1*Real.sin θ,y.2] := by
  ext i
  fin_cases i <;> simp [cylindricalPoint,PiLp.add_apply,PiLp.smul_apply]

private theorem embedding_coords (x : Plane) :
    meridionalEmbedding x = WithLp.toLp 2 ![x.1,0,x.2] := by
  ext i
  fin_cases i <;> simp [meridionalEmbedding,PiLp.add_apply,PiLp.smul_apply]

theorem vertical_biot_integrand_in_angle (q : ℝ → ℝ → ℝ) (x y : Plane) (hy : 0 < y.1) (θ : ℝ) :
    y.1 * biotIntegrand (azimuthalVorticity q) (meridionalEmbedding x) (cylindricalPoint y θ) 2 =
      -q y.1 y.2 * verticalPairKernel false x y θ := by
  let X := meridionalEmbedding x
  let Y := cylindricalPoint y θ
  have hrad : cylindricalRadius Y = y.1 := by
    simp [Y,cylindricalRadius,cylindricalPoint_coords]
    rw [show (y.1*Real.cos θ)^2 + (y.1*Real.sin θ)^2 = y.1^2 by
      linear_combination y.1^2 * Real.sin_sq_add_cos_sq θ, Real.sqrt_sq hy.le]
  have hden : verticalPairDenominator false x y θ = ‖X-Y‖^2 := by
    simp [X,Y,embedding_coords,cylindricalPoint_coords,verticalPairDenominator,verticalPairHorizontal,
      EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three,PiLp.sub_apply]
    linear_combination -y.1^2 * Real.sin_sq_add_cos_sq θ
  have hcross : cartesianCross (azimuthalVorticity q Y) (X-Y) 2 =
      q y.1 y.2 * (y.1-x.1*Real.cos θ) := by
    change (azimuthalVorticity q Y) 0 * (X-Y) 1 - (azimuthalVorticity q Y) 1 * (X-Y) 0 = _
    simp only [azimuthalVorticity,hrad,PiLp.smul_apply,smul_eq_mul]
    simp [X,Y,embedding_coords,cylindricalPoint_coords,PiLp.sub_apply]
    field_simp [hy.ne']
    linear_combination y.1 * q y.1 y.2 * Real.sin_sq_add_cos_sq θ
  change y.1 * ((‖X-Y‖ ^ 3)⁻¹ * cartesianCross (azimuthalVorticity q Y) (X-Y) 2) = _
  rw [hcross,verticalPairKernel,hden,Real.sqrt_sq (norm_nonneg _)]
  unfold verticalPairNumerator
  ring

theorem biotSavart_vertical_in_angle {q : ℝ → ℝ → ℝ} (x : Plane)
    (hi : Integrable (biotIntegrand (azimuthalVorticity q) (meridionalEmbedding x))) :
    ((4*Real.pi)⁻¹ • ∫ y, biotIntegrand (azimuthalVorticity q) (meridionalEmbedding x) y : Space) 2 =
    (4*Real.pi)⁻¹ * ∫ z : ℝ, ∫ r in Ioi (0:ℝ), ∫ θ in (0:ℝ)..(2*Real.pi),
      -q r z * verticalPairKernel false x (r,z) θ := by
  let f := biotIntegrand (azimuthalVorticity q) (meridionalEmbedding x)
  have hp := (EuclideanSpace.proj (𝕜 := ℝ) (2:Fin 3)).integral_comp_comm hi
  change (4*Real.pi)⁻¹ * (∫ y, f y) 2 = _
  apply congrArg ((4*Real.pi)⁻¹ * ·)
  change (∫ y, f y 2) = (∫ y, f y) 2 at hp
  have hf : Integrable (fun y => f y 2) := (EuclideanSpace.proj (𝕜 := ℝ) (2:Fin 3)).integrable_comp hi
  rw [← hp,integral_cylindrical_coordinates hf]
  apply integral_congr_ae
  filter_upwards with z
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r hr
  apply intervalIntegral.integral_congr
  intro θ _
  exact vertical_biot_integrand_in_angle q x (r,z) hr θ

private theorem continuous_verticalPairKernel_angle {x y : Plane} (hx : 0 < x.1 ∧ 0 < x.2)
    (hy : 0 < y.1 ∧ 0 < y.2) (hxy : y ≠ x) (b : Bool) :
    Continuous (verticalPairKernel b x y) := by
  have hd₀ : 0 < (x.1-y.1)^2+(x.2-y.2)^2 := by
    by_contra! hn
    apply hxy
    apply Prod.ext <;> nlinarith [sq_nonneg (x.1-y.1),sq_nonneg (x.2-y.2)]
  have hd (θ : ℝ) : 0 < verticalPairDenominator b x y θ := by
    have h := mul_nonneg (show 0 ≤ 2*x.1*y.1 by positivity [hx.1,hy.1]) (sub_nonneg.mpr (Real.cos_le_one θ))
    cases b
    · unfold verticalPairDenominator verticalPairHorizontal
      simp only [Bool.false_eq_true, ↓reduceIte]
      linarith
    · rw [verticalPairDenominator_reflected]
      have hr : 0 ≤ verticalPairDenominator false x y θ := verticalPairDenominator_nonneg _ hx.1.le hy.1.le _
      positivity [hx.2,hy.2]
  have hdc : Continuous (verticalPairDenominator b x y) := by
    unfold verticalPairDenominator verticalPairHorizontal
    fun_prop
  have hn : Continuous (verticalPairNumerator x y) := by unfold verticalPairNumerator; fun_prop
  exact hn.mul ((hdc.mul hdc.sqrt).inv₀ (fun θ => (mul_pos (hd θ) (Real.sqrt_pos.mpr (hd θ))).ne'))

/-- The upper and lower vorticities of an odd profile induce a difference of
the direct and reflected kernels. Absolute integrability follows from the
Cartesian integral, including on meridional planes through the source. -/
theorem biotSavart_vertical_of_integrable {q : ℝ → ℝ → ℝ} (x : Plane) (hx : 0 < x.1 ∧ 0 < x.2)
    (hmv : Measurable (biotIntegrand (azimuthalVorticity q) (meridionalEmbedding x)))
    (hi : Integrable (biotIntegrand (azimuthalVorticity q) (meridionalEmbedding x)))
    (ho : ∀ r z, q r (-z) = -q r z) :
    ((4*Real.pi)⁻¹ • ∫ y, biotIntegrand (azimuthalVorticity q) (meridionalEmbedding x) y : Space) 2 =
    (4*Real.pi)⁻¹ * ∫ y in Ioi (0:ℝ) ×ˢ Ioi (0:ℝ), -q y.1 y.2 *
      ∫ θ, (verticalPairKernel false x y θ - verticalPairKernel true x y θ) ∂verticalPairAngleMeasure := by
  let f := fun y => biotIntegrand (azimuthalVorticity q) (meridionalEmbedding x) y 2
  let g := fun p : Plane => ∫ θ in (0:ℝ)..(2*Real.pi), p.1 * f (cylindricalPoint p θ)
  have hf : Integrable f := (EuclideanSpace.proj (𝕜 := ℝ) (2:Fin 3)).integrable_comp hi
  have hm : Measurable f := (EuclideanSpace.proj (𝕜 := ℝ) (2:Fin 3)).continuous.measurable.comp
    hmv
  have hg := integrable_cylindrical_angular_mean hm hf
  change Integrable g _ at hg
  have ha := (EuclideanSpace.proj (𝕜 := ℝ) (2:Fin 3)).integral_comp_comm hi
  change (∫ y, f y) = (∫ y, biotIntegrand (azimuthalVorticity q) (meridionalEmbedding x) y) 2 at ha
  change (4*Real.pi)⁻¹ * _ = _
  apply congrArg ((4*Real.pi)⁻¹ * ·)
  refine ha.symm.trans ((integral_cylindrical_coordinates hf).trans ((integral_fold_meridional_height hg).trans ?_))
  have hne : ∀ᵐ y ∂(volume : Measure Plane).restrict (Ioi 0 ×ˢ Ioi 0), y ≠ x :=
    (volume.ae_ne x).filter_mono (ae_mono Measure.restrict_le_self)
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi),hne] with y hy hxy
  have hpos : 0 < y.1 ∧ 0 < y.2 := hy
  have hval (p : Plane) (hr : 0 < p.1) : g p =
      -q p.1 p.2 * ∫ θ, verticalPairKernel false x p θ ∂verticalPairAngleMeasure := by
    change (∫ θ in (0:ℝ)..(2*Real.pi), p.1*f (cylindricalPoint p θ)) = _
    rw [intervalIntegral.integral_of_le (by positivity)]
    simp_rw [show ∀ θ, p.1*f (cylindricalPoint p θ) = -q p.1 p.2 * verticalPairKernel false x p θ from
      vertical_biot_integrand_in_angle q x p hr]
    rw [integral_const_mul]
    rfl
  have hiK (b : Bool) : Integrable (verticalPairKernel b x y) verticalPairAngleMeasure :=
    (continuous_verticalPairKernel_angle hx hpos hxy b).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  rw [hval y hy.1,hval (y.1,-y.2) hy.1]
  change _ + -q y.1 (-y.2) * (∫ θ, verticalPairKernel true x y θ ∂verticalPairAngleMeasure) = _
  rw [ho,integral_sub (hiK false) (hiK true)]
  ring

theorem biotSavart_vertical_on_quadrant {q : ℝ → ℝ → ℝ} (x : Plane) (hx : 0 < x.1 ∧ 0 < x.2)
    (hc : Continuous (azimuthalVorticity q)) (hsp : HasCompactSupport (azimuthalVorticity q))
    (ho : ∀ r z, q r (-z) = -q r z) :
    ((4*Real.pi)⁻¹ • ∫ y, biotIntegrand (azimuthalVorticity q) (meridionalEmbedding x) y : Space) 2 =
    (4*Real.pi)⁻¹ * ∫ y in Ioi (0:ℝ) ×ˢ Ioi (0:ℝ), -q y.1 y.2 *
      ∫ θ, (verticalPairKernel false x y θ - verticalPairKernel true x y θ) ∂verticalPairAngleMeasure := by
  have hm := (biotIntegrand_measurable hc).comp
    ((measurable_const (a := meridionalEmbedding x)).prodMk (measurable_id (α := Space)))
  exact biotSavart_vertical_of_integrable (q := q) x hx hm (biotIntegrand_integrable hc hsp _) ho

/-- Identification with the vertical component of an isolated transported vortex
ring. The Jacobian and specific-vorticity transport cancel before label exchange. -/
theorem biotSavart_eq_verticalPairVelocity {α : ℝ} (χ : RingCutoff) (hp : 0 < α) (hα : α < 1/3)
    (n : ℕ) {φ : Plane → Plane} {q : ℝ → ℝ → ℝ} (hc : Continuous (azimuthalVorticity q))
    (hsp : HasCompactSupport (azimuthalVorticity q)) (ho : ∀ r z, q r (-z) = -q r z)
    (hd : ∀ y ∈ upperRing α χ n, DifferentiableAt ℝ φ y) (hi : InjOn φ (upperRing α χ n))
    (hpos : ∀ y ∈ upperRing α χ n, 0 < (φ y).1 ∧ 0 < (φ y).2)
    (hj : ∀ y ∈ upperRing α χ n, (φ y).1 * LinearMap.det (fderiv ℝ φ y).toLinearMap = y.1)
    (ht : ∀ y ∈ upperRing α χ n, q (φ y).1 (φ y).2 = (φ y).1/y.1 * initialVorticity α χ y.1 y.2)
    (hcut : ∀ y ∈ Ioi (0:ℝ) ×ˢ Ioi (0:ℝ), y ∉ φ '' upperRing α χ n → q y.1 y.2 = 0)
    {y : Plane} (hy : y ∈ upperRing α χ n) :
    ((4*Real.pi)⁻¹ • ∫ x, biotIntegrand (azimuthalVorticity q) (meridionalEmbedding (φ y)) x : Space) 2 =
      verticalPairVelocity (ringMeasure α χ n) φ y := by
  let F := fun x : Plane => ∫ θ, (verticalPairKernel false (φ y) x θ - verticalPairKernel true (φ y) x θ)
      ∂verticalPairAngleMeasure
  rw [biotSavart_vertical_on_quadrant (φ y) (hpos y hy) hc hsp ho,verticalPairVelocity]
  apply congrArg ((4*Real.pi)⁻¹ * ·)
  have hsub : φ '' upperRing α χ n ⊆ Ioi 0 ×ˢ Ioi 0 := by rintro _ ⟨w,hw,rfl⟩; exact hpos w hw
  calc
    _ = ∫ w in φ '' upperRing α χ n, -q w.1 w.2 * F w :=
      setIntegral_eq_of_subset_of_forall_diff_eq_zero (f := fun w : Plane => -q w.1 w.2 * F w)
        (measurableSet_Ioi.prod measurableSet_Ioi) hsub (fun x hx => by simp [hcut x hx.1 hx.2])
    _ = _ := integral_transported_ring χ hp hα n hd hi (fun y hy => (hpos y hy).1) hj ht F

end
end EulerBlowup
