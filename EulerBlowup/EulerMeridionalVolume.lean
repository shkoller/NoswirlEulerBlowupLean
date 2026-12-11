import EulerBlowup.FlowSeparation

/-! Cylindrical volume along the actual no-swirl Euler trajectories. -/
namespace EulerBlowup
open Set Filter
open scoped Topology
noncomputable section
local notation "Plane" => ℝ × ℝ
private abbrev e (i : Fin 3) : Space := EuclideanSpace.single i 1

private theorem radius_orbit (y : Plane) (θ : ℝ) : cylindricalRadius (cylindricalPoint y θ) = |y.1| := by
  simp [cylindricalRadius,cylindricalPoint,PiLp.add_apply,PiLp.smul_apply]
  rw [show (y.1*Real.cos θ)^2+(y.1*Real.sin θ)^2 = y.1^2 by linear_combination y.1^2 * Real.sin_sq_add_cos_sq θ,
    Real.sqrt_sq_eq_abs]

/-- Angular differentiation gives r ∂₂u₂=u₁ at azimuth zero, even at r=0.
Together with the Cartesian trace this is cylindrical incompressibility. -/
theorem meridional_euler_trace {I : Set ℝ} {u : Space → ℝ → Space} {s : ℝ} (hs : s ∈ I)
    (hn : NoSwirlOn I u) (y : Plane) (hd : DifferentiableAt ℝ (u · s) (meridionalEmbedding y))
    (hzero : (fderiv ℝ (u · s) (meridionalEmbedding y)).trace ℝ Space = 0) :
    let D := fderiv ℝ (u · s) (meridionalEmbedding y)
    y.1*(D (e 0) 0 + D (e 2) 2) = -u (meridionalEmbedding y) s 0 := by
  let D := fderiv ℝ (u · s) (meridionalEmbedding y)
  obtain ⟨ur,uz,hu⟩ := hn
  have hrad : cylindricalRadius (meridionalEmbedding y) = |y.1| := by
    rw [← cylindricalPoint_zero]; exact radius_orbit y 0
  have hrot (θ : ℝ) : u (cylindricalPoint y θ) s 1 = Real.sin θ * u (meridionalEmbedding y) s 0 := by
    rw [hu s hs,hu s hs,radius_orbit,hrad]
    simp [cylindricalPoint,meridionalEmbedding,PiLp.add_apply,PiLp.smul_apply]
    ring
  have hv := hd.hasFDerivAt
  rw [← cylindricalPoint_zero] at hv
  have hder := ((EuclideanSpace.proj (𝕜 := ℝ) (1:Fin 3)).hasFDerivAt.comp _ hv).comp_hasDerivAt 0 (cylindricalPoint_deriv y)
  change HasDerivAt (fun θ => u (cylindricalPoint y θ) s 1) _ _ at hder
  rw [funext hrot] at hder
  have h := hder.unique ((Real.hasDerivAt_sin 0).mul_const (u (meridionalEmbedding y) s 0))
  have htan : y.1 * D (e 1) 1 = u (meridionalEmbedding y) s 0 := by
    simpa [D,cylindricalPoint_zero,PiLp.smul_apply] using h
  change LinearMap.trace ℝ Space D.toLinearMap = 0 at hzero
  rw [LinearMap.trace_eq_matrix_trace ℝ (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis] at hzero
  have htr : D (e 0) 0 + D (e 1) 1 + D (e 2) 2 = 0 := by
    simpa only [Matrix.trace,Matrix.diag_apply,LinearMap.toMatrix_apply,OrthonormalBasis.coe_toBasis,
      EuclideanSpace.basisFun_apply,Fin.sum_univ_three] using hzero
  change y.1*(D (e 0) 0 + D (e 2) 2) = _
  linear_combination y.1*htr - htan

/-- For a no-swirl Euler velocity and its meridional flow, φᵣ det Dφ = R
on the full signed meridional plane. -/
theorem euler_meridional_volume {α b : ℝ} {I : Set ℝ} {u₀ : Space → Space}
    {u : Space → ℝ → Space} {p : Space → ℝ → ℝ} {φ : Plane → ℝ → Plane}
    (he : ClassicalEulerOn α I u₀ u p) (hn : NoSwirlOn I u) (hf : IsMeridionalFlowOn I u φ)
    (hI : Icc 0 b ⊆ I)
    (y : Plane) {t : ℝ} (ht : t ∈ Icc 0 b) :
    (φ y t).1 * LinearMap.det (fderiv ℝ (φ · t) y).toLinearMap = y.1 := by
  let d := fun s => LinearMap.det (fderiv ℝ (φ · s) y).toLinearMap
  let v := fun s => (φ y s).1 * d s
  have hcD := meridionalFlow_derivative_joint_continuous he hf hI
  have hcφ := meridionalFlow_joint_continuous he hf hI
  have hd (s : ℝ) (hs : s ∈ Icc 0 b) : HasDerivWithinAt v 0 (Icc 0 b) s := by
    let X := meridionalEmbedding (φ y s)
    let D := fderiv ℝ (u · s) X
    have htrace := meridional_euler_trace (hI hs) hn (φ y s)
      ((he.space_regular s (hI hs)).1.1.differentiable one_ne_zero X) (he.divergence_free s (hI hs) X)
    have hm := plane_jacobian_derivative (meridionalFlow_variational he hf hI hcφ hcD y hs)
    have hm' : HasDerivWithinAt d ((D (e 0) 0+D (e 2) 2)*d s) (Icc 0 b) s := by
      simpa [D,X,d,meridionalProjection,meridionalEmbedding] using hm
    have hr : HasDerivWithinAt (fun t => (φ y t).1) (u X s 0) (Icc 0 b) s := by
      simpa [X,meridionalEmbedding_coords] using (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt s
        ((hf.2.2 s (hI hs) y).mono hI)
    have hv := hr.mul hm'
    change (φ y s).1*(D (e 0) 0+D (e 2) 2) = -u X s 0 at htrace
    convert hv using 1
    linear_combination -d s * htrace
  have h0 : v 0 = y.1 := by
    simp [v,d,hf.1]
  have h := (convex_Icc (0:ℝ) b).norm_image_sub_le_of_norm_hasDerivWithin_le hd (C := 0)
    (by simp) (left_mem_Icc.mpr (ht.1.trans ht.2)) ht
  simpa [h0,sub_eq_zero] using h

end
end EulerBlowup
