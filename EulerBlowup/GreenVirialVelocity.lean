import EulerBlowup.GreenVirialIntegration

/-! The meridional div–curl identities for the Biot–Savart velocity. -/
namespace EulerBlowup
open Set Filter MeasureTheory ContinuousLinearMap
open scoped Topology ContDiff
noncomputable section
local notation "Plane" => ℝ × ℝ
local notation "Upper" => SProd.sprod (Ioi (0:ℝ)) (Ioi (0:ℝ))
private abbrev e (i : Fin 3) : Space := EuclideanSpace.single i 1

private def virialRotate (θ : ℝ) (x : Space) : Space :=
  WithLp.toLp 2 ![Real.cos θ*x 0 - Real.sin θ*x 1, Real.sin θ*x 0 + Real.cos θ*x 1, x 2]

private theorem virialRotate_inverse (θ : ℝ) (x : Space) : virialRotate (-θ) (virialRotate θ x) = x := by
  ext i
  fin_cases i <;> simp [virialRotate, Real.cos_neg, Real.sin_neg]
  · linear_combination (x 0)*Real.sin_sq_add_cos_sq θ
  · linear_combination (x 1)*Real.sin_sq_add_cos_sq θ

private theorem virialRotate_horizontal_sq (θ : ℝ) (x : Space) :
    virialRotate θ x 0^2+virialRotate θ x 1^2 = x 0^2+x 1^2 := by
  change (Real.cos θ*x 0-Real.sin θ*x 1)^2+(Real.sin θ*x 0+Real.cos θ*x 1)^2 = _
  linear_combination (x 0^2+x 1^2)*Real.sin_sq_add_cos_sq θ

private def virialRotateEquiv (θ : ℝ) : Space ≃ₗᵢ[ℝ] Space where
  toFun := virialRotate θ
  invFun := virialRotate (-θ)
  left_inv := virialRotate_inverse θ
  right_inv x := by simpa only [neg_neg] using virialRotate_inverse (-θ) x
  map_add' x y := by ext i; fin_cases i <;> simp [virialRotate,PiLp.add_apply] <;> ring
  map_smul' c x := by ext i; fin_cases i <;> simp [virialRotate,PiLp.smul_apply] <;> ring
  norm_map' x := by
    have h := EuclideanSpace.real_norm_sq_eq (virialRotate θ x)
    have hx := EuclideanSpace.real_norm_sq_eq x
    rw [Fin.sum_univ_three, virialRotate_horizontal_sq] at h
    rw [Fin.sum_univ_three] at hx
    rw [show virialRotate θ x 2 = x 2 from rfl, ← hx] at h
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

private theorem azimuthalVorticity_virialRotate (q : ℝ → ℝ → ℝ) (θ : ℝ) (x : Space) :
    azimuthalVorticity q (virialRotateEquiv θ x) = virialRotateEquiv θ (azimuthalVorticity q x) := by
  have hr : cylindricalRadius (virialRotate θ x) = cylindricalRadius x := by
    simp only [cylindricalRadius, virialRotate_horizontal_sq]
  have hz : virialRotate θ x 2 = x 2 := rfl
  change azimuthalVorticity q (virialRotate θ x) = virialRotate θ (azimuthalVorticity q x)
  unfold azimuthalVorticity
  rw [hr,hz]
  ext i
  fin_cases i <;> simp [virialRotate,PiLp.smul_apply] <;> ring

private theorem newtonPotential_virialRotate {q : ℝ → ℝ → ℝ}
    (hc : Continuous (azimuthalVorticity q)) (hs : HasCompactSupport (azimuthalVorticity q)) (θ : ℝ) (x : Space) :
    newtonPotential (azimuthalVorticity q) (virialRotateEquiv θ x) =
      virialRotateEquiv θ (newtonPotential (azimuthalVorticity q) x) := by
  let R := virialRotateEquiv θ
  let w := azimuthalVorticity q
  let F := fun y => ‖R x-y‖⁻¹ • w y
  let L := R.toContinuousLinearEquiv.toContinuousLinearMap
  have hvol := R.measurePreserving.integral_comp R.toMeasurableEquiv.measurableEmbedding F
  have hF (y : Space) : F (R y) = L (‖x-y‖⁻¹ • w y) := by
    change ‖R x-R y‖⁻¹ • w (R y) = R (‖x-y‖⁻¹ • w y)
    have he : w (R y) = R (w y) := azimuthalVorticity_virialRotate q θ y
    rw [← map_sub, R.norm_map, he, map_smul]
  have hh : (∫ y, F y) = L (∫ y, ‖x-y‖⁻¹ • w y) := by
    rw [← hvol, ← L.integral_comp_comm (newtonPotential_integrable hc hs x)]
    exact integral_congr_ae (Eventually.of_forall hF)
  unfold newtonPotential
  change (4*Real.pi)⁻¹ • (∫ y, F y) = L ((4*Real.pi)⁻¹ • ∫ y, ‖x-y‖⁻¹ • w y)
  rw [hh,map_smul]

private theorem virialRotate_cylindricalPoint (θ : ℝ) (x : Plane) :
    virialRotateEquiv θ (meridionalEmbedding x) = cylindricalPoint x θ := by
  change virialRotate θ (meridionalEmbedding x) = _
  ext i
  fin_cases i <;> simp [virialRotate,meridionalEmbedding_coords,cylindricalPoint,PiLp.smul_apply,
    PiLp.add_apply] <;> ring

private theorem newtonPotential_azimuthal_axial_zero {q : ℝ → ℝ → ℝ}
    (hc : Continuous (azimuthalVorticity q)) (hs : HasCompactSupport (azimuthalVorticity q)) (x : Space) :
    newtonPotential (azimuthalVorticity q) x 2 = 0 := by
  let P := EuclideanSpace.proj (𝕜 := ℝ) (2:Fin 3)
  change P ((4*Real.pi)⁻¹ • ∫ y, ‖x-y‖⁻¹ • azimuthalVorticity q y) = 0
  rw [map_smul, ← P.integral_comp_comm (newtonPotential_integrable hc hs x)]
  simp [P,azimuthalVorticity]

private theorem newtonPotential_radial_deriv_angular {q : ℝ → ℝ → ℝ}
    (hc : Continuous (azimuthalVorticity q)) (hs : HasCompactSupport (azimuthalVorticity q)) (x : Plane) :
    x.1*fderiv ℝ (newtonPotential (azimuthalVorticity q)) (meridionalEmbedding x) (e 1) 0 =
      -(newtonPotential (azimuthalVorticity q) (meridionalEmbedding x) 1) := by
  let A := newtonPotential (azimuthalVorticity q)
  let X := meridionalEmbedding x
  have hdiff := (newtonPotential_contDiff_one hc hs).differentiable one_ne_zero
  have hA0 : HasFDerivAt (fun y => A y 0)
      ((EuclideanSpace.proj (𝕜 := ℝ) (0:Fin 3)).comp (fderiv ℝ A X)) (cylindricalPoint x 0) := by
    rw [cylindricalPoint_zero]
    exact (EuclideanSpace.proj (𝕜 := ℝ) (0:Fin 3)).hasFDerivAt.comp X (hdiff X).hasFDerivAt
  have h := hA0.comp_hasDerivAt (0:ℝ) (cylindricalPoint_deriv x)
  have he : (fun θ => A (cylindricalPoint x θ) 0) =
      fun θ => Real.cos θ*A X 0-Real.sin θ*A X 1 := by
    funext θ
    rw [← virialRotate_cylindricalPoint]
    have heq : A (virialRotateEquiv θ X) = virialRotateEquiv θ (A X) :=
      newtonPotential_virialRotate hc hs θ X
    change A (virialRotateEquiv θ X) 0 = _
    rw [heq]
    rfl
  change HasDerivAt (fun θ => A (cylindricalPoint x θ) 0)
    (fderiv ℝ A X (x.1 • e 1) 0) 0 at h
  rw [he] at h
  have htrig := ((Real.hasDerivAt_cos 0).mul_const (A X 0)).sub ((Real.hasDerivAt_sin 0).mul_const (A X 1))
  have hh := h.unique htrig
  simpa only [map_smul,PiLp.smul_apply,smul_eq_mul,Real.sin_zero,Real.cos_zero,neg_zero,zero_mul,
    one_mul,zero_sub] using hh

private theorem meridional_partial_projection {U : Space → Space} (h : Differentiable ℝ U)
    (x : Plane) (i : Fin 3) :
    meridionalDr (fun y => U (meridionalEmbedding y) i) x = fderiv ℝ U (meridionalEmbedding x) (e 0) i ∧
    meridionalDz (fun y => U (meridionalEmbedding y) i) x = fderiv ℝ U (meridionalEmbedding x) (e 2) i := by
  have hd := ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp (meridionalEmbedding x)
    (h (meridionalEmbedding x)).hasFDerivAt).comp x meridionalEmbedding.hasFDerivAt
  change HasFDerivAt (fun y => U (meridionalEmbedding y) i) _ x at hd
  have hr : meridionalEmbedding (1,0) = e 0 := by simp [meridionalEmbedding]
  have hz : meridionalEmbedding (0,1) = e 2 := by simp [meridionalEmbedding]
  constructor
  · simp [meridionalDr,hd.fderiv,hr]
  · simp [meridionalDz,hd.fderiv,hz]

/-- The divergence identity follows from commuting the mixed derivatives
of the angular Newton potential restricted to the meridional plane. -/
theorem virial_biotSavart_meridional_divergence {q : ℝ → ℝ → ℝ}
    (hc : Continuous (azimuthalVorticity q)) (hs : HasCompactSupport (azimuthalVorticity q))
    (hW : ContDiff ℝ 1 (fun x : Space => (4*Real.pi)⁻¹ • ∫ y, biotIntegrand (azimuthalVorticity q) x y)) :
    let W := fun x : Space => (4*Real.pi)⁻¹ • ∫ y, biotIntegrand (azimuthalVorticity q) x y
    let a := fun x : Plane => W (meridionalEmbedding x) 0
    let b := fun x : Plane => W (meridionalEmbedding x) 2
    ∀ x ∈ Upper, x.1*meridionalDr a x+a x+x.1*meridionalDz b x = 0 := by
  let A := newtonPotential (azimuthalVorticity q)
  let U := velocityCurl A
  let a := fun x : Plane => U (meridionalEmbedding x) 0
  let b := fun x : Plane => U (meridionalEmbedding x) 2
  let ψ := fun x : Plane => -(x.1*A (meridionalEmbedding x) 1)
  have hU : ContDiff ℝ 1 U := by
    change ContDiff ℝ 1 (velocityCurl (newtonPotential (azimuthalVorticity q)))
    rw [funext (velocityCurl_newtonPotential hc hs)]
    exact hW
  change ∀ x ∈ Upper, x.1*meridionalDr (fun y => ((4*Real.pi)⁻¹ • ∫ z,
      biotIntegrand (azimuthalVorticity q) (meridionalEmbedding y) z : Space) 0) x + _ + _ = 0
  simp only [← velocityCurl_newtonPotential hc hs]
  have hA := newtonPotential_contDiff_one hc hs
  have ha : ContDiff ℝ 1 a := (EuclideanSpace.proj (𝕜 := ℝ) (0:Fin 3)).contDiff.comp (hU.comp meridionalEmbedding.contDiff)
  have hb : ContDiff ℝ 1 b := (EuclideanSpace.proj (𝕜 := ℝ) (2:Fin 3)).contDiff.comp (hU.comp meridionalEmbedding.contDiff)
  have hψ : ContDiff ℝ 1 ψ := (contDiff_fst.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1:Fin 3)).contDiff.comp
    (hA.comp meridionalEmbedding.contDiff))).neg
  have hsub (x : Plane) := meridional_partial_projection (hA.differentiable one_ne_zero) x 1
  have hAxy (x : Plane) : fderiv ℝ A (meridionalEmbedding x) (e 1) 2 = 0 := by
    have hh := ((EuclideanSpace.proj (𝕜 := ℝ) (2:Fin 3)).hasFDerivAt.comp (meridionalEmbedding x)
      (hA.differentiable one_ne_zero (meridionalEmbedding x)).hasFDerivAt).fderiv
    have he : (EuclideanSpace.proj (𝕜 := ℝ) (2:Fin 3)) ∘ A = fun _ => 0 :=
      funext (newtonPotential_azimuthal_axial_zero hc hs)
    rw [he] at hh
    have hconst : fderiv ℝ (fun _ : Space => (0:ℝ)) (meridionalEmbedding x) = 0 :=
      (hasFDerivAt_const (0:ℝ) (meridionalEmbedding x)).fderiv
    rw [hconst] at hh
    exact (congrArg (fun D : Space →L[ℝ] ℝ => D (e 1)) hh).symm
  have hW_r (x : Plane) : a x = -meridionalDz (fun y => A (meridionalEmbedding y) 1) x := by
    change fderiv ℝ A (meridionalEmbedding x) (e 1) 2-fderiv ℝ A (meridionalEmbedding x) (e 2) 1 = _
    rw [hAxy,(hsub x).2,zero_sub]
  have hW_z (x : Plane) : b x = meridionalDr (fun y => A (meridionalEmbedding y) 1) x -
      fderiv ℝ A (meridionalEmbedding x) (e 1) 0 := by
    change fderiv ℝ A (meridionalEmbedding x) (e 0) 1-fderiv ℝ A (meridionalEmbedding x) (e 1) 0 = _
    rw [(hsub x).1]
  have hψder (x : Plane) :
      fderiv ℝ ψ x = -(x.1 • fderiv ℝ (fun y => A (meridionalEmbedding y) 1) x +
        A (meridionalEmbedding x) 1 • ContinuousLinearMap.fst ℝ ℝ ℝ) := by
    have hh : DifferentiableAt ℝ (fun y => A (meridionalEmbedding y) 1) x :=
      (((EuclideanSpace.proj (𝕜 := ℝ) (1:Fin 3)).contDiff.comp
        (hA.comp meridionalEmbedding.contDiff)).differentiable one_ne_zero) x
    have hfst : fderiv ℝ (Prod.fst : Plane → ℝ) x = ContinuousLinearMap.fst ℝ ℝ ℝ :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).fderiv
    unfold ψ
    rw [fderiv_fun_neg,fderiv_fun_mul differentiableAt_fst hh,hfst]
  apply virial_meridional_divergence ha hb hψ
  · intro x _
    rw [meridionalDr,hψder,hW_z,meridionalDr]
    simp only [neg_apply,add_apply,smul_apply,smul_eq_mul,coe_fst',mul_one]
    have h := newtonPotential_radial_deriv_angular hc hs x
    change x.1*fderiv ℝ A (meridionalEmbedding x) (e 1) 0 = -A (meridionalEmbedding x) 1 at h
    linear_combination -h
  · intro x _
    rw [meridionalDz,hψder,hW_r,meridionalDz]
    simp only [neg_apply,add_apply,smul_apply,smul_eq_mul,coe_fst',mul_zero,add_zero]
    ring

/-- Pointwise meridional curl recovery for the velocity of azimuthal vorticity. -/
theorem virial_biotSavart_meridional_curl {q : ℝ → ℝ → ℝ}
    (hc : Continuous (azimuthalVorticity q)) (hs : HasCompactSupport (azimuthalVorticity q))
    (hW : ContDiff ℝ 1 (fun x : Space => (4*Real.pi)⁻¹ • ∫ y, biotIntegrand (azimuthalVorticity q) x y))
    (x : Plane) (hx : 0 < x.1) :
    let W := fun x : Space => (4*Real.pi)⁻¹ • ∫ y, biotIntegrand (azimuthalVorticity q) x y
    let a := fun x : Plane => W (meridionalEmbedding x) 0
    let b := fun x : Plane => W (meridionalEmbedding x) 2
    (-q x.1 x.2) = meridionalDr b x-meridionalDz a x := by
  let W := fun x : Space => (4*Real.pi)⁻¹ • ∫ y, biotIntegrand (azimuthalVorticity q) x y
  have H := congrArg (fun F : Space → Space => F (meridionalEmbedding x) 1)
    (velocityCurl_biotSavart_azimuthal hc hs hW)
  change fderiv ℝ W (meridionalEmbedding x) (e 2) 0-fderiv ℝ W (meridionalEmbedding x) (e 0) 2 =
    azimuthalVorticity q (meridionalEmbedding x) 1 at H
  have hr : cylindricalRadius (meridionalEmbedding x) = x.1 := by
    simp [cylindricalRadius,meridionalEmbedding_coords,Real.sqrt_sq hx.le]
  rw [show azimuthalVorticity q (meridionalEmbedding x) 1 = q x.1 x.2 by
    unfold azimuthalVorticity
    rw [hr]
    simp [meridionalEmbedding_coords,PiLp.smul_apply]
    field_simp] at H
  change (-q x.1 x.2) = meridionalDr (fun y => W (meridionalEmbedding y) 2) x -
    meridionalDz (fun y => W (meridionalEmbedding y) 0) x
  have hWd : Differentiable ℝ W := hW.differentiable one_ne_zero
  rw [(meridional_partial_projection hWd x 2).1, (meridional_partial_projection hWd x 0).2]
  linarith

end
end EulerBlowup
