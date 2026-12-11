import EulerBlowup.GreenInteriorPair
import EulerBlowup.RingVelocityMass
import EulerBlowup.GreenCylinder

/-! The interior variation on the actual moving source and the near-diagonal
upper bound after integration in the second material label. -/
namespace EulerBlowup
open Set MeasureTheory Real
noncomputable section
local notation "Plane" => ℝ × ℝ

theorem meridionalProjection_length_le (x : Space) : meridionalRadius (meridionalProjection x) ≤ ‖x‖ := by
  apply (sq_le_sq₀ (show 0≤meridionalRadius _ from norm_nonneg _) (norm_nonneg _)).mp
  rw [meridionalRadius_sq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  change x 0^2+x 2^2 ≤ x 0^2+x 1^2+x 2^2
  linarith [sq_nonneg (x 1)]

theorem coarseInterior_green_pair {α ρ K δ : ℝ} (χ : RingCutoff) (hp : 0<α) (hα : α<1/3)
    (n : ℕ) {φ : Plane → Plane} {q : ℝ → ℝ → ℝ} (hφ : Continuous φ)
    (hc : Continuous (azimuthalVorticity q)) (hs : HasCompactSupport (azimuthalVorticity q))
    (ho : ∀ r z, q r (-z) = -q r z) (hρ : 0<ρ) (hK : 0≤K) (hδ : 0<δ) (hδ₁ : δ≤1/64)
    (hsource : ∀ y∈reflectedCylindricalRing (coarseInteriorImage α χ φ n ρ),
      ‖y‖ < ρ ∧ ‖azimuthalVorticity q y‖*ρ ≤ K*cylindricalRadius y)
    {x y : Plane} (hx : 0<x.1 ∧ 0<x.2) (hy : 0<y.1 ∧ 0<y.2) (hne : x≠y)
    (hbx : meridionalRadius x≤ρ/2) (hby : meridionalRadius y≤ρ/2) :
    let V := fun x : Plane => meridionalProjection (reflectedCutVelocity q (coarseInteriorImage α χ φ n ρ) (meridionalEmbedding x))
    |greenSpatialD x y (V x)+greenSpatialD y x (V y)| ≤
      528*K*(1+log (1/δ))*meridionalGreen x y+2*K*ρ*δ+
      80*K*ρ^2*diskKernel (δ*ρ) (meridionalRadius (x-y)) := by
  let B := coarseInteriorImage α χ φ n ρ
  let U := fun z : Space => reflectedCutVelocity q B z
  let V := fun z : Plane => meridionalProjection (U (meridionalEmbedding z))
  have hi (p : Plane) (hh : 0<p.1 ∧ 0<p.2) (hr : meridionalRadius p≤ρ/2) :
      p.1≤ρ ∧ ‖V p‖≤10*K*ρ ∧
      (|(V p).1|≤16*K*p.1*(1+log (ρ/p.1)) ∧ |(V p).2|≤16*K*p.2*(1+log (ρ/p.2))) := by
    have hr' := hr
    rw [meridionalRadius_eq_norm_embedding] at hr'
    obtain ⟨a,b,c⟩ := coarseInterior_velocity_bounds χ hp hα n hφ hc hs ho hρ hK hsource p hh.1.le hh.2.le hr'
    have hh₁ : p.1≤meridionalRadius p := by
      apply (sq_le_sq₀ hh.1.le (show 0≤meridionalRadius _ from norm_nonneg _)).mp
      rw [meridionalRadius_sq];linarith [sq_nonneg p.2]
    refine ⟨hh₁.trans (by linarith),?_,b,c⟩
    have hw : ‖V p‖≤ ‖U (meridionalEmbedding p)‖ := by
      rw [Prod.norm_def]
      exact max_le (PiLp.norm_apply_le (U (meridionalEmbedding p)) (0:Fin 3)) (PiLp.norm_apply_le (U (meridionalEmbedding p)) (2:Fin 3))
    exact hw.trans (a.trans ((mul_le_mul_of_nonneg_left hr' (by positivity : 0≤20*K)).trans_eq (by ring)))
  have hx' := hi x hx hbx
  have hy' := hi y hy hby
  have hb := coarseInteriorImage_measurable χ hp hα hφ n ρ
  have hm : MeasurableSet (reflectedCylindricalRing B) := hb.preimage
    (cylindricalRadius_lipschitz.continuous.measurable.prodMk (PiLp.continuous_apply 2 _ (2:Fin 3)).abs.measurable)
  have hω (p : Space) (hz : p∈reflectedCylindricalRing B) : ‖azimuthalVorticity q p‖≤(K/ρ)*ρ := by
    have H := hsource p hz
    have hr : cylindricalRadius p ≤ ρ := (by simpa [cylindricalRadius] using cylindricalRadius_sub_le p 0 : cylindricalRadius p≤‖p‖).trans H.1.le
    have H' := H.2.trans (mul_le_mul_of_nonneg_left hr hK)
    rw [div_mul_cancel₀ _ hρ.ne']
    exact le_of_mul_le_mul_right H' hρ
  have H := interior_biot_log_increment hc hs hm (div_nonneg hK hρ.le) hρ (fun z h => (hsource z h).1.le) hω
    (meridionalEmbedding x) (meridionalEmbedding y) (by rwa [←meridionalRadius_eq_norm_embedding])
    (by rwa [←meridionalRadius_eq_norm_embedding])
  change ‖U (meridionalEmbedding x)-U (meridionalEmbedding y)‖ ≤
    16*(K/ρ)*ρ*‖meridionalEmbedding x-meridionalEmbedding y‖*(1+log (ρ/‖meridionalEmbedding x-meridionalEmbedding y‖)) at H
  rw [←map_sub,←meridionalRadius_eq_norm_embedding,show 16*(K/ρ)*ρ=16*K by field_simp] at H
  have hc' : meridionalRadius (V x-V y)≤ ‖U (meridionalEmbedding x)-U (meridionalEmbedding y)‖ := by
    simpa only [map_sub] using meridionalProjection_length_le (U (meridionalEmbedding x)-U (meridionalEmbedding y))
  have hs' := green_interior_pair_split hρ hδ hδ₁ hK hx hy hne hx'.1 hy'.1 hx'.2.2 hy'.2.2 hx'.2.1 hy'.2.1 (hc'.trans H)
  dsimp only at hs' ⊢
  convert hs' using 1
  unfold diskKernel
  split <;> simp [div_eq_mul_inv]

/-- At fixed first label, integration of the near-diagonal reciprocal distance
costs precisely the plane disk integral 2πδρ. -/
theorem ring_interior_disk_bound {α ρ δ : ℝ} (χ : RingCutoff) (hp : 0<α) (hα : α<1/3)
    (n : ℕ) {φ : Plane → Plane} (hφ : Continuous φ)
    (hd : ∀ Y∈upperRing α χ n, DifferentiableAt ℝ φ Y) (hi : InjOn φ (upperRing α χ n))
    (hr : ∀ Y∈upperRing α χ n, 0<(φ Y).1)
    (hj : ∀ Y∈upperRing α χ n, (φ Y).1*LinearMap.det (fderiv ℝ φ Y).toLinearMap=Y.1)
    (hrad : ∀ Y∈upperRing α χ n, (φ Y).1≤ρ) (hρ : 0<ρ) (hδ : 0<δ) (x : Plane) :
    let μ := ringMeasure α χ n
    let f := fun Y => diskKernel (δ*ρ) (meridionalRadius (x-φ Y))
    Integrable f μ ∧ (∫ Y, f Y ∂μ) ≤ 2*π*initialR α n^(α-1)*δ*ρ^2 := by
  let Q := initialR α n^(α-1)
  have hQ : 0≤Q := rpow_nonneg (initialR_pos α hp hα n).le _
  let μ := ringMeasure α χ n
  let ν := μ.map φ
  let F := fun y : Plane => diskKernel (δ*ρ) (meridionalRadius (x-y))
  have H := ringMeasure_map_restrict_radius_le χ hp hα n hφ hd hi hr hj hQ (D:=ρ) (fun y hy =>
    (div_le_iff₀ hy.1).mpr (by rw [←ringSourceDensity_eq_neg_initialVorticity hp hα hy];exact ringSourceDensity_le_specific χ hp hα hy))
  have hmem : ∀ᵐ y ∂ν, y∈{z : Plane | z.1≤ρ} :=
    (ae_map_iff hφ.measurable.aemeasurable (measurableSet_le measurable_fst measurable_const)).mpr
      ((ringMeasure_ae_mem_upperRing α χ n).mono hrad)
  rw [Measure.restrict_eq_self_of_ae_mem hmem] at H
  have hh := diskKernel_plane (mul_pos hδ hρ) x
  have hfi := hh.1.smul_measure (by exact ENNReal.ofReal_ne_top : ENNReal.ofReal (Q*ρ)≠⊤)
  have hm : Measurable F := by
    have H := continuous_meridionalRadius.measurable.comp (measurable_const.sub measurable_id : Measurable (fun y : Plane => x-y))
    exact H.inv.ite (measurableSet_lt H measurable_const) measurable_const
  have hzero (y : Plane) : 0≤F y := by dsimp [F,diskKernel];split <;> positivity [show 0≤meridionalRadius (x-y) from norm_nonneg _]
  have HF := integral_mono_measure H (Filter.Eventually.of_forall hzero) hfi
  rw [integral_smul_measure,ENNReal.toReal_ofReal (mul_nonneg hQ hρ.le),smul_eq_mul,hh.2] at HF
  rw [integral_map hφ.measurable.aemeasurable hm.aestronglyMeasurable] at HF
  exact ⟨(integrable_map_measure hm.aestronglyMeasurable hφ.measurable.aemeasurable).mp (hfi.mono_measure H),
    HF.trans_eq (by dsimp [Q];ring)⟩

end
end EulerBlowup
