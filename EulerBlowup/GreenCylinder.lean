import EulerBlowup.GreenInnerBall
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! The Green potential of transported vorticity in a cylinder.
Integrating along the vertical coordinate first gives an estimate uniform in its height. -/
namespace EulerBlowup
open MeasureTheory Set Filter Real
open scoped ENNReal Topology
noncomputable section
local notation "Plane" => ℝ × ℝ

private theorem axial_slice_integral {a H : ℝ} (ha : 0 < a) (z : ℝ) :
    (∫ v in (0:ℝ)..H, (a+(z-v)^2)^(-(3/2:ℝ))) ≤ 2/a := by
  let D := fun v : ℝ => a+(v-z)^2
  let g := fun v : ℝ => (v-z)*(D v)^(-(1/2:ℝ))
  have hd (v : ℝ) : 0 < D v := by dsimp [D]; positivity
  have hder (v : ℝ) : HasDerivAt g (a*(a+(z-v)^2)^(-(3/2:ℝ))) v := by
    have d₁ := (hasDerivAt_id v).sub_const z
    have d₂ := (((d₁.pow 2).const_add a).rpow_const (p := -(1/2:ℝ)) (Or.inl (hd v).ne'))
    convert d₁.mul d₂ using 1
    have heq : (D v)^(-(1/2:ℝ)) = (D v)^(-(3/2:ℝ))*D v := by
      rw [show -(1/2:ℝ) = -(3/2:ℝ)+1 by norm_num, Real.rpow_add (hd v),Real.rpow_one]
    change a*(a+(z-v)^2)^(-(3/2:ℝ)) = _
    rw [show (z-v)^2=(v-z)^2 by ring]
    dsimp only [D] at heq
    simp only [Pi.pow_apply,id_eq,Nat.cast_ofNat,one_mul,mul_one] 
    rw [show -(1/2:ℝ)-1 = -(3/2:ℝ) by norm_num, heq]
    ring
  have hbound (v : ℝ) : |g v| ≤ 1 := by
    have he : (D v)^(-(1/2:ℝ)) = (sqrt (D v))⁻¹ := by rw [Real.rpow_neg (hd v).le,Real.sqrt_eq_rpow]
    rw [show g v = (v-z)/sqrt (D v) from by unfold g; rw [he,div_eq_mul_inv],abs_div,
      abs_of_nonneg (sqrt_nonneg _),div_le_iff₀ (sqrt_pos.mpr (hd v)),one_mul]
    apply (le_sqrt (abs_nonneg _) (hd v).le).2
    rw [sq_abs]; dsimp [D]; linarith
  have hc : Continuous (fun v : ℝ => (a+(z-v)^2)^(-(3/2:ℝ))) := by
    apply Continuous.rpow_const (by fun_prop)
    intro v; left; positivity
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := H)
    (fun v _ => hder v) ((hc.const_mul a).intervalIntegrable ..)
  rw [intervalIntegral.integral_const_mul] at h
  apply (le_div_iff₀ ha).mpr
  linarith [(abs_le.mp (hbound H)).2,(abs_le.mp (hbound 0)).1]

private theorem cylinder_green_slice {x : Plane} (hr : 0 < x.1) (hz : 0 < x.2)
    {r H : ℝ} (hr' : 0 < r) (hne : x.1 ≠ r) (hH : 0 < H) :
    IntegrableOn (fun v : ℝ => 2*π*meridionalGreen x (r,v)) (Ioc 0 H) ∧
      (∫ v in Ioc 0 H, 2*π*meridionalGreen x (r,v)) ≤ 2*π*r^2 := by
  let A := fun θ : ℝ => verticalPairHorizontal x (r,0) θ
  let f := fun (v θ : ℝ) => x.1^2*r^2*sin θ^2*(A θ+(x.2-v)^2)^(-(3/2:ℝ))
  have ha (θ : ℝ) : 0 < A θ := by
    change 0 < (x.1-r)^2+2*x.1*r*(1-cos θ)
    have h := mul_nonneg (by positivity : 0≤2*x.1*r) (sub_nonneg.mpr (cos_le_one θ))
    linarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hne)]
  have hA : Continuous A := by dsimp [A,verticalPairHorizontal]; fun_prop
  have hc : Continuous (Function.uncurry f) := by
    change Continuous (fun p : Plane => x.1^2*r^2*sin p.2^2*(A p.2+(x.2-p.1)^2)^(-(3/2:ℝ)))
    apply Continuous.mul (by fun_prop)
    apply Continuous.rpow_const (by fun_prop)
    intro p; exact Or.inl (add_pos_of_pos_of_nonneg (ha p.2) (sq_nonneg _)).ne'
  let T := Ioc (0:ℝ) H
  let V := Ioc (0:ℝ) π
  have pair : Integrable (Function.uncurry f) ((volume.restrict T).prod (volume.restrict V)) := by
    rw [Measure.prod_restrict]
    apply (hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    exact prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self
  have hslice : Integrable (fun v => ∫ θ in V, f v θ) (volume.restrict T) := pair.integral_prod_left
  have HG (v : ℝ) (hv : v ∈ T) : 0 ≤ 2*π*meridionalGreen x (r,v) ∧
      2*π*meridionalGreen x (r,v) ≤ ∫ θ in V, f v θ := by
    have ne : x ≠ (r,v) := fun h => hne (congrArg Prod.fst h)
    have hpos := meridionalGreen_pos hr hz hr' hv.1 ne
    refine ⟨mul_nonneg (by positivity) hpos.le,?_⟩
    have D (b : Bool) (θ : ℝ) : 0 < verticalPairDenominator b x (r,v) θ := add_pos_of_pos_of_nonneg (ha θ) (sq_nonneg _)
    have negpart : 0 ≤ ∫ θ in (0:ℝ)..π, sin θ^2 * (verticalPairDenominator true x (r,v) θ)^(-(3/2:ℝ)) :=
      intervalIntegral.integral_nonneg pi_pos.le (fun θ _ => by positivity [(D true θ).le])
    dsimp only [meridionalGreen]
    rw [green_angle_parts false x (r,v) (D false),green_angle_parts true x (r,v) (D true)]
    have equiv : (∫ θ in V, f v θ) = (x.1^2*r^2)*(∫ θ in (0:ℝ)..π,
      sin θ^2*(verticalPairDenominator false x (r,v) θ)^(-(3/2:ℝ))) := by
      rw [intervalIntegral.integral_of_le pi_pos.le,← integral_const_mul]
      apply integral_congr_ae; filter_upwards with θ
      dsimp [f,A,verticalPairDenominator,verticalPairHorizontal]; ring
    rw [equiv]
    field_simp [Real.pi_ne_zero]
    linarith only [negpart]
  have Hmeas : Measurable (fun v : ℝ => 2*π*meridionalGreen x (r,v)) :=
    ((measurable_green_at x).comp (measurable_const.prodMk measurable_id)).const_mul _
  have HGae := (ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioc (a := 0) (b := H))).mono HG
  have hi : Integrable (fun v : ℝ => 2*π*meridionalGreen x (r,v)) (volume.restrict T) :=
    hslice.mono' Hmeas.aestronglyMeasurable (HGae.mono fun v h => by simpa [Real.norm_of_nonneg h.1] using h.2)
  refine ⟨hi,(integral_mono_ae hi hslice (HGae.mono fun _ h => h.2)).trans ?_⟩
  rw [integral_integral_swap (f := f) pair]
  have Hθ (θ : ℝ) : (∫ v in T, f v θ) ≤ 2*r^2 := by
    change (∫ v in Ioc 0 H, (x.1^2*r^2*sin θ^2)*(A θ+(x.2-v)^2)^(-(3/2:ℝ))) ≤ _
    rw [integral_const_mul,← intervalIntegral.integral_of_le hH.le]
    have h := axial_slice_integral (H := H) (ha θ) x.2
    apply (mul_le_mul_of_nonneg_left h (by positivity : 0≤x.1^2*r^2*sin θ^2)).trans
    have hangle : x.1^2*sin θ^2 ≤ A θ := by
      dsimp [A,verticalPairHorizontal]
      nlinarith [sq_nonneg (r-x.1*cos θ),mul_eq_zero_of_left (by linarith [sin_sq_add_cos_sq θ] : sin θ^2+cos θ^2-1=0) (x.1^2)]
    calc _ = (2*r^2)*((x.1^2*sin θ^2)/A θ) := by ring
         _ ≤ _ := mul_le_of_le_one_right (by positivity) ((div_le_one (ha θ)).mpr hangle)
  have H' := integral_mono_ae pair.integral_prod_right (integrable_const (μ := volume.restrict V) (2*r^2)) (Eventually.of_forall Hθ)
  simpa only [integral_const,Measure.real,Measure.restrict_apply_univ,Real.volume_Ioc,ENNReal.toReal_ofReal pi_pos.le,
    sub_zero,smul_eq_mul,V,mul_left_comm,mul_comm,mul_assoc] using H'

private theorem green_cylinder_integral {x : Plane} (hr : 0 < x.1) (hz : 0 < x.2)
    {ρ H : ℝ} (hρ : 0 < ρ) (hH : 0 < H) :
    let C := Ioc (0:ℝ) ρ ×ˢ Ioc (0:ℝ) H
    let g := fun y => 2*π*meridionalGreen x y
    IntegrableOn g C ∧ (∫ y in C, g y) ≤ (2*π/3)*ρ^3 := by
  let g := fun y => 2*π*meridionalGreen x y
  let μ := (volume : Measure ℝ).restrict (Ioc 0 ρ)
  let ν := (volume : Measure ℝ).restrict (Ioc 0 H)
  have hm : Measurable g := (measurable_green_at x).const_mul _
  have hne : ∀ᵐ r ∂μ, r ≠ x.1 := (volume.ae_ne x.1).filter_mono (ae_mono Measure.restrict_le_self)
  have Hslice : ∀ᵐ r ∂μ, Integrable (fun v => g (r,v)) ν ∧
      (∫ v, ‖g (r,v)‖ ∂ν) = (∫ v, g (r,v) ∂ν) ∧ (∫ v, g (r,v) ∂ν) ≤ 2*π*r^2 := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioc (a := 0) (b := ρ)),hne] with r hr0 hrne
    have B := cylinder_green_slice hr hz hr0.1 hrne.symm hH
    refine ⟨B.1,?_,B.2⟩
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioc (a := 0) (b := H))] with v hv
    have H := meridionalGreen_pos (x := x) (y := (r,v)) hr hz hr0.1 hv.1 (fun heq => hrne (congrArg Prod.fst heq.symm))
    exact Real.norm_of_nonneg (mul_nonneg (by positivity) H.le)
  have hab : Integrable (fun r : ℝ => 2*π*r^2) μ :=
    (Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioc_subset_Icc_self
  have hi : Integrable g (μ.prod ν) := (integrable_prod_iff hm.aestronglyMeasurable).2
    ⟨Hslice.mono (fun _ h => h.1),hab.mono' (hm.norm.stronglyMeasurable.integral_prod_right' (ν := ν)).aestronglyMeasurable
      (Hslice.mono fun r h => by rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _),h.2.1]; exact h.2.2)⟩
  dsimp only
  rw [IntegrableOn,Measure.volume_eq_prod,←Measure.prod_restrict]
  refine ⟨hi,?_⟩
  change (∫ y, g y ∂μ.prod ν) ≤ _
  rw [integral_prod g hi]
  apply (integral_mono_ae hi.integral_prod_left hab (Hslice.mono fun _ h => h.2.2)).trans
  change (∫ r in Ioc 0 ρ, 2*π*r^2) ≤ _
  rw [←intervalIntegral.integral_of_le hρ.le,intervalIntegral.integral_const_mul,integral_pow]
  norm_num
  ring_nf
  exact le_rfl

/-- A cylinder of radius ρ gives a potential bound independent of its height.
The estimate holds at every upper-quadrant observation point. -/
theorem ring_green_potential_in_cylinder {α : ℝ} (χ : RingCutoff) (hp : 0 < α) (hα : α < 1/3)
    (n : ℕ) {φ : Plane → Plane} (hc : Continuous φ)
    (hd : ∀ y ∈ upperRing α χ n, DifferentiableAt ℝ φ y) (hi : InjOn φ (upperRing α χ n))
    (hpos : ∀ y ∈ upperRing α χ n, 0 < (φ y).1 ∧ 0 < (φ y).2)
    (hj : ∀ y ∈ upperRing α χ n, (φ y).1*LinearMap.det (fderiv ℝ φ y).toLinearMap = y.1)
    {Q ρ : ℝ} (hQ : 0 ≤ Q) (hρ : 0 < ρ)
    (hbound : ∀ y ∈ upperRing α χ n, -initialVorticity α χ y.1 y.2/y.1 ≤ Q)
    (hrad : ∀ y ∈ upperRing α χ n, (φ y).1 ≤ ρ)
    {x : Plane} (hr : 0 < x.1) (hz : 0 < x.2) :
    Integrable (fun y => meridionalGreen x (φ y)) (ringMeasure α χ n) ∧
      2*π*(∫ y, meridionalGreen x (φ y) ∂ringMeasure α χ n) ≤ (2*π/3)*Q*ρ^4 := by
  let μ := ringMeasure α χ n
  let ν := μ.map φ
  have K := (isCompact_upperRing χ n hp hα).image (continuous_snd.comp hc)
  obtain ⟨B,hB⟩ := K.bddAbove
  let H := max B 1
  have hH : 0 < H := lt_of_lt_of_le zero_lt_one (le_max_right ..)
  let C := Ioc (0:ℝ) ρ ×ˢ Ioc (0:ℝ) H
  have hC : MeasurableSet C := measurableSet_Ioc.prod measurableSet_Ioc
  have hmem : ∀ᵐ y ∂ν, y ∈ C := (ae_map_iff hc.measurable.aemeasurable hC).2
    ((ringMeasure_ae_mem_upperRing α χ n).mono fun y hy =>
      ⟨⟨(hpos y hy).1,hrad y hy⟩,⟨(hpos y hy).2,(hB ⟨y,hy,rfl⟩).trans (le_max_left ..)⟩⟩)
  have hmass : ν.restrict C = ν := Measure.restrict_eq_self_of_ae_mem hmem
  let D := {y : Plane | y.1 ≤ ρ}
  have hD : ν.restrict D ≤ ENNReal.ofReal (Q*ρ) • volume :=
    ringMeasure_map_restrict_radius_le χ hp hα n hc hd hi (fun y hy => (hpos y hy).1) hj hQ hbound
  have hCD : C ⊆ D := fun _ hy => hy.1.2
  have hdom : ν ≤ ENNReal.ofReal (Q*ρ) • volume.restrict C := by
    have HH := Measure.restrict_mono_measure hD C
    rw [Measure.restrict_restrict hC,inter_eq_left.mpr hCD,hmass,Measure.restrict_smul] at HH
    exact HH
  let G := fun y => 2*π*meridionalGreen x y
  have hG := green_cylinder_integral hr hz hρ hH
  have hin : Integrable G ν := (hG.1.smul_measure (by exact ENNReal.ofReal_ne_top : ENNReal.ofReal (Q*ρ) ≠ ⊤)).mono_measure hdom
  have hsign : ∀ᵐ y ∂volume.restrict C, 0 ≤ G y := by
    have hne := (volume.ae_ne x).filter_mono (ae_mono (Measure.restrict_le_self (s := C)))
    filter_upwards [ae_restrict_mem hC,hne] with y hy h
    exact mul_nonneg (by positivity) (meridionalGreen_pos hr hz hy.1.1 hy.2.1 h.symm).le
  have hbig := integral_mono_measure hdom (Measure.ae_smul_measure hsign _) (hG.1.smul_measure ENNReal.ofReal_ne_top)
  rw [integral_smul_measure,ENNReal.toReal_ofReal (mul_nonneg hQ hρ.le), smul_eq_mul] at hbig
  have hπ : 2*π ≠ 0 := by positivity
  have hmeas : Measurable G := (measurable_green_at x).const_mul _
  have hgi := (integrable_map_measure hmeas.aestronglyMeasurable hc.measurable.aemeasurable).1 hin
  constructor
  · have h := hgi.const_mul (2*π)⁻¹
    simpa [G,Function.comp_def,←mul_assoc,hπ] using h
  · have H' := hbig.trans (mul_le_mul_of_nonneg_left hG.2 (mul_nonneg hQ hρ.le))
    rw [integral_map hc.measurable.aemeasurable hmeas.aestronglyMeasurable] at H'
    change (∫ y, 2*π*meridionalGreen x (φ y) ∂μ) ≤ _ at H'
    rw [integral_const_mul] at H'
    calc _ ≤ _ := H'
         _ = _ := by ring
/-- A radial bound for the source labels controls the full pair integral.
The constants here are independent of the height of the vortex ring. -/
theorem ring_pair_cylinder {α : ℝ} (χ : RingCutoff) (hp : 0 < α) (hα : α < 1/3)
    (n : ℕ) {φ : Plane → Plane} (hc : Continuous φ)
    (hd : ∀ y ∈ upperRing α χ n, DifferentiableAt ℝ φ y) (hi : InjOn φ (upperRing α χ n))
    (hpos : ∀ y ∈ upperRing α χ n, 0 < (φ y).1 ∧ 0 < (φ y).2)
    (hj : ∀ y ∈ upperRing α χ n, (φ y).1*LinearMap.det (fderiv ℝ φ y).toLinearMap = y.1)
    {ρ : ℝ} (hρ : 0 < ρ) (hrad : ∀ y ∈ upperRing α χ n, (φ y).1 ≤ ρ) :
    let μ := ringMeasure α χ n
    2*π*(∫ y, ∫ y', meridionalGreen (φ y) (φ y') ∂μ ∂μ) ≤
      (2*π/3)*initialR α n^(α-1)*ρ^4*μ.real univ := by
  let μ := ringMeasure α χ n
  letI := ringMeasure_isFiniteMeasure α χ n hp hα
  let Q := initialR α n^(α-1)
  let K := fun y y' => meridionalGreen (φ y) (φ y')
  have qs : ∀ y ∈ upperRing α χ n, -initialVorticity α χ y.1 y.2/y.1 ≤ Q := by
    intro y hy
    apply (div_le_iff₀ hy.1).mpr
    rw [←ringSourceDensity_eq_neg_initialVorticity hp hα hy]
    exact ringSourceDensity_le_specific χ hp hα hy
  have hB (y : Plane) (hy : y ∈ upperRing α χ n) := ring_green_potential_in_cylinder χ hp hα n hc hd hi hpos hj
    (Real.rpow_nonneg (initialR_pos α hp hα n).le _) hρ qs hrad (hpos y hy).1 (hpos y hy).2
  have hM : Measurable (Function.uncurry K) := measurable_meridionalGreen.comp
    ((hc.measurable.comp measurable_fst).prodMk (hc.measurable.comp measurable_snd))
  have hM' : Measurable (fun y => 2*π*(∫ y', K y y' ∂μ)) := hM.stronglyMeasurable.integral_prod_right'.measurable.const_mul _
  have hab : ∀ᵐ y ∂μ, ‖2*π*(∫ y', K y y' ∂μ)‖ ≤ (2*π/3)*Q*ρ^4 := by
    filter_upwards [ringMeasure_ae_mem_upperRing α χ n] with y hy
    have hdiff : ∀ᵐ y' ∂μ, y' ≠ y := (withDensity_absolutelyContinuous _ _)
      ((volume.ae_ne y).filter_mono (ae_mono Measure.restrict_le_self))
    have sign : 0 ≤ ∫ y', K y y' ∂μ := by
      apply integral_nonneg_of_ae
      filter_upwards [hdiff,ringMeasure_ae_mem_upperRing α χ n] with y' hy' hym
      exact (meridionalGreen_pos (hpos _ hy).1 (hpos _ hy).2 (hpos _ hym).1 (hpos _ hym).2
        (fun heq => hy' (hi hym hy heq.symm))).le
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) sign)]
    exact (hB y hy).2
  have hconst := integrable_const (μ := μ) ((2*π/3)*Q*ρ^4)
  have houter := hconst.mono' hM'.aestronglyMeasurable hab
  have HH := integral_mono_ae houter hconst (hab.mono fun y h => (le_abs_self _).trans h)
  rw [integral_const_mul,integral_const,smul_eq_mul,mul_comm (μ.real univ)] at HH
  exact HH

/-- Initial pair bound used to start the active-pair estimate. -/
theorem initial_ring_pair_le {α : ℝ} (χ : RingCutoff) (hp : 0 < α) (hα : α < 1/3) (n : ℕ) :
    let μ := ringMeasure α χ n
    2*π*(∫ y, ∫ y', meridionalGreen y y' ∂μ ∂μ) ≤ 80*initialR α n^(3+α)*μ.real univ := by
  let R := initialR α n
  have hR : 0 < R := initialR_pos α hp hα n
  have h := ring_pair_cylinder χ hp hα n (φ := id) continuous_id (fun _ _ => differentiableAt_id)
    (fun _ _ _ _ h => h) (fun y hy => ⟨hy.1,hy.2.1⟩) (fun y _ => by simp)
    (by positivity : 0<2*R) (fun y hy => (upperRing_radial_bounds hp hα hy).2.le)
  apply h.trans
  apply mul_le_mul_of_nonneg_right _ measureReal_nonneg
  have he : R^(3+α) = R^(α-1)*R^4 := by
    rw [show (3+α) = (α-1)+4 by ring,Real.rpow_add hR,Real.rpow_ofNat]
  change 2*π/3*R^(α-1)*(2*R)^4 ≤ 80*R^(3+α)
  rw [he]
  have hh := mul_le_mul_of_nonneg_right pi_lt_four.le (mul_nonneg (Real.rpow_nonneg hR.le (α-1)) (pow_nonneg hR.le 4))
  nlinarith [mul_nonneg (Real.rpow_nonneg hR.le (α-1)) (pow_nonneg hR.le 4)]

end
end EulerBlowup
