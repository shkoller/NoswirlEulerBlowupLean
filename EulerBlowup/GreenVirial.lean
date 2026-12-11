import EulerBlowup.GreenVirialVelocity
import EulerBlowup.GreenVirialSource

/-! The exact linear comparison identity for the Green energy of a material ring. -/
namespace EulerBlowup
open Set Filter MeasureTheory MeasureTheory.Measure
open scoped Topology ContDiff NNReal ENNReal
noncomputable section
local notation "Plane" => ℝ × ℝ
local notation "Upper" => SProd.sprod (Ioi (0:ℝ)) (Ioi (0:ℝ))

private theorem virial_embedding_norm_ge (x : Plane) : ‖x‖ ≤ ‖meridionalEmbedding x‖ := by
  rw [Prod.norm_def,max_le_iff]
  have hr := PiLp.norm_apply_le (meridionalEmbedding x) (0:Fin 3)
  have hz := PiLp.norm_apply_le (meridionalEmbedding x) (2:Fin 3)
  simpa only [meridionalEmbedding_coords,WithLp.ofLp_toLp,Matrix.cons_val_zero,Matrix.cons_val_succ,
    Matrix.cons_val_one] using And.intro hr hz

private theorem virial_velocity_decay {q : ℝ → ℝ → ℝ}
    (hc : Continuous (azimuthalVorticity q)) (hs : HasCompactSupport (azimuthalVorticity q))
    (ho : ∀ r z, q r (-z) = -q r z) :
    ∃ C N : ℝ, 0 ≤ C ∧ 1 ≤ N ∧ ∀ x : Plane, N ≤ ‖x‖ →
      let W : Space := (4*Real.pi)⁻¹ • ∫ y, biotIntegrand (azimuthalVorticity q) (meridionalEmbedding x) y
      ‖W 0‖ ≤ C/(‖x‖^4) ∧ ‖W 2‖ ≤ C/(‖x‖^4) := by
  let w := azimuthalVorticity q
  obtain ⟨B,hB⟩ := hs.exists_bound_of_continuousOn continuous_id.continuousOn
  obtain ⟨K,hK,h⟩ := azimuthalVorticity_fourth_power_decay
  let m := ∫ y, ‖y‖^2*‖w y‖
  have hm : 0 ≤ m := integral_nonneg (fun _ => by positivity)
  refine ⟨K*m,max 1 (2*B),mul_nonneg hK hm,le_max_left ..,fun x hx => ?_⟩
  have hx1 : 0 < ‖x‖ := zero_lt_one.trans_le ((le_max_left ..).trans hx)
  have hrad (y : Space) (hy : w y ≠ 0) : 2*‖y‖ ≤ ‖meridionalEmbedding x‖ :=
    ((mul_le_mul_of_nonneg_left (hB y (subset_tsupport _ hy)) (by norm_num)).trans
      ((le_max_right ..).trans hx)).trans (virial_embedding_norm_ge x)
  let W := (4*Real.pi)⁻¹ • ∫ y, biotIntegrand w (meridionalEmbedding x) y
  have hbound : ‖W‖ ≤ K*m/(‖x‖^4) := by
    refine (h q (fun r _ z => ho r z) hc hs (meridionalEmbedding x) hrad).trans ?_
    change K*(‖meridionalEmbedding x‖^4)⁻¹*m ≤ _
    rw [show K*(‖meridionalEmbedding x‖^4)⁻¹*m = K*m/(‖meridionalEmbedding x‖^4) by
      rw [div_eq_mul_inv]; ring]
    exact div_le_div_of_nonneg_left (mul_nonneg hK hm) (pow_pos hx1 _)
      (pow_le_pow_left₀ hx1.le (virial_embedding_norm_ge x) _)
  exact ⟨(PiLp.norm_apply_le W 0).trans hbound,(PiLp.norm_apply_le W 2).trans hbound⟩

private theorem transportedRing_virial_label_velocity {α : ℝ} (χ : RingCutoff) (hp : 0 < α)
    (hα : α < 1/3) (n : ℕ) {φ : Plane → Plane} {q : ℝ → ℝ → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hinj : Function.Injective φ)
    (hpos : ∀ Y ∈ upperRing α χ n, φ Y ∈ Upper)
    (hj : ∀ Y ∈ upperRing α χ n, (φ Y).1*LinearMap.det (fderiv ℝ φ Y).toLinearMap = Y.1)
    (ht : ∀ Y ∈ upperRing α χ n, q (φ Y).1 (φ Y).2 =
      (φ Y).1/Y.1*initialVorticity α χ Y.1 Y.2)
    (ho : ∀ r z, q r (-z) = -q r z) :
    let W := transportedRingVelocity α χ φ q n
    let a := fun x : Plane => W (meridionalEmbedding x) 0
    let b := fun x : Plane => W (meridionalEmbedding x) 2
    let μ := ringMeasure α χ n
    Integrable (fun x : Plane => x.1*a x^2) ∧ Integrable (fun x : Plane => x.1*b x^2) ∧
    ∀ ν κ : ℝ, (∫ Y, (φ Y).1*(κ*(φ Y).2*a (φ Y)-ν*(φ Y).1*b (φ Y)) ∂μ) =
      (κ/2)*(∫ x in Upper, x.1*a x^2)+((2*ν-κ)/2)*(∫ x in Upper, x.1*b x^2) := by
  let B := φ '' upperRing α χ n
  let Q := isolatedRingAmplitude B q
  let W := transportedRingVelocity α χ φ q n
  let a := fun x : Plane => W (meridionalEmbedding x) 0
  let b := fun x : Plane => W (meridionalEmbedding x) 2
  let f := fun x : Plane => -Q x.1 x.2
  have hB := (isCompact_upperRing χ n hp hα).image hφ.continuous
  have hBU : B ⊆ Upper := by rintro _ ⟨y,hy,rfl⟩; exact hpos y hy
  have hU : MeasurableSet (Upper : Set Plane) := measurableSet_Ioi.prod measurableSet_Ioi
  have hW := transportedRingVelocity_eq_isolated (q := q) χ hp hα n hφ.continuous
  change W = (fun x : Space => (4*Real.pi)⁻¹ • ∫ y, biotIntegrand (azimuthalVorticity Q) x y) at hW
  obtain ⟨hω,hωc⟩ := transported_isolatedRing_source_contDiff χ hp hα n hφ hinj hpos hj ht ho
  change ContDiff ℝ 1 (azimuthalVorticity Q) at hω
  change HasCompactSupport (azimuthalVorticity Q) at hωc
  have hQodd : ∀ r z, Q r (-z) = -Q r z := isolatedRingAmplitude_odd ho
  have hV := isolated_biotSavart_contDiff hω hωc
  have hCW : ContDiff ℝ 1 W := hW.symm ▸ hV
  have ha : ContDiff ℝ 1 a := (EuclideanSpace.proj (𝕜 := ℝ) (0:Fin 3)).contDiff.comp
    (hCW.comp meridionalEmbedding.contDiff)
  have hb : ContDiff ℝ 1 b := (EuclideanSpace.proj (𝕜 := ℝ) (2:Fin 3)).contDiff.comp
    (hCW.comp meridionalEmbedding.contDiff)
  have hdiv (x : Plane) (hx : x ∈ Upper) : x.1*meridionalDr a x+a x+x.1*meridionalDz b x = 0 := by
    unfold a b
    rw [hW]
    exact virial_biotSavart_meridional_divergence hω.continuous hωc hV x hx
  have hcurl (x : Plane) (hx : x ∈ Upper) : f x = meridionalDr b x-meridionalDz a x := by
    unfold a b
    rw [hW]
    exact virial_biotSavart_meridional_curl hω.continuous hωc hV x hx.1
  have hb₀ (r : ℝ) (_ : 0 < r) : b (r,0) = 0 := by
    unfold b
    rw [hW]
    exact biotSavart_equatorial_zero hω.continuous hωc hQodd r
  obtain ⟨C,N,hC,hN,hdec⟩ := virial_velocity_decay hω.continuous hωc hQodd
  have hDecay (x : Plane) (hx : N ≤ ‖x‖) : ‖a x‖ ≤ C/(‖x‖^4) ∧ ‖b x‖ ≤ C/(‖x‖^4) := by
    unfold a b
    rw [hW]
    exact hdec x hx
  refine ⟨integrable_meridional_kinetic ha.continuous hN (fun x hx => (hDecay x hx).1),
    integrable_meridional_kinetic hb.continuous hN (fun x hx => (hDecay x hx).2),fun ν κ => ?_⟩
  let g := fun x : Plane => x.1*(κ*x.2*a x-ν*x.1*b x)
  have hg : Continuous g := by unfold g; fun_prop
  have hf : ContinuousOn f Upper := by
    intro x hx
    exact (contDiffAt_isolatedRingAmplitude_upper χ hp hα n hφ hinj hj ht hx).continuousAt.neg.continuousWithinAt
  have hfc (x : Plane) (hx : x ∈ Upper) (hxB : x ∉ B) : f x = 0 := by
    unfold f Q isolatedRingAmplitude
    have hh : (x.1,|x.2|) ∉ B := by rwa [abs_of_pos (show 0 < x.2 from hx.2)]
    rw [indicator_of_notMem hh,neg_zero]
  have hiB := ((hf.mul hg.continuousOn).mono hBU).integrableOn_compact (μ := volume) hB
  have hieq : EqOn (B.indicator (fun x => f x*g x)) (fun x => f x*g x) Upper := by
    intro x hx
    by_cases hxB : x ∈ B
    · exact indicator_of_mem hxB _
    · rw [indicator_of_notMem hxB]
      change 0 = f x*g x
      rw [hfc x hx hxB,zero_mul]
  have hi := ((hiB.integrable_indicator hB.measurableSet).integrableOn (s := Upper)).congr_fun hieq hU
  have hvirial := meridional_linear_virial ha hb hdiv hcurl hb₀ hC hN hDecay ν κ hi
  have htransport : (∫ x in Upper, f x*g x) = ∫ Y, g (φ Y) ∂ringMeasure α χ n := by
    have hrestrict : (∫ x in Upper, f x*g x) = ∫ x in B, f x*g x :=
      setIntegral_eq_of_subset_of_forall_diff_eq_zero hU hBU
        (f := fun x => f x*g x) (fun x hx => by change f x*g x = 0; rw [hfc x hx.1 hx.2,zero_mul])
    rw [hrestrict]
    exact integral_transported_ring χ hp hα n (fun y _ => hφ.differentiable one_ne_zero y) hinj.injOn
      (fun y hy => (hpos y hy).1) hj
      (fun y hy => by
        unfold Q isolatedRingAmplitude
        have hh : ((φ y).1,|(φ y).2|) ∈ B := by
          rw [abs_of_pos (show 0 < (φ y).2 from (hpos y hy).2)]
          exact mem_image_of_mem _ hy
        rw [indicator_of_mem hh]
        exact ht y hy) g
  change (∫ x in Upper, f x*g x) = _ at hvirial
  rw [htransport] at hvirial
  exact hvirial

private theorem greenSpatialD_pair_dilation {x y : Plane} (hx : x ∈ Upper) (hy : y ∈ Upper)
    (hxy : x ≠ y) : greenSpatialD x y x+greenSpatialD y x y = meridionalGreen x y := by
  have h := meridionalGreen_hasFDerivAt_pair hx hy hxy
  have hp := ((hasDerivAt_id (1:ℝ)).smul_const x).prodMk ((hasDerivAt_id (1:ℝ)).smul_const y)
  have hg : HasFDerivAt (fun p : Plane × Plane => meridionalGreen p.1 p.2)
      ((greenSpatialD x y).comp (ContinuousLinearMap.fst ℝ Plane Plane) +
        (greenSpatialD y x).comp (ContinuousLinearMap.snd ℝ Plane Plane))
      ((fun c : ℝ => (id c • x,id c • y)) 1) := by simpa using h
  have hh := hg.comp_hasDerivAt (1:ℝ) hp
  have hh' : HasDerivAt (fun c : ℝ => meridionalGreen (c • x) (c • y))
      (greenSpatialD x y x+greenSpatialD y x y) 1 := by simpa using hh
  exact hh'.unique (meridionalGreen_hasDerivAt_dilate hx.1.le hy.1.le)

/-- The simultaneous linear strain variation of the Green pair energy.
The coefficient four and the radial kinetic energy term hold at any slice
with a regular transported ring. -/
theorem transportedRing_coulomb_linear {α : ℝ} (χ : RingCutoff) (hp : 0 < α)
    (hα : α < 1/3) (n : ℕ) {φ : Plane → Plane} {q : ℝ → ℝ → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hinj : Function.Injective φ)
    (hpos : ∀ Y ∈ upperRing α χ n, φ Y ∈ Upper)
    (hj : ∀ Y ∈ upperRing α χ n, (φ Y).1*LinearMap.det (fderiv ℝ φ Y).toLinearMap = Y.1)
    (ht : ∀ Y ∈ upperRing α χ n, q (φ Y).1 (φ Y).2 =
      (φ Y).1/Y.1*initialVorticity α χ Y.1 Y.2)
    (hq : Continuous (azimuthalVorticity q)) (hsp : HasCompactSupport (azimuthalVorticity q))
    (ho : ∀ r z, q r (-z) = -q r z)
    {c : ℝ} (hc : 0 < c) (hsep : ∀ Y ∈ upperRing α χ n, ∀ Z ∈ upperRing α χ n,
      c*‖Y-Z‖ ≤ ‖φ Y-φ Z‖) :
    let μ := ringMeasure α χ n
    let E := 2*Real.pi*(∫ Y, ∫ Z, meridionalGreen (φ Y) (φ Z) ∂μ ∂μ)
    let A := fun x : Plane => (x.1,-2*x.2)
    let W := transportedRingVelocity α χ φ q n
    let Ar := ∫ x in Upper, x.1*(W (meridionalEmbedding x) 0)^2
    Integrable (fun YZ : Plane × Plane => greenSpatialD (φ YZ.1) (φ YZ.2) (A (φ YZ.1)) +
      greenSpatialD (φ YZ.2) (φ YZ.1) (A (φ YZ.2))) (μ.prod μ) ∧
    2*Real.pi*(∫ Y, ∫ Z, greenSpatialD (φ Y) (φ Z) (A (φ Y)) +
      greenSpatialD (φ Z) (φ Y) (A (φ Z)) ∂μ ∂μ) = 4*E-12*Real.pi*Ar ∧
    4*Real.pi*(∫ Y, ∫ Z, greenSpatialD (φ Y) (φ Z) (A (φ Y)) ∂μ ∂μ) ≤ 4*E := by
  let μ := ringMeasure α χ n
  let S := upperRing α χ n
  let E := 2*Real.pi*(∫ Y, ∫ Z, meridionalGreen (φ Y) (φ Z) ∂μ ∂μ)
  let W := transportedRingVelocity α χ φ q n
  let a := fun x : Plane => W (meridionalEmbedding x) 0
  let b := fun x : Plane => W (meridionalEmbedding x) 2
  let Ar := ∫ x in Upper, x.1*a x^2
  let Az := ∫ x in Upper, x.1*b x^2
  let U := fun (ν κ : ℝ) (x : Plane) => (ν*x.1,κ*x.2)
  let J := fun (ν κ : ℝ) (YZ : Plane × Plane) => greenSpatialD (φ YZ.1) (φ YZ.2) (U ν κ (φ YZ.1))
  letI := ringMeasure_isFiniteMeasure α χ n hp hα
  have hS := ringMeasure_ae_mem_upperRing α χ n
  have hComp := isCompact_upperRing χ n hp hα
  have hφc := hφ.continuous
  obtain ⟨C,hC⟩ := ringMeasure_le_smul_volume χ n hp hα
  have hlow : ∃ e : ℝ, 0 < e ∧ ∀ Y ∈ S, e ≤ (φ Y).1 := by
    by_cases hs' : S.Nonempty
    · obtain ⟨Y,hY,hmin⟩ := hComp.exists_isMinOn hs' (continuous_fst.comp hφc).continuousOn
      exact ⟨(φ Y).1,(hpos Y hY).1,fun _ hz => hmin hz⟩
    · exact ⟨1,one_pos,fun Y hY => (hs' ⟨Y,hY⟩).elim⟩
  obtain ⟨e,he,hle⟩ := hlow
  obtain ⟨R,hR⟩ := hComp.exists_bound_of_continuousOn (continuous_fst.comp hφc).continuousOn
  have hR' (Y : Plane) (hY : Y ∈ S) : (φ Y).1 ≤ R := (le_abs_self _).trans (hR Y hY)
  have hDI := integrable_greenSpatialD_transport hC hS hφc.measurable hc he
    (fun Y hY => ⟨hle Y hY,(hpos Y hY).2⟩) hR' hsep
  have hGI := integrable_meridionalGreen_of_label_separation hC hS hφc.measurable hc hpos hR' hsep
  have hDi (ν κ : ℝ) : Integrable (J ν κ) (μ.prod μ) := by
    have hV : Continuous (U ν κ) :=
      (continuous_const.mul continuous_fst).prodMk (continuous_const.mul continuous_snd)
    obtain ⟨B,hB⟩ := hComp.exists_bound_of_continuousOn (hV.comp hφc).continuousOn
    have hD := measurable_greenSpatialD.comp ((hφc.measurable.comp measurable_fst).prodMk
      (hφc.measurable.comp measurable_snd))
    have hV' : Measurable (fun p : Plane × Plane => U ν κ (φ p.1)) :=
      (hV.comp hφc).measurable.comp measurable_fst
    have hev : Continuous (fun z : (Plane →L[ℝ] ℝ) × Plane => z.1 z.2) :=
      continuous_fst.clm_apply continuous_snd
    apply (hDI.norm.const_mul B).mono' ((hev.measurable.comp (hD.prodMk hV')).aestronglyMeasurable)
    filter_upwards [quasiMeasurePreserving_fst.ae hS] with p hp
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      ((mul_le_mul_of_nonneg_left (hB p.1 hp) (norm_nonneg _)).trans_eq (mul_comm ..))
  have hswapint (ν κ : ℝ) : Integrable (fun YZ => J ν κ YZ+J ν κ YZ.swap) (μ.prod μ) :=
    (hDi ν κ).add (hDi ν κ).swap
  have hsym (ν κ : ℝ) :
      (∫ Y, ∫ Z, J ν κ (Y,Z)+J ν κ (Z,Y) ∂μ ∂μ) =
        2*(∫ Y, ∫ Z, J ν κ (Y,Z) ∂μ ∂μ) := by
    have hprod := integral_prod _ (hswapint ν κ)
    simp only [Prod.swap_prod_mk] at hprod
    have hswap : Integrable (fun p : Plane × Plane => J ν κ p.swap) (μ.prod μ) :=
      (hDi ν κ).swap
    rw [← hprod, integral_add (hDi ν κ) hswap, integral_prod_swap (J ν κ),
      integral_prod _ (hDi ν κ)]
    ring
  have hGdil : (∫ Y, ∫ Z, meridionalGreen (φ Y) (φ Z) ∂μ ∂μ) =
      2*(∫ Y, ∫ Z, J 1 1 (Y,Z) ∂μ ∂μ) := by
    have hprod := integral_prod _ (hswapint 1 1)
    simp only [Prod.swap_prod_mk] at hprod
    rw [← hsym, ← hprod, ← integral_prod _ hGI]
    apply integral_congr_ae
    filter_upwards [quasiMeasurePreserving_fst.ae hS,quasiMeasurePreserving_snd.ae hS,ae_label_pair_ne hC]
      with p h₁ h₂ hn
    have heq := greenSpatialD_pair_dilation (hpos p.1 h₁) (hpos p.2 h₂) (fun hp => hn (hinj hp))
    simpa [J,U] using heq.symm
  obtain ⟨_,_,hVirial⟩ := transportedRing_virial_label_velocity χ hp hα n hφ hinj hpos hj ht ho
  have hgrad := transportedRingVelocity_greenSpatialD_eq χ hp hα n hq hsp ho hφc
    (fun y _ => hφ.differentiable one_ne_zero y) hpos hj ht hc hsep
  have hfirst (ν κ : ℝ) : (∫ Y, ∫ Z, J ν κ (Y,Z) ∂μ ∂μ) =
      (κ/2)*Ar+((2*ν-κ)/2)*Az := by
    refine (integral_congr_ae ?_).trans (hVirial ν κ)
    filter_upwards [hgrad] with Y hY
    change (∫ Z, greenSpatialD (φ Y) (φ Z) (U ν κ (φ Y)) ∂μ) =
      (φ Y).1*(κ*(φ Y).2*a (φ Y)-ν*(φ Y).1*b (φ Y))
    rw [hY.2 (U ν κ (φ Y))]
    change (φ Y).1*(-b (φ Y)*(ν*(φ Y).1)+a (φ Y)*(κ*(φ Y).2)) = _
    ring
  have hE : E = 2*Real.pi*(Ar+Az) := by
    unfold E
    rw [hGdil,hfirst 1 1]
    ring
  have hAr : 0 ≤ Ar := setIntegral_nonneg (measurableSet_Ioi.prod measurableSet_Ioi)
    (fun x hx => mul_nonneg (show 0 ≤ x.1 from hx.1.le) (sq_nonneg _))
  have hExact : 2*Real.pi*(∫ Y, ∫ Z, J 1 (-2) (Y,Z)+J 1 (-2) (Z,Y) ∂μ ∂μ) = 4*E-12*Real.pi*Ar := by
    rw [hsym,hfirst,hE]
    ring
  have hIneq : 4*Real.pi*(∫ Y, ∫ Z, J 1 (-2) (Y,Z) ∂μ ∂μ) ≤ 4*E := by
    have hh := hExact
    rw [hsym] at hh
    calc
      _ = 4*E-12*Real.pi*Ar := by rw [← hh]; ring
      _ ≤ _ := sub_le_self _ (by positivity)
  simpa [J,U] using And.intro (hswapint 1 (-2)) (And.intro hExact hIneq)

set_option maxHeartbeats 450000 in
/-- The linear variation and its upper bound for a classical Euler slice,
with the full velocity recovered from the transported odd vorticity. -/
theorem euler_ring_coulomb_linear {α b s : ℝ} (χ : RingCutoff) (hp : 0 < α)
    (hα : α < 1/3) (n : ℕ) {I : Set ℝ} {u₀ : Space → Space}
    {u : Space → ℝ → Space} {p : Space → ℝ → ℝ} {φ : Plane → ℝ → Plane}
    (he : ClassicalEulerOn α I u₀ u p) (hn : NoSwirlOn I u) (hf : IsMeridionalFlowOn I u φ)
    (hI : Icc 0 b ⊆ I) (hs : s ∈ Icc 0 b) {q : ℝ → ℝ → ℝ → ℝ}
    (hrep : ∀ t ∈ Icc 0 b, (u · t) = fun x => (4*Real.pi)⁻¹ • ∫ y, biotIntegrand (azimuthalVorticity (q t)) x y)
    (hq : ∀ t ∈ Icc 0 b, Continuous (azimuthalVorticity (q t)) ∧
      HasCompactSupport (azimuthalVorticity (q t)) ∧ ∀ r z, q t r (-z) = -q t r z)
    (ht : ∀ Y ∈ upperRing α χ n, q s (φ Y s).1 (φ Y s).2 =
      (φ Y s).1/Y.1*initialVorticity α χ Y.1 Y.2) :
    let μ := ringMeasure α χ n
    let E := ringGreenEnergy μ φ s
    let A := fun x : Plane => (x.1,-2*x.2)
    let W := transportedRingVelocity α χ (φ · s) (q s) n
    let Ar := ∫ x in Upper, x.1*(W (meridionalEmbedding x) 0)^2
    Integrable (fun YZ : Plane × Plane => greenSpatialD (φ YZ.1 s) (φ YZ.2 s) (A (φ YZ.1 s)) +
      greenSpatialD (φ YZ.2 s) (φ YZ.1 s) (A (φ YZ.2 s))) (μ.prod μ) ∧
    2*Real.pi*(∫ Y, ∫ Z, greenSpatialD (φ Y s) (φ Z s) (A (φ Y s)) +
      greenSpatialD (φ Z s) (φ Y s) (A (φ Z s)) ∂μ ∂μ) = 4*E-12*Real.pi*Ar ∧
    4*Real.pi*(∫ Y, ∫ Z, greenSpatialD (φ Y s) (φ Z s) (A (φ Y s)) ∂μ ∂μ) ≤ 4*E := by
  have hsub : Icc 0 s ⊆ Icc 0 b := Icc_subset_Icc_right hs.2
  have hplane (t : ℝ) (ht : t ∈ Icc 0 s) (r : ℝ) : u (meridionalEmbedding (r,0)) t 2 = 0 := by
    change (u · t) _ 2 = 0
    rw [hrep t (hsub ht)]
    obtain ⟨h₁,h₂,h₃⟩ := hq t (hsub ht)
    exact biotSavart_equatorial_zero h₁ h₂ h₃ r
  have hGeom := meridionalFlow_image he hn hf hs.1 (hsub.trans hI) hplane
  obtain ⟨c,hc,hsep⟩ := meridionalFlow_uniform_separation he hf hI
  obtain ⟨hq₁,hq₂,hq₃⟩ := hq s hs
  exact transportedRing_coulomb_linear (φ := (φ · s)) (q := q s) χ hp hα n (hf.2.1 s (hI hs)) hGeom.2.1
    (fun _ hY => hGeom.2.2.mapsTo ⟨hY.1,hY.2.1⟩)
    (fun Y _ => euler_meridional_volume he hn hf hI Y hs) ht hq₁ hq₂ hq₃ hc
    (fun Y _ Z _ => hsep s hs Y Z)

end
end EulerBlowup
