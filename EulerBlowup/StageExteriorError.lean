import EulerBlowup.ExteriorCoarseCut
import EulerBlowup.ExteriorVelocity
import EulerBlowup.FinerAngular

/-! The time-integrated exterior velocity remainder in Section 6, Step 5c. -/
namespace EulerBlowup
open Set MeasureTheory Filter Real
noncomputable section
local notation "Plane" => ℝ × ℝ
local notation "Upper" => SProd.sprod (Ioi (0:ℝ)) (Ioi (0:ℝ))

private theorem measurable_exteriorCutVelocity_on_slab {α b : ℝ} {I : Set ℝ}
    {u₀ : Space → Space} {u : Space → ℝ → Space} {p : Space → ℝ → ℝ}
    {φ : Plane → ℝ → Plane} {q : ℝ → ℝ → ℝ → ℝ}
    (he : ClassicalEulerOn α I u₀ u p) (hf : IsMeridionalFlowOn I u φ) (hI : Icc 0 b ⊆ I)
    (hrep : ∀ t ∈ Icc 0 b, (u · t) = fun x => (4*π)⁻¹ • ∫ y, biotIntegrand (azimuthalVorticity (q t)) x y)
    (hq : ∀ t ∈ Icc 0 b, Continuous (azimuthalVorticity (q t)) ∧ HasCompactSupport (azimuthalVorticity (q t)))
    {A : Set Plane} (hA : IsCompact A) {ρ : ℝ → ℝ} (hρ : ContinuousOn ρ (Icc 0 b)) :
    ∃ W : ℝ × Plane → Space, Measurable W ∧ ∀ t ∈ Icc 0 b, ∀ Y : Plane,
      W (t,Y) = reflectedCutVelocity (q t) (((φ · t) '' A) ∩ {x | ρ t ≤ meridionalRadius x})
        (meridionalEmbedding (φ Y t)) := by
  classical
  let K := Icc (0:ℝ) b
  let S : Set (Plane × ℝ) := univ ×ˢ K
  let Φ := S.piecewise (fun z : Plane × ℝ => φ z.1 z.2) (fun _ => (0:Plane))
  have hj := meridionalFlow_joint_continuous he hf hI
  have hΦ : Measurable Φ := hj.measurable_piecewise continuousOn_const (MeasurableSet.univ.prod measurableSet_Icc)
  have eqΦ (Y : Plane) {t : ℝ} (ht : t ∈ K) : Φ (Y,t) = φ Y t := by simp [Φ,show (Y,t) ∈ S from ⟨mem_univ _,ht⟩]
  let P : Set (Plane × ℝ) := A ×ˢ K
  let C := {z ∈ P | ρ z.2 ≤ meridionalRadius (φ z.1 z.2)}
  have hPS : P ⊆ S := prod_mono (subset_univ _) Subset.rfl
  have hC : IsClosed C := (hA.isClosed.prod isClosed_Icc).isClosed_le
    (hρ.comp continuous_snd.continuousOn (fun z hz => hz.2))
    (continuous_meridionalRadius.continuousOn.comp (hj.mono hPS) (mapsTo_univ _ _))
  let graph := (fun z : Plane × ℝ => (φ z.1 z.2,z.2)) '' C
  have hgraph : IsCompact graph := ((hA.prod isCompact_Icc).of_isClosed_subset hC (fun _ h => h.1)).image_of_continuousOn
    (((hj.mono hPS).mono (fun _ h => h.1)).prodMk continuous_snd.continuousOn)
  let src := fun x : Space => (cylindricalRadius x,|x 2|)
  have hsrc : Continuous src := cylindricalRadius_lipschitz.continuous.prodMk (PiLp.continuous_apply 2 _ (2:Fin 3)).abs
  let B : Set (Space × ℝ) := (fun z : Space × ℝ => (src z.1,z.2)) ⁻¹' graph
  have hB : MeasurableSet B := hgraph.measurableSet.preimage ((hsrc.comp continuous_fst).prodMk continuous_snd).measurable
  have memB (x : Space) (t : ℝ) (ht : t ∈ K) :
      (x,t) ∈ B ↔ x ∈ reflectedCylindricalRing (((φ · t) '' A) ∩ {z | ρ t ≤ meridionalRadius z}) := by
    constructor
    · rintro ⟨⟨Y,t'⟩,⟨⟨hY,_⟩,hcut⟩,eq⟩
      have et : t' = t := congrArg Prod.snd eq
      subst t'
      have e : φ Y t = src x := congrArg Prod.fst eq
      exact ⟨⟨Y,hY,e⟩, by change _ ≤ meridionalRadius (src x); rw [←e]; exact hcut⟩
    · rintro ⟨⟨Y,hY,e⟩,hcut⟩
      change φ Y t = src x at e
      change ρ t ≤ meridionalRadius (src x) at hcut
      exact ⟨(Y,t),⟨⟨hY,ht⟩, by change ρ t ≤ meridionalRadius (φ Y t); rwa [e]⟩,Prod.ext e rfl⟩
  let slab : Set (Space × ℝ) := univ ×ˢ K
  let Ω := fun z : Space × ℝ => velocityCurl (u · z.2) z.1
  have hD := he.joint_continuity.2.mono (prod_mono (subset_refl univ) hI)
  have hΩ : ContinuousOn Ω slab := by
    apply (PiLp.continuous_toLp 2 _).comp_continuousOn
    apply continuousOn_pi.mpr
    intro i
    apply ContinuousOn.sub
    · exact (PiLp.continuous_apply 2 _ (i+2)).comp_continuousOn (hD.clm_apply continuousOn_const)
    · exact (PiLp.continuous_apply 2 _ (i+1)).comp_continuousOn (hD.clm_apply continuousOn_const)
  let Ω' := slab.piecewise Ω (fun _ => (0:Space))
  have hΩ' : Measurable Ω' := hΩ.measurable_piecewise continuousOn_const (MeasurableSet.univ.prod measurableSet_Icc)
  have eqΩ (x : Space) {t : ℝ} (ht : t ∈ K) : Ω' (x,t) = azimuthalVorticity (q t) x := by
    have hreg := (he.space_regular t (hI ht)).1.1
    have h := hrep t ht
    rw [h] at hreg
    rw [show Ω' (x,t) = Ω (x,t) from by simp [Ω',show (x,t) ∈ slab from ⟨mem_univ _,ht⟩]]
    change velocityCurl (u · t) x = _
    rw [h,velocityCurl_biotSavart_azimuthal (hq t ht).1 (hq t ht).2 hreg]
  let X := fun z : ℝ × Plane => meridionalEmbedding (Φ (z.2,z.1))
  have hX : Measurable X := meridionalEmbedding.continuous.measurable.comp (hΦ.comp (measurable_snd.prodMk measurable_fst))
  let a := fun z : (ℝ × Plane) × Space => (z.2,z.1.1)
  let d := fun z : (ℝ × Plane) × Space => X z.1-z.2
  have ha : Measurable a := measurable_snd.prodMk measurable_fst.fst
  have hd : Measurable d := (hX.comp measurable_fst).sub measurable_snd
  let H := fun z : (ℝ × Plane) × Space => (a ⁻¹' B).indicator
    (fun z => (‖d z‖^3)⁻¹ • cartesianCross (Ω' (a z)) (d z)) z
  have hH : Measurable H := ((hd.norm.pow_const 3).inv.smul (continuous_cartesianCross.measurable.comp
    ((hΩ'.comp ha).prodMk hd))).indicator (hB.preimage ha)
  refine ⟨fun z => (4*π)⁻¹ • ∫ x, H (z,x),measurable_const.smul hH.stronglyMeasurable.integral_prod_right'.measurable,?_⟩
  intro t ht Y
  let Bₜ := reflectedCylindricalRing (((φ · t) '' A) ∩ {x | ρ t ≤ meridionalRadius x})
  have hm : MeasurableSet Bₜ := (isCompact_reflectedCylindricalRing
    ((hA.image (hf.2.1 t (hI ht)).continuous).inter_right
      (isClosed_le continuous_const continuous_meridionalRadius))).measurableSet
  unfold reflectedCutVelocity
  rw [← integral_indicator hm]
  dsimp only
  apply congrArg (fun w : Space => (4*π)⁻¹ • w)
  apply integral_congr_ae (ae_of_all _ ?_)
  intro x
  by_cases hx : x ∈ Bₜ
  · have hx' : ((t,Y),x) ∈ a ⁻¹' B := (memB x t ht).2 hx
    simp only [H,indicator_of_mem hx',indicator_of_mem hx,d,X,eqΦ _ ht,a,eqΩ _ ht,biotIntegrand]
  · have hx' : ((t,Y),x) ∉ a ⁻¹' B := fun h => hx ((memB x t ht).1 h)
    simp only [H,indicator_of_notMem hx',indicator_of_notMem hx]

/-- The normalized angular contribution of the true exterior velocity minus its
linearization at the origin. The source set is recomputed at every time and
includes the cutting sphere. The observation bound is needed only on the
transported observing ring. -/
theorem euler_stage_exterior_error_angular {α b s : ℝ} (χ : RingCutoff) (hp : 0<α) (hα : α<1/3)
    (n : ℕ) {I : Set ℝ} {u₀ : Space → Space} {u : Space → ℝ → Space} {p : Space → ℝ → ℝ}
    {φ : Plane → ℝ → Plane} {q : ℝ → ℝ → ℝ → ℝ}
    (he : ClassicalEulerOn α I u₀ u p) (hn : NoSwirlOn I u) (hf : IsMeridionalFlowOn I u φ)
    (hI : Icc 0 b ⊆ I) (hs : s ∈ Icc 0 b)
    (hrep : ∀ t ∈ Icc 0 b, (u · t) = fun x => (4*π)⁻¹ • ∫ y, biotIntegrand (azimuthalVorticity (q t)) x y)
    (hq : ∀ t ∈ Icc 0 b, Continuous (azimuthalVorticity (q t)) ∧ HasCompactSupport (azimuthalVorticity (q t)) ∧
      ∀ r z, q t r (-z) = -q t r z)
    (ht : ∀ t ∈ Icc 0 b, ∀ Y ∈ Upper,
      q t (φ Y t).1 (φ Y t).2 = (φ Y t).1/Y.1*initialVorticity α χ Y.1 Y.2)
    (ρ : ℝ → ℝ) (hρ : ContinuousOn ρ (Icc 0 b)) (hρpos : ∀ t ∈ Icc 0 b, 0 < ρ t)
    (hobs : ∀ t ∈ Icc 0 b, ∀ Y ∈ upperRing α χ (n+1),
      meridionalRadius (φ Y t) ≤ 2*ρ t/(4000*sqrt (lambda α*((2:ℝ)^(n+2)-1))))
    (hclock : -log (ringClock (labelStrain (ringMeasure α χ) φ) (n+1) s) ≤ lambda α*((2:ℝ)^(n+2)-1)) :
    let μ := ringMeasure α χ (n+1)
    let B := fun t => coarseExteriorImage α χ (φ · t) n (ρ t)
    let a := coarseHalfStrain α χ φ (n+1) (fun t => {Y | ρ t ≤ meridionalRadius (φ Y t)})
    let V := fun t Y => reflectedCutVelocity (q t) (B t) (meridionalEmbedding (φ Y t)) -
      exteriorLinear (2*a t) (meridionalEmbedding (φ Y t))
    let flux := fun t Y => angularMultiplier ((φ Y t).1/(φ Y t).2) *
      (((φ Y t).2*V t Y 0-(φ Y t).1*V t Y 2)/(φ Y t).2^2)
    let F := fun t => (∫ Y, flux t Y ∂μ)/μ.real univ
    (∀ t ∈ Icc 0 b, Integrable (flux t) μ) ∧
      IntervalIntegrable F volume 0 s ∧ (∫ t in (0:ℝ)..s, |F t|) < 0.001 := by
  classical
  let K := Icc (0:ℝ) b
  let μ := ringMeasure α χ (n+1)
  letI := ringMeasure_isFiniteMeasure α χ (n+1) hp hα
  let D := fun t => {Y | ρ t ≤ meridionalRadius (φ Y t)}
  let B := fun t => coarseExteriorImage α χ (φ · t) n (ρ t)
  let a := coarseHalfStrain α χ φ (n+1) D
  let L := lambda α*((2:ℝ)^(n+2)-1)
  let C := 4000*sqrt L
  let V := fun t Y => reflectedCutVelocity (q t) (B t) (meridionalEmbedding (φ Y t)) -
    exteriorLinear (2*a t) (meridionalEmbedding (φ Y t))
  let flux := fun (x : Plane) (v : Space) =>
    angularMultiplier (x.1/x.2)*((x.2*v 0-x.1*v 2)/x.2^2)
  let F := fun t => (∫ Y, flux (φ Y t) (V t Y) ∂μ)/μ.real univ
  have hsub : Icc 0 s ⊆ K := Icc_subset_Icc_right hs.2
  have hplane (t) (ht' : t∈K) (r : ℝ) : u (meridionalEmbedding (r,0)) t 2 = 0 := by
    change (u · t) _ 2 = 0
    rw [hrep t ht']
    exact biotSavart_equatorial_zero (hq t ht').1 (hq t ht').2.1 (hq t ht').2.2 r
  have geom (t) (ht' : t∈K) := meridionalFlow_image he hn hf ht'.1 ((Icc_subset_Icc_right ht'.2).trans hI)
    (fun t' h => hplane t' (Icc_subset_Icc_right ht'.2 h))
  have hpos (t) (ht' : t∈K) (Y : Plane) (hY : Y∈Upper) : 0<(φ Y t).1 ∧ 0<(φ Y t).2 :=
    (geom t ht').2.2.mapsTo hY
  let S := K ×ˢ (univ : Set Plane)
  have hS : IsClosed S := isClosed_Icc.prod isClosed_univ
  have hc : ContinuousOn (fun z : ℝ × Plane => φ z.2 z.1) S :=
    (meridionalFlow_joint_continuous he hf hI).comp (continuous_snd.prodMk continuous_fst).continuousOn
      (fun z hz => ⟨mem_univ _, hz.1⟩)
  have hD : MeasurableSet {z : ℝ × Plane | z.2 ∈ D z.1 ∧ z.1 ∈ K} := by
    simpa [S,D,and_comm] using (hS.isClosed_le (hρ.comp continuous_fst.continuousOn (fun z hz => hz.1))
      (continuous_meridionalRadius.continuousOn.comp hc (mapsTo_univ _ _))).measurableSet
  have ha := integral_coarseHalfStrain_le χ hp hα φ (n+1) he hf hI D hD
    (fun Y hy hz t ht' => (hpos t ht' Y ⟨hy,hz⟩).2) hs
  have hm : 0 < μ.real univ := lt_of_lt_of_le
    (by positivity [initialR_pos α hp hα (n+1),initialZ_pos α (n+1)] : 0 < initialR α (n+1)^(1+α)*initialZ α (n+1)/16)
    (ringMeasure_mass_lower α χ (n+1) hp hα)
  have hl := lambda_pos α hp hα
  have hL : 1 ≤ L := by
    have hβ : beta α ≤ 1 := by unfold beta; linarith
    have hll : 76800 ≤ lambda α := (beta_mul_lambda_ge α hp hα).trans (mul_le_of_le_one_left hl.le hβ)
    have hpow : (2:ℝ) ≤ 2^(n+2) := by
      rw [show n+2 = n+1+1 from rfl,pow_succ]
      have hp' : (1:ℝ) ≤ 2^(n+1) := one_le_pow₀ (by norm_num)
      linarith
    exact (by norm_num : (1:ℝ)≤76800).trans (hll.trans (le_mul_of_one_le_right hl.le (by linarith)))
  have hC : 24 ≤ C := by
    have hr : 1 ≤ sqrt L := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hL
    dsimp [C]
    linarith
  have hsq : C^2 = 16000000*L := by dsimp only [C];rw [mul_pow,Real.sq_sqrt (by linarith : 0≤L)];norm_num
  let A := ⋃ l ∈ Finset.range (n+1), upperRing α χ l
  have hA : IsCompact A := (Finset.range (n+1)).isCompact_biUnion fun l _ => isCompact_upperRing χ l hp hα
  obtain ⟨W,hW,heW⟩ := measurable_exteriorCutVelocity_on_slab he hf hI hrep
    (fun t ht' => ⟨(hq t ht').1,(hq t ht').2.1⟩) hA hρ
  have eqW (t) (ht' : t∈K) (Y) :
      W (t,Y) = reflectedCutVelocity (q t) (B t) (meridionalEmbedding (φ Y t)) := by
    rw [heW t ht' Y]
    dsimp only [B,A]
    rw [coarseExteriorImage_eq_inter]
    simp only [image_iUnion]
  let Φ := S.piecewise (fun z : ℝ × Plane => φ z.2 z.1) (fun _ => 0)
  have hΦ : Measurable Φ := hc.measurable_piecewise continuousOn_const hS.measurableSet
  have eqΦ (t) (ht' : t∈K) (Y : Plane) : Φ (t,Y) = φ Y t := by
    simp [Φ,show (t,Y)∈S from ⟨ht',mem_univ _⟩]
  have measurable_flux {X : Type} [MeasurableSpace X] {r : X → Plane} {v : X → Space}
      (hr : Measurable r) (hv : Measurable v) :
      Measurable (fun Y => flux (r Y) (v Y)) := by
    have coord (i : Fin 3) : Measurable fun Y => v Y i :=
      (PiLp.continuous_apply 2 _ i).measurable.comp hv
    exact (angularMultiplier_continuous.measurable.comp (hr.fst.div hr.snd)).mul
      (((hr.snd.mul (coord 0)).sub (hr.fst.mul (coord 2))).div (hr.snd.pow_const 2))
  have hai := (intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mp ha.1
  let a' := hai.aestronglyMeasurable.mk a
  have ha' : Measurable a' := hai.aestronglyMeasurable.measurable_mk
  let T := fun z : ℝ × Plane => W z - meridionalEmbedding (a' z.1*(Φ z).1,-2*a' z.1*(Φ z).2)
  have hT : Measurable T := hW.sub (meridionalEmbedding.continuous.measurable.comp
    (((ha'.comp measurable_fst).mul hΦ.fst).prodMk ((ha'.comp measurable_fst).const_mul (-2) |>.mul hΦ.snd)))
  let G := fun z : ℝ × Plane => flux (Φ z) (T z)
  have hG : Measurable G := measurable_flux hΦ hT
  have hFmeas : AEStronglyMeasurable F (volume.restrict (Icc 0 s)) := by
    apply (hG.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable.div_const (μ.real univ) |>.aestronglyMeasurable.congr
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := (0:ℝ)) (b := s)),
      hai.aestronglyMeasurable.ae_eq_mk] with t ht' et
    change a t = a' t at et
    have each (Y : Plane) : G (t,Y) = flux (φ Y t) (V t Y) := by
      dsimp only [G,T,V]
      rw [eqW t (hsub ht'),eqΦ t (hsub ht'),←et,exteriorLinear_meridional]
      rw [show (2*a t)/2 = a t by ring,show -2*a t = -(2*a t) by ring]
    simp only [F,each]
  let k := 10400/C^2
  have hbound (t) (ht' : t∈K) : Integrable (fun Y => flux (φ Y t) (V t Y)) μ ∧ |F t| ≤ k*a t := by
    have hφ := (hf.2.1 t (hI ht')).differentiable one_ne_zero
    have hB := coarseExteriorImage_isCompact χ hp hα hφ.continuous n (ρ t)
    have src (y : Plane) (hy : y∈B t) : ρ t≤meridionalRadius y ∧ y∈Upper ∧ 0 ≤ -q t y.1 y.2 := by
      change y∈coarseExteriorImage α χ (φ · t) n (ρ t) at hy
      rw [coarseExteriorImage_eq_inter] at hy
      obtain ⟨l,hl'⟩ := mem_iUnion.mp hy.1
      obtain ⟨_,Y,hY,rfl⟩ := mem_iUnion.mp hl'
      have hY' : Y∈Upper := ⟨hY.1,hY.2.1⟩
      refine ⟨hy.2,hpos t ht' Y hY',?_⟩
      rw [ht t ht' Y hY',←mul_neg,←ringSourceDensity_eq_neg_initialVorticity hp hα hY]
      exact mul_nonneg (div_nonneg (hpos t ht' Y hY').1.le hY.1.le) (ringSourceDensity_nonneg hY)
    have hstr : -exteriorStrain (q t) (B t) = 2*a t := by
      exact coarseExterior_strain_eq χ hp hα n hφ (geom t ht').2.1
        (fun _ _ Y hY => hpos t ht' Y ⟨hY.1,hY.2.1⟩)
        (fun _ _ Y _ => euler_meridional_volume he hn hf hI Y ht')
        (fun _ _ Y hY => ht t ht' Y ⟨hY.1,hY.2.1⟩) (hq t ht').1 (hρpos t ht')
    obtain ⟨_,_,_,H⟩ := exterior_reflectedCut_remainders hB (fun y hy => (src y hy).2.1) (hq t ht').1
      (hq t ht').2.1 (hq t ht').2.2 (fun y hy => (src y hy).2.2) (hρpos t ht') (fun y hy => (src y hy).1) hC
    have H' : ∀ᵐ Y ∂μ, ‖flux (φ Y t) (V t Y)‖ ≤ k*a t := by
      filter_upwards [ringMeasure_ae_mem_upperRing α χ (n+1)] with Y hY
      let x := φ Y t
      have hz : 0 < x.2 := (hpos t ht' Y ⟨hY.1,hY.2.1⟩).2
      have hr : 0 < meridionalRadius x := meridionalRadius_pos (fun h => hz.ne' (by simp [h]))
      have hv := (H (meridionalEmbedding x) ((exterior_embedding_norm x).trans_le (hobs t ht' Y hY))).1
      change ‖reflectedCutVelocity (q t) (B t) (meridionalEmbedding x) -
        exteriorLinear (-exteriorStrain (q t) (B t)) (meridionalEmbedding x)‖ ≤ _ at hv
      rw [hstr,exterior_embedding_norm] at hv
      rw [Real.norm_eq_abs]
      calc
        _ ≤ 13*‖V t Y‖*(meridionalRadius x)⁻¹ := angular_velocity_bound x hz _
        _ ≤ 13*((400/C^2)*meridionalRadius x*(2*a t))*(meridionalRadius x)⁻¹ := by gcongr
        _ = k*a t := by dsimp [k]; field_simp; ring
    have hconst : Integrable (fun _ => k*a t) μ := integrable_const _
    have hmeasV : Measurable (V t) := by
      have hvel : Measurable (fun Y => reflectedCutVelocity (q t) (B t) (meridionalEmbedding (φ Y t))) := by
        simp_rw [←eqW t ht']
        exact hW.comp (measurable_const.prodMk measurable_id)
      exact hvel.sub ((exteriorLinear (2*a t)).continuous.measurable.comp
        (meridionalEmbedding.continuous.measurable.comp hφ.continuous.measurable))
    refine ⟨hconst.mono' (measurable_flux hφ.continuous.measurable hmeasV).aestronglyMeasurable H',?_⟩
    have hnorm := norm_integral_le_of_norm_le hconst H'
    rw [Real.norm_eq_abs,integral_const,smul_eq_mul,mul_comm (μ.real univ)] at hnorm
    change |(∫ Y, flux (φ Y t) (V t Y) ∂μ)/μ.real univ| ≤ _
    rw [abs_div,abs_of_pos hm]
    exact (div_le_div_of_nonneg_right hnorm hm.le).trans_eq (mul_div_cancel_right₀ (k*a t) hm.ne')
  have hi : IntervalIntegrable F volume 0 s := by
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mpr
    apply (hai.const_mul k).mono' hFmeas ?_
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := (0:ℝ)) (b := s))] with t ht'
    exact (Real.norm_eq_abs _).trans_le (hbound t (hsub ht')).2
  refine ⟨fun t ht' => (hbound t ht').1,hi,?_⟩
  calc
    _ ≤ ∫ t in (0:ℝ)..s, k*a t :=
      intervalIntegral.integral_mono_on hs.1 hi.abs (ha.1.const_mul k) (fun t ht' => (hbound t (hsub ht')).2)
    _ ≤ k*L := by
      rw [intervalIntegral.integral_const_mul]
      exact mul_le_mul_of_nonneg_left (ha.2.trans hclock) (by dsimp [k]; positivity)
    _ < 0.001 := by
      dsimp only [k]
      rw [hsq]
      have hL₀ : 0 < L := by linarith
      field_simp
      linarith

end
end EulerBlowup
