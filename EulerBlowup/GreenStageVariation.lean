import EulerBlowup.GreenFieldVariation
import EulerBlowup.GreenExteriorApplication

/-! Decomposition of the signed first variation into the three coarser
terms and the actual finer velocity at every observing label. -/
namespace EulerBlowup
open Set MeasureTheory MeasureTheory.Measure Real
noncomputable section
local notation "Plane" => ℝ × ℝ
local notation "Upper" => SProd.sprod (Ioi (0:ℝ)) (Ioi (0:ℝ))

theorem reflectedCutVelocity_bounded {q : ℝ → ℝ → ℝ} (hc : Continuous (azimuthalVorticity q))
    (hs : HasCompactSupport (azimuthalVorticity q)) {B C : Set Plane}
    (hB : MeasurableSet B) (hC : IsCompact C) (hsub : B ⊆ C) :
    ∃ M : ℝ, ∀ x, ‖reflectedCutVelocity q B x‖≤M := by
  let S := reflectedCylindricalRing B
  have hfin : volume S ≠ ⊤ := ne_of_lt ((measure_mono (s:=S) (t:=reflectedCylindricalRing C)
    (fun _ h => hsub h)).trans_lt (isCompact_reflectedCylindricalRing hC).measure_lt_top)
  have hm : MeasurableSet S := hB.preimage (cylindricalRadius_lipschitz.continuous.measurable.prodMk
    ((PiLp.continuous_apply 2 _ (2:Fin 3)).abs.measurable))
  obtain ⟨M,hM⟩ := hs.exists_bound_of_continuous hc
  let a := 1+volume.real S
  have ha : 1≤a := le_add_of_nonneg_right measureReal_nonneg
  have hvol : volume.real S ≤ 2*a^3 := by
    have h := pow_le_pow_right₀ ha (show 1≤3 by norm_num)
    rw [pow_one] at h
    have h' : volume.real S≤a := by dsimp [a];linarith
    have ha₀ := zero_le_one.trans ha
    linarith only [h,h',pow_nonneg ha₀ 3]
  exact ⟨M*a,fun x => biotSavart_restrict_volume hc hs hm hfin ((norm_nonneg _).trans (hM 0)) (fun y _ => hM y) (zero_lt_one.trans_le ha) hvol x⟩

/-- Variation with a meridional velocity expressed in its observing labels. -/
def ringGreenVariation (μ : Measure Plane) (φ V : Plane → Plane) : ℝ :=
  2*π*(∫ Y, ∫ Z, greenSpatialD (φ Y) (φ Z) (V Y)+greenSpatialD (φ Z) (φ Y) (V Z) ∂μ ∂μ)

/-- Four terms in the actual energy derivative. The contribution of the same
ring has already canceled before any estimate is used. -/
theorem euler_green_stage_variation {α b s : ℝ} (χ : RingCutoff) (hp : 0<α) (hα : α<1/3)
    (n : ℕ) {I : Set ℝ} {u₀ : Space → Space} {u : Space → ℝ → Space} {p : Space → ℝ → ℝ}
    {φ : Plane → ℝ → Plane} {q : ℝ → ℝ → ℝ}
    (he : ClassicalEulerOn α I u₀ u p) (hn : NoSwirlOn I u) (hf : IsMeridionalFlowOn I u φ)
    (hI : Icc 0 b ⊆ I) (hs : s ∈ Ioo 0 b)
    (hplane : ∀ t∈Icc 0 b, ∀ r : ℝ, u (meridionalEmbedding (r,0)) t 2=0)
    (hrep : (u · s) = fun x => (4*π)⁻¹ • ∫ y, biotIntegrand (azimuthalVorticity q) x y)
    (hc : Continuous (azimuthalVorticity q)) (hsp : HasCompactSupport (azimuthalVorticity q))
    (ho : ∀ r z, q r (-z) = -q r z)
    (ht : ∀ Y∈Upper, q (φ Y s).1 (φ Y s).2=(φ Y s).1/Y.1*initialVorticity α χ Y.1 Y.2) (ρ a : ℝ) :
    let μ := ringMeasure α χ (n+1)
    let Φ := (φ · s)
    let X := fun Y => meridionalEmbedding (Φ Y)
    let outV := reflectedCutVelocity q (coarseExteriorImage α χ Φ n ρ)
    let inV := reflectedCutVelocity q (coarseInteriorImage α χ Φ n ρ)
    let W := fun Y => transportedRingVelocity α χ Φ q (n+1) (X Y)
    let v := fun Y => ∑' i, transportedRingVelocity α χ Φ q (n+1+1+i) (X Y)
    let f := fun Y => (Φ Y).1*(-W Y 2*v Y 0+W Y 0*v Y 2)
    Integrable f μ ∧ HasDerivAt (ringGreenEnergy μ φ)
      (ringGreenVariation μ Φ (fun Y => (a*(Φ Y).1,-2*a*(Φ Y).2))+
       ringGreenVariation μ Φ (fun Y => meridionalProjection (outV (X Y)-exteriorLinear (2*a) (X Y)))+
       ringGreenVariation μ Φ (fun Y => meridionalProjection (inV (X Y)))+4*π*(∫ Y, f Y ∂μ)) s := by
  let Φ := (φ · s)
  let A := upperRing α χ (n+1)
  let X := fun Y => meridionalEmbedding (Φ Y)
  let μ := ringMeasure α χ (n+1)
  let W := fun Y => transportedRingVelocity α χ Φ q (n+1) (X Y)
  let v := fun Y => ∑' i, transportedRingVelocity α χ Φ q (n+1+1+i) (X Y)
  let B := coarseExteriorImage α χ Φ n ρ
  let Bi := coarseInteriorImage α χ Φ n ρ
  let lin := fun Y => (a*(Φ Y).1,-2*a*(Φ Y).2)
  let outV := fun Y => meridionalProjection (reflectedCutVelocity q B (X Y)-exteriorLinear (2*a) (X Y))
  let inV := fun Y => meridionalProjection (reflectedCutVelocity q Bi (X Y))
  let f := fun (V : Plane → Plane) Y => (Φ Y).1*(-W Y 2*(V Y).1+W Y 0*(V Y).2)
  let fine := fun Y => meridionalProjection (v Y)
  let total := fun Y => meridionalProjection (u (X Y) s-W Y)
  have hk := Ioo_subset_Icc_self hs
  have hd := (hf.2.1 s (hI hk)).differentiable one_ne_zero
  have hΦ : Continuous Φ := hd.continuous
  have hX : Continuous X := meridionalEmbedding.continuous.comp hΦ
  have geom := meridionalFlow_image he hn hf hk.1 ((Icc_subset_Icc_right hk.2).trans hI)
    (fun t h => hplane t (Icc_subset_Icc_right hk.2 h))
  have hpos (Y) (hY : Y∈A) := geom.2.2.mapsTo ⟨hY.1,hY.2.1⟩
  have hj Y := euler_meridional_volume he hn hf hI Y hk
  obtain ⟨c,hc₀,hsep⟩ := meridionalFlow_uniform_separation he hf hI
  have var (V) (hm : Measurable V) {M : ℝ} (hb : ∀ Y∈A, ‖V Y‖≤M) :
      Integrable (f V) μ ∧ ringGreenVariation μ Φ V=4*π*(∫ Y, f V Y ∂μ) :=
    (ring_green_field_variation χ hp hα (n+1) hc hsp ho hΦ (fun y _ => hd y) hpos
      (fun y _ => hj y) (fun y hy => ht y ⟨hy.1,hy.2.1⟩) hc₀ (fun y _ z _ => hsep s hk y z) V hm hb).2
  have hl : Continuous lin := (continuous_const.mul hΦ.fst).prodMk (continuous_const.mul hΦ.snd)
  have hK := isCompact_upperRing χ (n+1) hp hα
  obtain ⟨Ml,hMl⟩ := hK.exists_bound_of_continuousOn hl.continuousOn
  have hl' := var lin hl.measurable hMl
  have hB := coarseExteriorImage_isCompact χ hp hα hΦ n ρ
  have hBi := coarseInteriorImage_measurable χ hp hα hΦ n ρ
  let A' := ⋃ l∈Finset.range (n+1), Φ '' upperRing α χ l
  have hcA : IsCompact A' := (Finset.range (n+1)).isCompact_biUnion (fun l _ => (isCompact_upperRing χ l hp hα).image hΦ)
  obtain ⟨Mo,hMo⟩ := reflectedCutVelocity_bounded hc hsp hB.measurableSet hB Subset.rfl
  obtain ⟨Mi,hMi⟩ := reflectedCutVelocity_bounded (B:=Bi) hc hsp hBi hcA (fun y hy => hy.2)
  have proj (x : Space) : ‖meridionalProjection x‖≤‖x‖ := by
    rw [Prod.norm_def]; exact max_le (PiLp.norm_apply_le _ _) (PiLp.norm_apply_le _ _)
  have hin := var inV (meridionalProjection.continuous.measurable.comp ((measurable_reflectedCutVelocity hc Bi).comp hX.measurable))
    (fun Y _ => (proj _).trans (hMi (X Y)))
  have lcont := (exteriorLinear (2*a)).continuous.comp hX
  obtain ⟨M₁,hM₁⟩ := hK.exists_bound_of_continuousOn lcont.continuousOn
  have hout := var outV (meridionalProjection.continuous.measurable.comp
    (((measurable_reflectedCutVelocity hc B).comp hX.measurable).sub lcont.measurable))
    (fun Y hY => (proj _).trans ((norm_sub_le ..).trans (add_le_add (hMo (X Y)) (hM₁ Y hY))))
  have ht' := euler_ringGreenEnergy_hasDerivAt_without_self χ hp hα (n+1) he hn hf hI hs hplane hc hsp ho
    (fun y hy => ht y ⟨hy.1,hy.2.1⟩)
  change Integrable (f total) μ ∧ HasDerivAt (ringGreenEnergy μ φ) (4*π*(∫ Y, f total Y ∂μ)) s at ht'
  have hsplit (Y) : f total Y = f lin Y + f outV Y + f inV Y + f fine Y := by
    have h := transported_velocity_moving_split χ hp hα n hΦ geom.2.1 geom.2.2.surjOn hc hsp ho ht (X Y) ρ
    rw [←congrFun hrep (X Y)] at h
    have hh : total Y=lin Y+outV Y+inV Y+fine Y := by
      have hlp : meridionalProjection (exteriorLinear (2*a) (X Y)) = lin Y := by
        rw [show X Y=meridionalEmbedding (Φ Y) from rfl,exteriorLinear_meridional,meridionalEmbedding_coords]
        change ((2*a/2)*(Φ Y).1,-(2*a)*(Φ Y).2) = lin Y
        dsimp [lin];congr 1 <;> ring
      dsimp only [total,outV,inV,fine]
      rw [h,←hlp,map_sub]
      change meridionalProjection (W Y+v Y+reflectedCutVelocity q B (X Y)+reflectedCutVelocity q Bi (X Y))-meridionalProjection (W Y)=_
      simp only [map_add,map_sub]
      abel
    dsimp only [f]
    rw [hh]; simp only [Prod.fst_add,Prod.snd_add];ring
  have hiFine : Integrable (f fine) μ := by
    apply (((ht'.1.sub hl'.1).sub hout.1).sub hin.1).congr
    exact Filter.Eventually.of_forall (fun Y => by simp only [Pi.sub_apply];rw [hsplit];ring)
  change Integrable (f fine) μ ∧ HasDerivAt (ringGreenEnergy μ φ) (_+_+_+4*π*(∫ Y, f fine Y ∂μ)) s
  refine ⟨hiFine,ht'.2.congr_deriv ?_⟩
  have hsum := integral_add ((hl'.1.add hout.1).add hin.1) hiFine
  have hcoarse := integral_add (hl'.1.add hout.1) hin.1
  simp only [Pi.add_apply] at hsum hcoarse
  rw [hl'.2,hout.2,hin.2,integral_congr_ae (Filter.Eventually.of_forall hsplit),hsum,hcoarse,
    integral_add hl'.1 hout.1]
  ring
end
end EulerBlowup
