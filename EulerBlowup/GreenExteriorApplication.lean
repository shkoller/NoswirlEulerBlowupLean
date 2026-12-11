import EulerBlowup.ExteriorVelocity
import EulerBlowup.ExteriorCoarseCut
import EulerBlowup.GreenInteriorApplication

/-! Substitution of the actual exterior velocity in the two-endpoint
differential of G, with its strain evaluated on the current source set. -/
namespace EulerBlowup
open Set Real MeasureTheory MeasureTheory.Measure
noncomputable section
local notation "Plane" => ℝ × ℝ
local notation "Upper" => SProd.sprod (Ioi (0:ℝ)) (Ioi (0:ℝ))

theorem exterior_green_pair {ρ C : ℝ} {q : ℝ → ℝ → ℝ} {B : Set Plane}
    (hB : IsCompact B) (hU : B⊆Upper) (hq : Continuous (azimuthalVorticity q))
    (hsp : HasCompactSupport (azimuthalVorticity q)) (ho : ∀ r z, q r (-z) = -q r z)
    (hsign : ∀ y∈B, 0 ≤ -q y.1 y.2) (hρ : 0<ρ) (hrad : ∀ y∈B, ρ ≤ meridionalRadius y)
    (hC : 24≤C) {x y : Plane} (hx : 0<x.1 ∧ 0<x.2) (hy : 0<y.1 ∧ 0<y.2) (hne : x≠y)
    (hbx : meridionalRadius x≤2*ρ/C) (hby : meridionalRadius y≤2*ρ/C) :
    let m := -exteriorStrain q B
    let V := fun a : Plane => meridionalProjection
      (reflectedCutVelocity q B (meridionalEmbedding a)-exteriorLinear m (meridionalEmbedding a))
    |greenSpatialD x y (V x)+greenSpatialD y x (V y)| ≤
      11*(8100/C^2)*m*meridionalGreen x y := by
  let m := -exteriorStrain q B
  let Z := fun x => reflectedCutVelocity q B x-exteriorLinear m x
  let V := fun a : Plane => meridionalProjection (Z (meridionalEmbedding a))
  let L := (8100/C^2)*m
  obtain ⟨_,_,hm,H⟩ := exterior_reflectedCut_remainders hB hU hq hsp ho hsign hρ hrad hC
  change 0≤m at hm
  have hL : 0≤L := by dsimp [L];positivity
  have hC₀ : 0<C := by linarith
  have hbig : 2*ρ/C≤3*ρ/C := by gcongr; linarith
  have hcomp (a : Plane) (ha : 0<a.1 ∧ 0<a.2) (hb : meridionalRadius a≤2*ρ/C) :
      |(V a).1|≤L*a.1 ∧ |(V a).2|≤L*a.2 := by
    obtain ⟨_,_,h₁,h₂⟩ := H (meridionalEmbedding a) (by rwa [exterior_embedding_norm])
    change |Z (meridionalEmbedding a) 0| ≤ _ ∧ |Z (meridionalEmbedding a) 2| ≤ _
    have hr : meridionalEmbedding a 0 = a.1 := by rw [meridionalEmbedding_coords];rfl
    have hz : meridionalEmbedding a 2 = a.2 := by rw [meridionalEmbedding_coords];rfl
    rw [hr,abs_of_pos ha.1] at h₁
    rw [hz,abs_of_pos ha.2] at h₂
    exact ⟨by simpa only [V,Z,L,m,mul_right_comm] using h₁,
      by simpa only [V,Z,L,m,mul_right_comm] using h₂⟩
  have hdist := exterior_reflectedCut_error_lipschitz hB hU hq hsp ho hsign hρ hrad hC
    (x:=meridionalEmbedding x) (y:=meridionalEmbedding y)
    (by rw [exterior_embedding_norm];exact hbx.trans hbig) (by rw [exterior_embedding_norm];exact hby.trans hbig)
  have hh := meridionalProjection_length_le (Z (meridionalEmbedding x)-Z (meridionalEmbedding y))
  change ‖Z (meridionalEmbedding x)-Z (meridionalEmbedding y)‖ ≤ (5940/C^2)*m*‖meridionalEmbedding x-meridionalEmbedding y‖ at hdist
  rw [←map_sub,exterior_embedding_norm] at hdist
  rw [map_sub] at hh
  have HD : meridionalRadius (V x-V y) ≤ L*meridionalRadius (x-y) := by
    apply (hh.trans hdist).trans
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by norm_num) (sq_nonneg C)) hm) (norm_nonneg _)
  have H' := green_pair_lipschitz_meridional hL hx hy hne
    ⟨(hcomp x hx hbx).1,(hcomp x hx hbx).2,(hcomp y hy hby).1,(hcomp y hy hby).2⟩ HD
  exact H'.trans_eq (by dsimp [L,m];ring)

/-- The exterior Green variation for the moving source set. The coefficient
is the current exterior half-strain, even at labels on the cutting sphere. -/
theorem coarseExterior_green_integral {α ρ C c s : ℝ} (χ : RingCutoff) (hp : 0<α)
    (hα : α<1/3) (n : ℕ) {φ : Plane → ℝ → Plane} {q : ℝ → ℝ → ℝ}
    (hd : Differentiable ℝ (φ · s)) (hi : Function.Injective (φ · s))
    (hpos : ∀ l≤n+1, ∀ Y∈upperRing α χ l, 0<(φ Y s).1 ∧ 0<(φ Y s).2)
    (hj : ∀ l≤n, ∀ Y∈upperRing α χ l, (φ Y s).1*LinearMap.det (fderiv ℝ (φ · s) Y).toLinearMap=Y.1)
    (ht : ∀ l≤n, ∀ Y∈upperRing α χ l, q (φ Y s).1 (φ Y s).2 = (φ Y s).1/Y.1*initialVorticity α χ Y.1 Y.2)
    (hc₀ : 0<c) (hsep : ∀ Y∈upperRing α χ (n+1), ∀ Z∈upperRing α χ (n+1), c*‖Y-Z‖≤‖φ Y s-φ Z s‖)
    (hc : Continuous (azimuthalVorticity q)) (hs : HasCompactSupport (azimuthalVorticity q))
    (ho : ∀ r z, q r (-z) = -q r z) (hρ : 0<ρ) (hC : 24≤C)
    (hobs : ∀ Y∈upperRing α χ (n+1), meridionalRadius (φ Y s)≤2*ρ/C) :
    let μ := ringMeasure α χ (n+1)
    let B := coarseExteriorImage α χ (φ · s) n ρ
    let a := coarseHalfStrain α χ φ (n+1) (fun t => {Y | ρ ≤ meridionalRadius (φ Y t)}) s
    let V := fun x : Plane => meridionalProjection
      (reflectedCutVelocity q B (meridionalEmbedding x)-exteriorLinear (2*a) (meridionalEmbedding x))
    |2*π*(∫ Y, ∫ Z, greenSpatialD (φ Y s) (φ Z s) (V (φ Y s))+greenSpatialD (φ Z s) (φ Y s) (V (φ Z s)) ∂μ ∂μ)| ≤
      (178200/C^2)*a*(2*π*(∫ Y, ∫ Z, meridionalGreen (φ Y s) (φ Z s) ∂μ ∂μ)) := by
  let μ := ringMeasure α χ (n+1)
  letI := ringMeasure_isFiniteMeasure α χ (n+1) hp hα
  let B := coarseExteriorImage α χ (φ · s) n ρ
  let a := coarseHalfStrain α χ φ (n+1) (fun t => {Y | ρ ≤ meridionalRadius (φ Y t)}) s
  let V := fun x : Plane => meridionalProjection
    (reflectedCutVelocity q B (meridionalEmbedding x)-exteriorLinear (2*a) (meridionalEmbedding x))
  let G := fun Y Z => meridionalGreen (φ Y s) (φ Z s)
  let F := fun Y Z => greenSpatialD (φ Y s) (φ Z s) (V (φ Y s))+greenSpatialD (φ Z s) (φ Y s) (V (φ Z s))
  let H := 178200/C^2*a
  have hμ : ∀ᵐ Y ∂μ, Y∈upperRing α χ (n+1) := ringMeasure_ae_mem_upperRing α χ (n+1)
  have hP := hpos (n+1) le_rfl
  have hB := coarseExteriorImage_isCompact χ hp hα hd.continuous n ρ
  have src (y : Plane) (hy : y∈B) : ρ≤meridionalRadius y ∧ y∈Upper ∧ 0 ≤ -q y.1 y.2 := by
    change y∈coarseExteriorImage α χ (φ · s) n ρ at hy
    rw [coarseExteriorImage_eq_inter] at hy
    obtain ⟨l,hl⟩ := mem_iUnion.mp hy.1
    obtain ⟨hi, Y,hY,rfl⟩ := mem_iUnion.mp hl
    have hln : l≤n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    have hp' := hpos l (by omega) Y hY
    refine ⟨hy.2,hp',?_⟩
    rw [ht l hln Y hY,←mul_neg,←ringSourceDensity_eq_neg_initialVorticity hp hα hY]
    exact mul_nonneg (div_nonneg hp'.1.le hY.1.le) (ringSourceDensity_nonneg hY)
  have hstr : -exteriorStrain q B = 2*a :=
    coarseExterior_strain_eq χ hp hα n hd hi (fun l hl => hpos l (by omega)) hj ht hc hρ
  obtain ⟨Cμ,hCμ⟩ := ringMeasure_le_smul_volume χ (n+1) hp hα
  have hr (Y) (hY : Y∈upperRing α χ (n+1)) : (φ Y s).1≤2*ρ/C := by
    apply le_trans _ (hobs Y hY)
    apply (sq_le_sq₀ (hP Y hY).1.le (show 0≤meridionalRadius _ from norm_nonneg _)).mp
    rw [meridionalRadius_sq];linarith [sq_nonneg (φ Y s).2]
  have hGI : Integrable (fun P : Plane × Plane => G P.1 P.2) (μ.prod μ) :=
    integrable_meridionalGreen_of_label_separation hCμ hμ hd.continuous.measurable hc₀ hP hr hsep
  have hF : ∀ᵐ Y ∂μ, ∀ᵐ Z ∂μ, |F Y Z| ≤ H*G Y Z := by
    apply ae_ae_of_ae_prod (p := fun P : Plane × Plane => |F P.1 P.2| ≤ H*G P.1 P.2)
    filter_upwards [quasiMeasurePreserving_fst.ae hμ,quasiMeasurePreserving_snd.ae hμ,ae_label_pair_ne hCμ] with P hY hZ hn
    have est := exterior_green_pair hB (fun y hy => (src y hy).2.1) hc hs ho (fun y hy => (src y hy).2.2)
      hρ (fun y hy => (src y hy).1) hC (hP _ hY) (hP _ hZ) (fun h => hn (hi h)) (hobs _ hY) (hobs _ hZ)
    dsimp only at est
    rw [hstr] at est
    exact est.trans_eq (by dsimp [H,G];ring)
  have each : ∀ᵐ Y ∂μ, ‖∫ Z, F Y Z ∂μ‖ ≤ H*(∫ Z, G Y Z ∂μ) := by
    filter_upwards [hF,hGI.prod_right_ae] with Y hh hg
    rw [←integral_const_mul]
    exact norm_integral_le_of_norm_le (hg.const_mul H) (hh.mono fun Z hZ => by simpa only [Real.norm_eq_abs] using hZ)
  have est := norm_integral_le_of_norm_le (hGI.integral_prod_left.const_mul H) each
  rw [integral_const_mul,Real.norm_eq_abs] at est
  change |2*π*(∫ Y, ∫ Z, F Y Z ∂μ ∂μ)| ≤ H*(2*π*(∫ Y, ∫ Z, G Y Z ∂μ ∂μ))
  rw [abs_mul,abs_of_nonneg (by positivity : 0≤2*π)]
  exact (mul_le_mul_of_nonneg_left est (by positivity : 0≤2*π)).trans_eq (by ring)

/-- Integrating the preceding coefficient uses the cumulative clock bound
on the same moving set of inducing labels. -/
theorem stage_exterior_green_coefficient {α b s : ℝ} (χ : RingCutoff) (hp : 0<α) (hα : α<1/3)
    (n : ℕ) {I : Set ℝ} {u₀ : Space → Space} {u : Space → ℝ → Space} {p : Space → ℝ → ℝ}
    {φ : Plane → ℝ → Plane} (he : ClassicalEulerOn α I u₀ u p)
    (hf : IsMeridionalFlowOn I u φ) (hI : Icc 0 b ⊆ I) (hs : s ∈ Icc 0 b)
    (D : ℝ → Set Plane) (hD : MeasurableSet {z : ℝ × Plane | z.2 ∈ D z.1 ∧ z.1 ∈ Icc 0 b})
    (hpos : ∀ Y : Plane, 0 < Y.1 → 0 < Y.2 → ∀ t ∈ Icc 0 b, 0 < (φ Y t).2)
    (hclock : -log (ringClock (labelStrain (ringMeasure α χ) φ) n s) ≤ lambda α*((2:ℝ)^(n+1)-1)) :
    let C := 4000*sqrt (lambda α*((2:ℝ)^(n+1)-1))
    let a := coarseHalfStrain α χ φ n D
    (∫ t in (0:ℝ)..s, (178200/C^2)*a t) < 0.01114 := by
  let L := lambda α*((2:ℝ)^(n+1)-1)
  let C := 4000*sqrt L
  have hL : 0<L := mul_pos (lambda_pos α hp hα) (sub_pos.mpr (one_lt_pow₀ (by norm_num) (Nat.succ_ne_zero n)))
  have hsq : C^2=16000000*L := by dsimp only [C];rw [mul_pow,Real.sq_sqrt hL.le];norm_num
  have H := (integral_coarseHalfStrain_le χ hp hα φ n he hf hI D hD hpos hs).2.trans hclock
  change (∫ t in (0:ℝ)..s, 178200/C^2*coarseHalfStrain α χ φ n D t) < _
  rw [intervalIntegral.integral_const_mul]
  apply (mul_le_mul_of_nonneg_left H (show 0≤178200/C^2 by positivity)).trans_lt
  change 178200/C^2*L < _
  rw [hsq];field_simp; linarith

end
end EulerBlowup
