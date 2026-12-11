import EulerBlowup.GreenExteriorApplication
import EulerBlowup.GreenVirialApplication

/-! The signed coarser terms in the two normalized particle equations. -/
namespace EulerBlowup
open Set MeasureTheory Real
noncomputable section
local notation "Plane" => ℝ × ℝ
local notation "Upper" => SProd.sprod (Ioi (0:ℝ)) (Ioi (0:ℝ))

/-- Keeping the exterior strain with the derivative of the partial clock leaves
the interior half-strain with opposite signs in the two component equations. -/
theorem coarse_normalized_flow_errors {α s ρ C K : ℝ} (χ : RingCutoff) (hp : 0<α) (hα : α<1/3)
    (n : ℕ) {φ : Plane → ℝ → Plane} {q : ℝ → ℝ → ℝ}
    (hd : Differentiable ℝ (φ · s)) (hi : Function.Injective (φ · s))
    (hpos : ∀ l, ∀ Y∈upperRing α χ l, 0<(φ Y s).1 ∧ 0<(φ Y s).2)
    (hj : ∀ l≤n, ∀ Y∈upperRing α χ l, (φ Y s).1*LinearMap.det (fderiv ℝ (φ · s) Y).toLinearMap=Y.1)
    (ht : ∀ l≤n, ∀ Y∈upperRing α χ l, q (φ Y s).1 (φ Y s).2 = (φ Y s).1/Y.1*initialVorticity α χ Y.1 Y.2)
    (hc : Continuous (azimuthalVorticity q)) (hs : HasCompactSupport (azimuthalVorticity q))
    (ho : ∀ r z, q r (-z) = -q r z) (hq : Measurable (Function.uncurry q))
    (hρ : 0<ρ) (hK : 0≤K) (hC : 24≤C)
    (hsource : ∀ y∈reflectedCylindricalRing (coarseInteriorImage α χ (φ · s) n ρ),
      ‖y‖ < ρ ∧ ‖azimuthalVorticity q y‖*ρ ≤ K*cylindricalRadius y)
    {x : Plane} (hr : 0<x.1) (hz : 0<x.2) (hobs : meridionalRadius x ≤ 2*ρ/C) :
    let B := coarseExteriorImage α χ (φ · s) n ρ
    let U := reflectedCutVelocity q B (meridionalEmbedding x) +
      reflectedCutVelocity q (coarseInteriorImage α χ (φ · s) n ρ) (meridionalEmbedding x)
    let W := ∑ i ∈ Finset.range (n+1), labelStrain (ringMeasure α χ) φ i s
    let a := coarseHalfStrain α χ φ (n+1) (fun t => {Y | ρ≤meridionalRadius (φ Y t)}) s
    U 0 + (W/2)*x.1 ≤ (16200/C^2)*a*x.1+16*K*x.1*(1+log (ρ/x.1)) ∧
    |U 2-W*x.2| ≤ ((16200/C^2)*a+3/4*K)*x.2+16*K*x.2*(1+log (ρ/x.2)) := by
  let B := coarseExteriorImage α χ (φ · s) n ρ
  let D := fun t => {Y | ρ≤meridionalRadius (φ Y t)}
  let a := coarseHalfStrain α χ φ (n+1) D s
  let W := ∑ i ∈ Finset.range (n+1), labelStrain (ringMeasure α χ) φ i s
  let aIn := coarseHalfStrain α χ φ (n+1) (fun t => {Y | meridionalRadius (φ Y t) < ρ}) s
  let V := reflectedCutVelocity q B (meridionalEmbedding x)
  let V' := reflectedCutVelocity q (coarseInteriorImage α χ (φ · s) n ρ) (meridionalEmbedding x)
  have hB := coarseExteriorImage_isCompact χ hp hα hd.continuous n ρ
  have src (y : Plane) (hy : y∈B) : ρ≤meridionalRadius y ∧ y∈Upper ∧ 0 ≤ -q y.1 y.2 := by
    change y∈coarseExteriorImage α χ (φ · s) n ρ at hy
    rw [coarseExteriorImage_eq_inter] at hy
    obtain ⟨l,hl⟩ := mem_iUnion.mp hy.1
    obtain ⟨hi,Y,hY,rfl⟩ := mem_iUnion.mp hl
    have hln := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    have hp' := hpos l Y hY
    refine ⟨hy.2,hp',?_⟩
    rw [ht l hln Y hY,←mul_neg,←ringSourceDensity_eq_neg_initialVorticity hp hα hY]
    exact mul_nonneg (div_nonneg hp'.1.le hY.1.le) (ringSourceDensity_nonneg hY)
  have hstr : -exteriorStrain q B = 2*a := coarseExterior_strain_eq χ hp hα n hd hi (fun l _ => hpos l) hj ht hc hρ
  have hstr' : exteriorStrain q B = -2*a := by linarith only [hstr]
  have he := (exterior_reflectedCut_meridional_remainders hB (fun y hy => (src y hy).2.1) hc hs ho
    (fun y hy => (src y hy).2.2) hρ (fun y hy => (src y hy).1) hC).2.2 x hr.le hobs
  change |V 0+x.1/2*exteriorStrain q B|≤_ ∧ |V 2-x.2*exteriorStrain q B|≤_ at he
  dsimp only at he
  rw [hstr,hstr',abs_of_pos hz] at he
  have hi' := coarseInterior_velocity_bounds χ hp hα n hd.continuous hc hs ho hρ hK hsource x hr.le hz.le
    (by rw [exterior_embedding_norm];apply hobs.trans;apply (div_le_iff₀ (show 0<C by linarith)).mpr;nlinarith only [mul_le_mul_of_nonneg_left hC hρ.le,hρ])
  have hsin := coarseInterior_label_strain χ hp hα n hd hi (fun l _ => hpos l) hj ht ho hq hρ hK hsource
  change 0≤2*aIn ∧ 2*aIn≤3/4*K at hsin
  have hD : MeasurableSet (D s) := measurableSet_le measurable_const (continuous_meridionalRadius.comp hd.continuous).measurable
  have H := coarseHalfStrain_partition χ hp hα (n+1) hD hd.continuous (fun l Y hY => (hpos l Y hY).2)
  have heq : (fun t => (D t)ᶜ) = fun t => {Y | meridionalRadius (φ Y t)<ρ} := by ext t Y;simp [D]
  rw [heq] at H
  change a+aIn= -W/2 at H
  change V 0+V' 0+W/2*x.1 ≤ _ ∧ |V 2+V' 2-W*x.2| ≤ _
  have her := abs_le.mp he.1
  have hez := abs_le.mp he.2
  have hir := abs_le.mp hi'.2.1
  have hiz := abs_le.mp hi'.2.2
  change -_ ≤ V' 0 ∧ V' 0 ≤ _ at hir
  change -_ ≤ V' 2 ∧ V' 2 ≤ _ at hiz
  have hr' := mul_nonneg hsin.1 hr.le
  have hz' := mul_nonneg hsin.1 hz.le
  have hz'' := mul_le_mul_of_nonneg_right hsin.2 hz.le
  dsimp only
  change _ ≤ 16200/C^2*a*x.1+_ ∧ _ ≤ (16200/C^2*a+3/4*K)*x.2+_
  have hw : W= -2*(a+aIn) := by linarith only [H]
  rw [hw]
  simp only [div_eq_mul_inv] at her hez hir hiz hz'' ⊢
  constructor
  · nlinarith only [her.2,hir.2,hr']
  · rw [abs_le]
    constructor <;> nlinarith only [hez.1,hez.2,hiz.1,hiz.2,hz',hz'',mul_nonneg (mul_nonneg (by norm_num : 0≤(3/4:ℝ)) hK) hz.le]
end
end EulerBlowup
