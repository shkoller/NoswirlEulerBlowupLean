import EulerBlowup.ExteriorProfile
import EulerBlowup.CoarseCutVelocity
import EulerBlowup.MovingStrain

/-! The exterior estimates for the moving cut of the coarser transported rings. -/
namespace EulerBlowup
open Set MeasureTheory
noncomputable section
local notation "Plane" => ℝ × ℝ
local notation "Upper" => SProd.sprod (Ioi (0:ℝ)) (Ioi (0:ℝ))

/-- The coarser exterior source is the complement of the interior cut in
the finite union of the coarser transported rings. -/
def coarseExteriorImage (α : ℝ) (χ : RingCutoff) (Φ : Plane → Plane) (n : ℕ) (ρ : ℝ) :
    Set Plane :=
  (⋃ l ∈ Finset.range (n+1), Φ '' upperRing α χ l) \ coarseInteriorImage α χ Φ n ρ

theorem coarseExteriorImage_eq_inter {α : ℝ} (χ : RingCutoff) (Φ : Plane → Plane) (n : ℕ) (ρ : ℝ) :
    coarseExteriorImage α χ Φ n ρ =
      (⋃ l ∈ Finset.range (n+1), Φ '' upperRing α χ l) ∩ {x | ρ ≤ meridionalRadius x} := by
  ext x
  simp only [coarseExteriorImage,coarseInteriorImage,mem_diff,mem_inter_iff,mem_setOf_eq,not_and_or,not_lt]
  tauto

theorem coarseExteriorImage_isCompact {α : ℝ} (χ : RingCutoff) (hp : 0 < α) (hα : α < 1/3)
    {Φ : Plane → Plane} (hΦ : Continuous Φ) (n : ℕ) (ρ : ℝ) :
    IsCompact (coarseExteriorImage α χ Φ n ρ) := by
  rw [coarseExteriorImage_eq_inter]
  exact ((Finset.range (n+1)).isCompact_biUnion fun i _ =>
    (isCompact_upperRing χ i hp hα).image hΦ).inter_right
      (isClosed_le continuous_const continuous_meridionalRadius)

theorem coarseExterior_strain_eq {α ρ s : ℝ} (χ : RingCutoff) (hp : 0<α) (hα : α<1/3)
    (n : ℕ) {φ : Plane → ℝ → Plane} {q : ℝ → ℝ → ℝ}
    (hc : Differentiable ℝ (φ · s)) (hi : Function.Injective (φ · s))
    (hpos : ∀ l≤n, ∀ Y∈upperRing α χ l, 0<(φ Y s).1 ∧ 0<(φ Y s).2)
    (hjac : ∀ l≤n, ∀ Y∈upperRing α χ l, (φ Y s).1*LinearMap.det (fderiv ℝ (φ · s) Y).toLinearMap=Y.1)
    (ht : ∀ l≤n, ∀ Y∈upperRing α χ l, q (φ Y s).1 (φ Y s).2 = (φ Y s).1/Y.1*initialVorticity α χ Y.1 Y.2)
    (hq : Continuous (azimuthalVorticity q)) (hρ : 0<ρ) :
    -exteriorStrain q (coarseExteriorImage α χ (φ · s) n ρ) =
      2*coarseHalfStrain α χ φ (n+1) (fun t => {Y | ρ ≤ meridionalRadius (φ Y t)}) s := by
  classical
  let Φ := (φ · s)
  let A := fun i => Φ '' upperRing α χ i
  let S : Set Plane := {x | ρ ≤ meridionalRadius x}
  let B := coarseExteriorImage α χ Φ n ρ
  let D := fun t => {Y | ρ ≤ meridionalRadius (φ Y t)}
  let f := fun x : Plane => axialKernel x.1 x.2*(-q x.1 x.2)
  have hB := coarseExteriorImage_isCompact χ hp hα hc.continuous n ρ
  have hS : MeasurableSet S := (isClosed_le continuous_const continuous_meridionalRadius).measurableSet
  have hA (l : ℕ) : MeasurableSet (A l) := ((isCompact_upperRing χ l hp hα).image hc.continuous).measurableSet
  have hUnion : B = ⋃ l ∈ Finset.range (n+1), A l ∩ S := by
    dsimp only [B]
    rw [coarseExteriorImage_eq_inter]
    ext x
    simp only [A,S,mem_inter_iff,mem_iUnion,exists_and_right]
  have hrad (x : Plane) (hx : x∈B) : ρ ≤ meridionalRadius x := by
    rw [hUnion] at hx
    obtain ⟨l,hl⟩ := mem_iUnion.mp hx
    obtain ⟨_,hh⟩ := mem_iUnion.mp hl
    exact hh.2
  have hUp : B ⊆ Upper := by
    intro x hx
    rw [hUnion] at hx
    obtain ⟨l,hl⟩ := mem_iUnion.mp hx
    obtain ⟨hli,hls⟩ := mem_iUnion.mp hl
    obtain ⟨Y,hY,rfl⟩ := hls.1
    exact hpos l (Nat.le_of_lt_succ (Finset.mem_range.mp hli)) Y hY
  have hf (x : Plane) : f x = 3*x.1^2*x.2*(meridionalRadius x^5)⁻¹*(-q x.1 x.2) := by
    have he : axialKernel x.1 x.2 = 2*halfAxialKernel x := by
      rw [halfAxialKernel_eq_axialKernel]
      ring
    rw [show f x = axialKernel x.1 x.2*(-q x.1 x.2) from rfl,he,halfAxialKernel]
    ring
  have hnorm : IntegrableOn f B := by
    have he : EqOn f (exteriorProfileDensity q) B := by
      intro x hx
      rw [exteriorProfileDensity,exteriorProfileAmplitude_eq (hUp hx).1,hf]
    have hC : ContinuousOn (exteriorProfileDensity q) B := by
      unfold exteriorProfileDensity exteriorProfileAmplitude
      apply ContinuousOn.mul
      · apply ContinuousOn.mul
        · exact ((continuous_fst.pow 2).const_mul 3 |>.mul continuous_snd).continuousOn
        · exact (continuous_meridionalRadius.pow 5).continuousOn.inv₀ fun x hx =>
            pow_ne_zero _ (hρ.trans_le (hrad x hx)).ne'
      · exact (((PiLp.continuous_apply 2 _ (1:Fin 3)).comp
          (hq.comp meridionalEmbedding.continuous)).neg).continuousOn
    exact hC.integrableOn_compact hB |>.congr_fun (fun x hx => (he hx).symm) hB.measurableSet
  have hsum : (∫ x in B, f x) = ∑ l∈Finset.range (n+1), ∫ x in A l ∩ S, f x := by
    rw [hUnion]
    apply integral_biUnion_finset
    · exact fun i _ => (hA i).inter hS
    · exact fun i _ j _ hij => (disjoint_image_of_injective hi
        (upperRing_pairwiseDisjoint α χ hp hα hij)).mono inter_subset_left inter_subset_left
    · exact fun i h => hnorm.mono_set (by rw [hUnion];exact fun x hx => mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨h,hx⟩⟩)
  have each (l : ℕ) (hl : l≤n) : (∫ x in A l ∩ S, f x) =
      2*∫ Y in D s, halfAxialKernel (φ Y s) ∂ringMeasure α χ l := by
    let g := S.indicator (fun x : Plane => axialKernel x.1 x.2)
    have he := integral_transported_ring χ hp hα l (φ:=Φ) (ω:=Function.uncurry q) (fun y _ => hc y) hi.injOn
      (fun y hy => (hpos l hl y hy).1) (hjac l hl) (ht l hl) g
    have left : (∫ x in A l, -q x.1 x.2*g x) = ∫ x in A l ∩ S, f x := by
      rw [←setIntegral_indicator hS]
      apply setIntegral_congr_fun (hA l)
      intro x _
      by_cases hx : x∈S <;> simp [g,f,hx,mul_comm]
    have right : (∫ Y, g (Φ Y) ∂ringMeasure α χ l) =
        ∫ Y in D s, axialKernel (φ Y s).1 (φ Y s).2 ∂ringMeasure α χ l := by
      change _ = ∫ Y in Φ ⁻¹' S, axialKernel (Φ Y).1 (Φ Y).2 ∂ringMeasure α χ l
      rw [←integral_indicator (hS.preimage hc.continuous.measurable)]
      rfl
    change (∫ x in A l, -q x.1 x.2*g x) = ∫ Y, g (Φ Y) ∂ringMeasure α χ l at he
    rw [←left,he,right,←integral_const_mul]
    apply setIntegral_congr_fun (hS.preimage hc.continuous.measurable)
    intro y _
    dsimp only
    rw [halfAxialKernel_eq_axialKernel]
    ring
  have hmass : -exteriorStrain q B = ∫ x in B, f x := by
    unfold exteriorStrain
    rw [show -( -3 * ∫ y in B, y.1^2*y.2*(meridionalRadius y^5)⁻¹*(-q y.1 y.2)) = 3*(∫ y in B, y.1^2*y.2*(meridionalRadius y^5)⁻¹*(-q y.1 y.2)) by ring,← integral_const_mul]
    apply setIntegral_congr_fun hB.measurableSet
    intro x _
    rw [hf]
    ring
  change -exteriorStrain q B = 2*coarseHalfStrain α χ φ (n+1) D s
  rw [hmass,hsum,coarseHalfStrain,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i h => each i (Nat.le_of_lt_succ (Finset.mem_range.mp h)))

end
end EulerBlowup
