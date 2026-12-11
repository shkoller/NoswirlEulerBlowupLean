import EulerBlowup.CoarseCutVelocity
import EulerBlowup.InteriorStrain
import EulerBlowup.MovingStrain

/-! The strain of the moving inner cut, summed over its disjoint sources. -/
namespace EulerBlowup
open Set MeasureTheory Real
noncomputable section
local notation "Plane" => ℝ × ℝ

/-- The signed clock integral over the coarser labels inside the moving sphere
has the coefficient 3/4 after the sum over all such labels. -/
theorem coarseInterior_label_strain {α ρ K s : ℝ} (χ : RingCutoff) (hp : 0<α) (hα : α<1/3)
    (n : ℕ) {φ : Plane → ℝ → Plane} {q : ℝ → ℝ → ℝ}
    (hc : Differentiable ℝ (φ · s)) (hi : Function.Injective (φ · s))
    (hpos : ∀ l≤n, ∀ Y∈upperRing α χ l, 0<(φ Y s).1 ∧ 0<(φ Y s).2)
    (hjac : ∀ l≤n, ∀ Y∈upperRing α χ l, (φ Y s).1*LinearMap.det (fderiv ℝ (φ · s) Y).toLinearMap=Y.1)
    (ht : ∀ l≤n, ∀ Y∈upperRing α χ l, q (φ Y s).1 (φ Y s).2 = (φ Y s).1/Y.1*initialVorticity α χ Y.1 Y.2)
    (ho : ∀ r z, q r (-z) = -q r z) (hm : Measurable (Function.uncurry q))
    (hρ : 0<ρ) (hK : 0≤K) (hsource : ∀ y∈reflectedCylindricalRing (coarseInteriorImage α χ (φ · s) n ρ),
      ‖y‖ < ρ ∧ ‖azimuthalVorticity q y‖*ρ ≤ K*cylindricalRadius y) :
    let D := fun t => {Y | meridionalRadius (φ Y t) < ρ}
    0 ≤ 2*coarseHalfStrain α χ φ (n+1) D s ∧ 2*coarseHalfStrain α χ φ (n+1) D s ≤ 3/4*K := by
  classical
  let Φ := (φ · s)
  let A := fun i => Φ '' upperRing α χ i
  let S := {x : Plane | meridionalRadius x < ρ}
  let B := coarseInteriorImage α χ Φ n ρ
  let D := fun t => {Y | meridionalRadius (φ Y t)<ρ}
  let f := fun x : Plane => axialKernel x.1 x.2*(-q x.1 x.2)
  have hB := coarseInteriorImage_measurable χ hp hα hc.continuous n ρ
  have hS : MeasurableSet S := (isOpen_lt continuous_meridionalRadius continuous_const).measurableSet
  have hA (l : ℕ) : MeasurableSet (A l) := ((isCompact_upperRing χ l hp hα).image hc.continuous).measurableSet
  have hSA (l : ℕ) (hl : l≤n) : A l ∩ S ⊆ B := by
    intro x hx
    exact ⟨hx.2,mem_iUnion.mpr ⟨l,mem_iUnion.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hl),hx.1⟩⟩⟩
  have hex (x : Plane) (hx : x∈B) : ∃ l≤n, ∃ Y∈upperRing α χ l, Φ Y=x := by
    obtain ⟨l,h⟩ := mem_iUnion.mp hx.2
    obtain ⟨hh,Y,hY,heq⟩ := mem_iUnion.mp h
    exact ⟨l,Nat.le_of_lt_succ (Finset.mem_range.mp hh),Y,hY,heq⟩
  have hsub : B ⊆ meridionalQuarterDisk ρ := by
    intro x hx
    obtain ⟨l,hl,Y,hY,rfl⟩ := hex x hx
    exact ⟨(hpos l hl Y hY).1,(hpos l hl Y hY).2,hx.1⟩
  have hsign (x : Plane) (hx : x∈B) : 0 ≤ -q x.1 x.2 := by
    obtain ⟨l,hl,Y,hY,rfl⟩ := hex x hx
    change 0 ≤ -q (φ Y s).1 (φ Y s).2
    rw [ht l hl Y hY,←mul_neg,←ringSourceDensity_eq_neg_initialVorticity hp hα hY]
    exact mul_nonneg (div_nonneg (hpos l hl Y hY).1.le hY.1.le) (ringSourceDensity_nonneg hY)
  have hamp (x : Plane) (hx : x∈B) : -q x.1 x.2 ≤ (K/ρ)*x.1 := by
    let y := meridionalEmbedding x
    have hr := (hsub hx).1
    have hz := (hsub hx).2.1
    have hy : cylindricalRadius y=x.1 := by simp [y,cylindricalRadius,meridionalEmbedding_coords,Real.sqrt_sq hr.le]
    have hz' : |y 2|=x.2 := by simp [y,meridionalEmbedding_coords,abs_of_pos hz]
    have hyB : y ∈ reflectedCylindricalRing B := by change (cylindricalRadius y,|y 2|)∈B;simpa only [hy,hz',Prod.mk.eta] using hx
    have hh := (hsource y hyB).2
    rw [azimuthalVorticity_norm_reflected ho,hy,hz',if_pos hr,abs_of_nonpos (by linarith [hsign x hx])] at hh
    exact ((le_div_iff₀ hρ).mpr hh).trans_eq (by ring)
  have hh := interior_axial_strain_integrable hB hρ (div_nonneg hK hρ.le) hsub (ω:=Function.uncurry q) hm hsign hamp
  have hsum : (∫ x in B, f x) = ∑ l∈Finset.range (n+1), ∫ x in A l ∩ S, f x := by
    have eq : B=⋃ l∈Finset.range (n+1), A l ∩ S := by
      ext x
      constructor
      · intro hx
        obtain ⟨l,hl,Y,hY,h⟩ := hex x hx
        exact mem_iUnion.mpr ⟨l,mem_iUnion.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hl),⟨⟨Y,hY,h⟩,hx.1⟩⟩⟩
      · intro hx
        obtain ⟨l,h⟩ := mem_iUnion.mp hx
        obtain ⟨hl,hx'⟩ := mem_iUnion.mp h
        exact hSA l (Nat.le_of_lt_succ (Finset.mem_range.mp hl)) hx'
    rw [eq]; apply integral_biUnion_finset
    · exact fun i _ => (hA i).inter hS
    · exact fun i _ j _ hij => (disjoint_image_of_injective hi (upperRing_pairwiseDisjoint α χ hp hα hij)).mono inter_subset_left inter_subset_left
    · exact fun i h => hh.1.mono_set (hSA i (Nat.le_of_lt_succ (Finset.mem_range.mp h)))
  have each (l : ℕ) (hl : l≤n) : (∫ x in A l ∩ S, f x) =
      2*∫ Y in D s, halfAxialKernel (φ Y s) ∂ringMeasure α χ l := by
    let g := S.indicator (fun x : Plane => axialKernel x.1 x.2)
    have he := integral_transported_ring χ hp hα l (φ:=Φ) (ω:=Function.uncurry q) (fun y _ => hc y) hi.injOn
      (fun y hy => (hpos l hl y hy).1) (hjac l hl) (ht l hl) g
    have left : (∫ x in A l, -q x.1 x.2*g x) = ∫ x in A l ∩ S, f x := by
      rw [←setIntegral_indicator hS];apply setIntegral_congr_fun (hA l)
      intro x _; by_cases hx : x∈S <;> simp [g,f,hx,mul_comm]
    have right : (∫ Y, g (Φ Y) ∂ringMeasure α χ l) = ∫ Y in D s, axialKernel (φ Y s).1 (φ Y s).2 ∂ringMeasure α χ l := by
      change _ = ∫ Y in Φ ⁻¹' S, axialKernel (Φ Y).1 (Φ Y).2 ∂ringMeasure α χ l
      rw [←integral_indicator (hS.preimage hc.continuous.measurable)]
      rfl
    change (∫ x in A l, -q x.1 x.2*g x) = ∫ Y, g (Φ Y) ∂ringMeasure α χ l at he
    rw [←left,he,right,←integral_const_mul]
    apply setIntegral_congr_fun (hS.preimage hc.continuous.measurable)
    intro y _;dsimp only;rw [halfAxialKernel_eq_axialKernel];ring
  have heq : 2*coarseHalfStrain α χ φ (n+1) D s = ∫ x in B, f x := by
    rw [coarseHalfStrain,Finset.mul_sum,hsum];apply Finset.sum_congr rfl
    exact fun i h => (each i (Nat.le_of_lt_succ (Finset.mem_range.mp h))).symm
  change 0 ≤ 2*coarseHalfStrain α χ φ (n+1) D s ∧ _
  rw [heq]
  exact ⟨hh.2.1,hh.2.2.trans_eq (by field_simp)⟩

end
end EulerBlowup
