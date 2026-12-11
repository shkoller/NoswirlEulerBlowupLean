import EulerBlowup.TransportedSupport
import EulerBlowup.LogarithmicGradient

/-! The logarithmic gradient bound uses a constant independent of the positions
of all the transported vortex rings. -/
namespace EulerBlowup
open Set MeasureTheory Metric Function
noncomputable section
local notation "Plane" => ℝ × ℝ
local notation "Upper" => SProd.sprod (Ioi (0:ℝ)) (Ioi (0:ℝ))

/-- Transport preserves the three-dimensional volume of the union of all
the reflected upper label sets. This remains true when they accumulate. -/
theorem volume_transported_reflectedRings {α : ℝ} (χ : RingCutoff) (hp : 0 < α)
    (hα : α < 1/3) {φ : Plane → Plane} (hd : Differentiable ℝ φ)
    (hi : Function.Injective φ) (hm : MapsTo φ Upper Upper)
    (hj : ∀ Y∈Upper, (φ Y).1 * LinearMap.det (fderiv ℝ φ Y).toLinearMap = Y.1) :
    volume (⋃ n, reflectedCylindricalRing (φ '' upperRing α χ n)) =
      volume (⋃ n, reflectedCylindricalRing (upperRing α χ n)) := by
  let A := upperRing α χ
  have hU n : A n ⊆ Upper := fun _ h => ⟨h.1,h.2.1⟩
  have hC n := isCompact_upperRing χ n hp hα
  have dp : Pairwise (Disjoint on fun n => reflectedCylindricalRing (φ '' A n)) := fun i j h =>
    (disjoint_image_of_injective hi (upperRing_pairwiseDisjoint α χ hp hα h)).preimage _
  have dq : Pairwise (Disjoint on fun n => reflectedCylindricalRing (A n)) := fun i j h =>
    (upperRing_pairwiseDisjoint α χ hp hα h).preimage _
  have hCp n := isCompact_reflectedCylindricalRing ((hC n).image hd.continuous)
  have hCq n := isCompact_reflectedCylindricalRing (hC n)
  rw [measure_iUnion dp (fun n => (hCp n).measurableSet),measure_iUnion dq (fun n => (hCq n).measurableSet)]
  apply tsum_congr
  intro n
  apply (ENNReal.toReal_eq_toReal_iff' (hCp n).measure_ne_top (hCq n).measure_ne_top).mp
  change volume.real _ = volume.real _
  rw [volumeReal_transported_reflectedRing χ hp hα n (fun Y _ => hd Y) hi.injOn
    (fun Y h => hm (hU n h)) (fun Y h => hj Y (hU n h)),volumeReal_reflectedCylindricalRing (hC n) (hU n)]

/-- The union of initial reflected cylindrical rings lies in a fixed compact cylinder. -/
theorem initial_reflectedRings_volume_ne_top {α : ℝ} (χ : RingCutoff) (hp : 0 < α)
    (hα : α < 1/3) : volume (⋃ n, reflectedCylindricalRing (upperRing α χ n)) ≠ ⊤ := by
  let B : Set Plane := Icc (0:ℝ) 2 ×ˢ Icc (0:ℝ) 2
  have fin : volume (reflectedCylindricalRing B) ≠ ⊤ :=
    (isCompact_reflectedCylindricalRing (isCompact_Icc.prod isCompact_Icc : IsCompact B)).measure_ne_top
  apply ne_top_of_le_ne_top fin
  apply measure_mono
  rintro x hx
  obtain ⟨n,h⟩ := mem_iUnion.mp hx
  let Y : Plane := (cylindricalRadius x,|x 2|)
  change Y ∈ upperRing α χ n at h
  change Y ∈ B
  have hz := (initialZ_le_geometric α hp hα n).trans (pow_le_one₀ (by norm_num) (by norm_num))
  have hr := (initialR_le_initialZ α hp hα n).trans hz
  obtain ⟨_,up⟩ := upperRing_radial_bounds hp hα h
  have zu := (upperRing_axial_bounds h).2
  exact ⟨⟨h.1.le,by linarith⟩,h.2.1.le,by linarith⟩

/-- A single logarithmic estimate applies at every time at which specific
vorticity is transported by the cylindrical volume-preserving flow. -/
theorem transportedVorticity_logarithmic_gradient {α : ℝ} (χ : RingCutoff)
    (hp : 0<α) (hα : α<1/3) :
    ∃ C : ℝ, 0<C ∧ ∀ {φ : Plane → Plane} {q : ℝ → ℝ → ℝ} {M H : ℝ},
      Differentiable ℝ φ → Function.Injective φ → BijOn φ Upper Upper →
      (∀ Y∈Upper, (φ Y).1*LinearMap.det (fderiv ℝ φ Y).toLinearMap = Y.1) →
      (∀ r z, q r (-z) = -q r z) →
      (∀ Y∈Upper, q (φ Y).1 (φ Y).2 = (φ Y).1/Y.1*initialVorticity α χ Y.1 Y.2) →
      let ω := azimuthalVorticity q
      Continuous ω → 0≤M → 0≤H → (∀ x, ‖ω x‖≤M) →
      (∀ x y, ‖ω x-ω y‖ ≤ H*‖x-y‖^α) → ∀ x,
      ‖fderiv ℝ (fun z => (4*Real.pi)⁻¹ • ∫ y, biotIntegrand ω z y) x‖ ≤
        C*(1+M)*(1+Real.log (1+H)) := by
  let V := volume (⋃ n, reflectedCylindricalRing (upperRing α χ n))
  obtain ⟨C,hC,K⟩ := biotSavart_logarithmic_gradient_of_integral hp (V:=V.toReal) ENNReal.toReal_nonneg
  refine ⟨C,hC,?_⟩
  intro φ q M H hd hi bij hj odd trans
  dsimp only
  intro hw hM hH sup hh
  let B := ⋃ n, reflectedCylindricalRing (φ '' upperRing α χ n)
  have hmeas : MeasurableSet B := MeasurableSet.iUnion (fun n =>
    (isCompact_reflectedCylindricalRing ((isCompact_upperRing χ n hp hα).image hd.continuous)).measurableSet)
  have hV : volume B = V := volume_transported_reflectedRings χ hp hα hd hi bij.mapsTo hj
  have fin : volume B ≠ ⊤ := hV ▸ initial_reflectedRings_volume_ne_top χ hp hα
  have supp := transportedVorticity_support χ odd bij.surjOn trans
  have compact := transportedVorticity_hasCompactSupport χ hp hα hd.continuous odd bij.surjOn trans
  apply K hw compact _ hM hH sup hh
  calc
    _ = ∫ y in B, ‖azimuthalVorticity q y‖ := by
      symm
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      exact norm_eq_zero.mpr (Function.notMem_support.mp (fun h => hx (supp h)))
    _ ≤ ∫ _ in B, M := integral_mono_ae
      (hw.integrable_of_hasCompactSupport (μ:=volume) compact).norm.integrableOn
      (integrableOn_const fin) (Filter.Eventually.of_forall sup)
    _ = _ := by rw [setIntegral_const,smul_eq_mul,Measure.real,hV]

end
end EulerBlowup
