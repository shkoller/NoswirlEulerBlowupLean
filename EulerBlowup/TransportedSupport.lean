import EulerBlowup.TransportedVolume

/-! Compact support of the full transported vorticity, including the accumulation point. -/
namespace EulerBlowup
open Set
noncomputable section
local notation "Plane" => ℝ × ℝ
local notation "Upper" => SProd.sprod (Ioi (0:ℝ)) (Ioi (0:ℝ))

/-- Every nonzero vorticity lies above a label in the same compact rectangle
or is its reflection. The continuous image of that rectangle also includes
the accumulation points of the countably many vortex rings. -/
theorem transportedVorticity_hasCompactSupport {α : ℝ} (χ : RingCutoff)
    (hp : 0<α) (hα : α<1/3) {φ : Plane → Plane} {q : ℝ → ℝ → ℝ}
    (hc : Continuous φ) (ho : ∀ r z, q r (-z) = -q r z)
    (hsurj : SurjOn φ Upper Upper)
    (ht : ∀ Y ∈ Upper, q (φ Y).1 (φ Y).2 = (φ Y).1/Y.1*initialVorticity α χ Y.1 Y.2) :
    HasCompactSupport (azimuthalVorticity q) := by
  let B := Icc (0:ℝ) 2 ×ˢ Icc (0:ℝ) 2
  apply HasCompactSupport.of_support_subset_isCompact
    (isCompact_reflectedCylindricalRing ((isCompact_Icc.prod isCompact_Icc : IsCompact B).image hc))
  intro x hx
  obtain ⟨n,hn⟩ := mem_iUnion.mp (transportedVorticity_support χ ho hsurj ht hx)
  obtain ⟨Y,hY,eq⟩ := hn
  refine ⟨Y,?_,eq⟩
  have hz := (initialZ_le_geometric α hp hα n).trans (pow_le_one₀ (by norm_num) (by norm_num))
  have hr := (initialR_le_initialZ α hp hα n).trans hz
  have hy := (upperRing_axial_bounds hY).2
  have hx' := (upperRing_radial_bounds hp hα hY).2
  exact ⟨⟨hY.1.le,by linarith⟩,hY.2.1.le,by linarith⟩

end
end EulerBlowup
