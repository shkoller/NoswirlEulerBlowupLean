import EulerBlowup.LocalDatum
import EulerBlowup.DatumDerivatives

/-! Section 3: the weighted radial and axial derivatives of the full datum,
including the reflected vortex rings and the plane `Z = 0`. -/

namespace EulerBlowup
open Filter
open scoped Topology

theorem initialVorticity_weighted_derivatives {α R Z : ℝ} (χ : RingCutoff)
    (hα₀ : 0 < α) (hα : α < 1/3) (hR : 0 < R) :
    |R * deriv (fun r => initialVorticity α χ r Z) R| +
      |Z * deriv (initialVorticity α χ R) Z| ≤ (α + 4 * χ.derivSup) * R ^ α := by
  obtain ⟨n, hn⟩ := initialVorticity_locally_one_profile (Z := Z) χ hα₀ hα hR
  let a := initialR α n
  let b := initialZ α n
  have h₁ : Filter.Tendsto (fun r : ℝ => (r,Z)) (𝓝 R) (𝓝 (R,Z)) :=
    continuousAt_id.prodMk continuousAt_const
  have h₂ : Filter.Tendsto (fun z : ℝ => (R,z)) (𝓝 Z) (𝓝 (R,Z)) :=
    continuousAt_const.prodMk continuousAt_id
  have hr : (fun r => initialVorticity α χ r Z) =ᶠ[𝓝 R]
      (fun r => scalarRingProfile α χ a b r Z) := hn.comp_tendsto h₁
  have hz : initialVorticity α χ R =ᶠ[𝓝 Z] scalarRingProfile α χ a b R :=
    hn.comp_tendsto h₂
  rw [hr.deriv_eq, hz.deriv_eq]
  obtain ⟨hR', hZ'⟩ := scalarRingProfile_deriv_bounds α χ (Z := Z) hR
    (initialR_pos α hα₀ hα n) (initialR_le_initialZ α hα₀ hα n) hα₀ hα
  exact (add_le_add hR' hZ').trans_eq (by ring)

end EulerBlowup
