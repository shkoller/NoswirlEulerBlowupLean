import EulerBlowup.CoarseInteriorGeometry
import EulerBlowup.FirstAxialBootstrap

/-! Reassembling the coarser sources at the integration time. -/
namespace EulerBlowup
open Set MeasureTheory Real
noncomputable section
local notation "Plane" => ℝ × ℝ
local notation "Upper" => SProd.sprod (Ioi (0:ℝ)) (Ioi (0:ℝ))

/-- Cartesian Biot–Savart decomposition at any nonnegative cutoff radius.
The equality also holds when labels lie on the cutting sphere. -/
theorem transported_velocity_moving_split {α : ℝ} (χ : RingCutoff) (hp : 0<α) (hα : α<1/3) (n : ℕ)
    {φ : Plane → Plane} {q : ℝ → ℝ → ℝ} (hm : Continuous φ) (hinj : Function.Injective φ)
    (hsurj : SurjOn φ Upper Upper) (hc : Continuous (azimuthalVorticity q))
    (hs : HasCompactSupport (azimuthalVorticity q)) (ho : ∀ r z, q r (-z) = -q r z)
    (ht : ∀ Y∈Upper, q (φ Y).1 (φ Y).2 = (φ Y).1/Y.1*initialVorticity α χ Y.1 Y.2)
    (x : Space) (ρ : ℝ) :
    let C := ⋃ l ∈ Finset.range (n+1), φ '' upperRing α χ l
    let B := coarseInteriorImage α χ φ n ρ
    (4*π)⁻¹ • (∫ y, biotIntegrand (azimuthalVorticity q) x y) =
      transportedRingVelocity α χ φ q (n+1) x + (∑' i, transportedRingVelocity α χ φ q (n+1+1+i) x) +
      reflectedCutVelocity q (C \ B) x + reflectedCutVelocity q B x := by
  classical
  let A := fun l => φ '' upperRing α χ l
  let C := ⋃ l ∈ Finset.range (n+1), A l
  let B := coarseInteriorImage α χ φ n ρ
  let S := fun l => reflectedCylindricalRing (A l)
  let F := biotIntegrand (azimuthalVorticity q) x
  let a := (4*π)⁻¹
  have hfinite : (∫ y in reflectedCylindricalRing C, F y) = ∑ l ∈ Finset.range (n+1), ∫ y in S l, F y := by
    have e : reflectedCylindricalRing C = ⋃ l ∈ Finset.range (n+1), S l := by
      ext y; simp [reflectedCylindricalRing,C,S]
    rw [e]
    apply integral_biUnion_finset
    · exact fun l _ => (isCompact_reflectedCylindricalRing ((isCompact_upperRing χ l hp hα).image hm)).measurableSet
    · exact fun l _ k _ h => (disjoint_image_of_injective hinj (upperRing_pairwiseDisjoint α χ hp hα h)).preimage _
    · exact fun _ _ => (biotIntegrand_integrable hc hs x).integrableOn
  have hB : MeasurableSet (reflectedCylindricalRing B) :=
    (coarseInteriorImage_measurable χ hp hα hm n ρ).preimage
      (cylindricalRadius_lipschitz.continuous.measurable.prodMk (PiLp.continuous_apply 2 _ (2:Fin 3)).abs.measurable)
  have hsub : reflectedCylindricalRing B ⊆ reflectedCylindricalRing C := fun _ h => h.2
  have hsum := integral_inter_add_diff (s:=reflectedCylindricalRing C) hB (biotIntegrand_integrable hc hs x).integrableOn
  rw [inter_eq_right.mpr hsub] at hsum
  have hcoarse : ∑ l ∈ Finset.range (n+1), transportedRingVelocity α χ φ q l x =
      reflectedCutVelocity q (C \ B) x + reflectedCutVelocity q B x := by
    change ∑ l ∈ Finset.range (n+1), a • (∫ y in S l, F y) =
      a • (∫ y in reflectedCylindricalRing C \ reflectedCylindricalRing B, F y)+a • (∫ y in reflectedCylindricalRing B, F y)
    rw [←Finset.smul_sum,←hfinite,←smul_add,add_comm]
    exact congrArg (a • ·) hsum.symm
  have hv := transportedRingVelocity_tail_eq χ hp hα (n+1) hm hinj hsurj hc hs ho ht x
  rw [Finset.sum_range_succ,hcoarse] at hv
  dsimp only
  apply (sub_eq_iff_eq_add.mp hv).trans
  abel

/-- The three velocity bounds on the actual cut follow from the scale
coefficient K in the preceding source estimate; the estimate includes r=0 or z=0. -/
theorem coarseInterior_velocity_bounds {α ρ K : ℝ} (χ : RingCutoff) (hp : 0<α) (hα : α<1/3)
    (n : ℕ) {φ : Plane → Plane} {q : ℝ → ℝ → ℝ} (hφ : Continuous φ)
    (hc : Continuous (azimuthalVorticity q)) (hs : HasCompactSupport (azimuthalVorticity q))
    (ho : ∀ r z, q r (-z) = -q r z) (hρ : 0<ρ) (hK : 0≤K)
    (hsource : ∀ y∈reflectedCylindricalRing (coarseInteriorImage α χ φ n ρ),
      ‖y‖ < ρ ∧ ‖azimuthalVorticity q y‖*ρ ≤ K*cylindricalRadius y)
    (x : Plane) (hr : 0≤x.1) (hz : 0≤x.2) (hx : ‖meridionalEmbedding x‖≤ρ/2) :
    let V := reflectedCutVelocity q (coarseInteriorImage α χ φ n ρ) (meridionalEmbedding x)
    ‖V‖ ≤ 20*K*‖meridionalEmbedding x‖ ∧
    |V 0| ≤ 16*K*x.1*(1+log (ρ/x.1)) ∧ |V 2| ≤ 16*K*x.2*(1+log (ρ/x.2)) := by
  let B := coarseInteriorImage α χ φ n ρ
  have hQ := div_nonneg hK hρ.le
  have hB := coarseInteriorImage_measurable χ hp hα hφ n ρ
  have hω (y : Space) (hy : y∈reflectedCylindricalRing B) : ‖azimuthalVorticity q y‖ ≤ (K/ρ)*‖y‖ := by
    have hh : cylindricalRadius y ≤ ‖y‖ := by simpa [cylindricalRadius] using cylindricalRadius_sub_le y 0
    calc _ ≤ K*cylindricalRadius y/ρ := (le_div_iff₀ hρ).mpr (hsource y hy).2
         _ ≤ K*‖y‖/ρ := by gcongr
         _ = _ := by ring
  have hD := fun y hy => (hsource y hy).1.le
  have A := interior_cut_velocity hc hs ho hB hQ hρ hD hω (meridionalEmbedding x) hx
  have B' := interior_cut_radial hc hs hB hQ hρ hD hω x hr hx
  have C := interior_cut_axial hc hs ho hB hQ hρ hD hω x hz hx
  have eq (v : ℝ) : v*(K/ρ)*ρ=v*K := by field_simp
  rw [eq] at A B' C
  exact ⟨A,B',C⟩

end
end EulerBlowup
