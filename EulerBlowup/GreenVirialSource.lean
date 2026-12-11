import EulerBlowup.GreenPairEvolution
import EulerBlowup.InitialVelocityRegularity
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-! Regularity and recovery for the isolated reflected vorticity on a fixed slice. -/
namespace EulerBlowup
open Set Filter MeasureTheory ContinuousLinearMap
open scoped Topology ContDiff NNReal
noncomputable section
local notation "Plane" => ℝ × ℝ
local notation "Upper" => SProd.sprod (Ioi (0:ℝ)) (Ioi (0:ℝ))

def isolatedRingAmplitude (B : Set Plane) (q : ℝ → ℝ → ℝ) (r z : ℝ) : ℝ :=
  B.indicator (fun p => q p.1 z) (r,|z|)

@[simp] theorem isolatedRingAmplitude_odd {B : Set Plane} {q : ℝ → ℝ → ℝ}
    (ho : ∀ r z, q r (-z) = -q r z) (r z : ℝ) :
    isolatedRingAmplitude B q r (-z) = -isolatedRingAmplitude B q r z := by
  by_cases h : (r,|z|) ∈ B <;> simp [isolatedRingAmplitude,abs_neg,h,ho]

private theorem isolatedRingAmplitude_eq_of_mem {B : Set Plane} {q : ℝ → ℝ → ℝ}
    {p : Plane} (hp : p ∈ B) (hz : 0 < p.2) :
    isolatedRingAmplitude B q p.1 p.2 = q p.1 p.2 := by
  simp [isolatedRingAmplitude,abs_of_pos hz,hp]

private theorem virial_single_profile_zero_off {α : ℝ} (χ : RingCutoff) (n : ℕ) {Y : Plane} (hY : Y ∈ Upper) (hn : Y ∉ upperRing α χ n) :
    χ.toFun (Y.1/initialR α n) * χ.toFun (Y.2/initialZ α n) = 0 := by
  by_contra h
  obtain ⟨hr,hz⟩ := mul_ne_zero_iff.mp h
  exact hn ⟨hY.1,hY.2,subset_tsupport _ hr,subset_tsupport _ hz⟩

theorem contDiffAt_isolatedRingAmplitude_upper {α : ℝ} (χ : RingCutoff) (hp : 0 < α)
    (hα : α < 1/3) (n : ℕ) {φ : Plane → Plane} {q : ℝ → ℝ → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hinj : Function.Injective φ)
    (hj : ∀ Y ∈ upperRing α χ n, (φ Y).1*LinearMap.det (fderiv ℝ φ Y).toLinearMap = Y.1)
    (ht : ∀ Y ∈ upperRing α χ n, q (φ Y).1 (φ Y).2 =
      (φ Y).1/Y.1*initialVorticity α χ Y.1 Y.2)
    {x : Plane} (hx : x ∈ Upper) :
    ContDiffAt ℝ 1 (Function.uncurry (isolatedRingAmplitude (φ '' upperRing α χ n) q)) x := by
  let A := upperRing α χ n
  let B := φ '' A
  have hB : IsCompact B := (isCompact_upperRing χ n hp hα).image hφ.continuous
  have hUpper : IsOpen (Upper : Set Plane) := isOpen_Ioi.prod isOpen_Ioi
  by_cases hmem : x ∈ B
  · obtain ⟨Y,hY,rfl⟩ := hmem
    have hJ : LinearMap.det (fderiv ℝ φ Y).toLinearMap ≠ 0 := by
      intro h
      have hh := hj Y hY
      rw [h, mul_zero] at hh
      exact hY.1.ne' hh.symm
    let L := (fderiv ℝ φ Y).toLinearMap
    obtain ⟨unit,hunit⟩ := (LinearMap.isUnit_iff_isUnit_det L).mpr (isUnit_iff_ne_zero.mpr hJ)
    let E : Plane ≃L[ℝ] Plane := (LinearEquiv.ofLinear
      (unit : Plane →ₗ[ℝ] Plane) (↑unit⁻¹ : Plane →ₗ[ℝ] Plane)
      (show (unit : Plane →ₗ[ℝ] Plane)*(↑unit⁻¹ : Plane →ₗ[ℝ] Plane) = 1 from unit.mul_inv)
      (show (↑unit⁻¹ : Plane →ₗ[ℝ] Plane)*(unit : Plane →ₗ[ℝ] Plane) = 1 from unit.inv_mul)).toContinuousLinearEquiv
    have hE : (E : Plane →L[ℝ] Plane) = fderiv ℝ φ Y := by
      apply ContinuousLinearMap.ext
      intro v
      exact congrArg (fun T : Plane →ₗ[ℝ] Plane => T v) hunit
    have hd : HasFDerivAt φ (E : Plane →L[ℝ] Plane) Y := hE ▸ (hφ.differentiable one_ne_zero Y).hasFDerivAt
    let G := hφ.contDiffAt.localInverse hd one_ne_zero
    have hG : ContDiffAt ℝ 1 G (φ Y) := hφ.contDiffAt.to_localInverse hd one_ne_zero
    have hgY : G (φ Y) = Y := hφ.contDiffAt.localInverse_apply_image hd one_ne_zero
    have hright : ∀ᶠ x in 𝓝 (φ Y), φ (G x) = x :=
      (hφ.contDiffAt.hasStrictFDerivAt' hd one_ne_zero).eventually_right_inverse
    have hGpos : ∀ᶠ x in 𝓝 (φ Y), G x ∈ Upper := by
      refine hG.continuousAt.eventually ?_
      rw [hgY]
      exact hUpper.mem_nhds ⟨hY.1,hY.2.1⟩
    let P := fun p : Plane => -(p.1^α * χ.toFun (p.1/initialR α n) * χ.toFun (p.2/initialZ α n))
    have hP : ContDiffAt ℝ 1 P Y := by
      unfold P
      refine (((contDiff_fst.contDiffAt.rpow_const_of_ne hY.1.ne').mul ?_).mul ?_).neg
      · exact (χ.smooth.of_le (by simp)).contDiffAt.comp _ (contDiff_fst.contDiffAt.div_const _)
      · exact (χ.smooth.of_le (by simp)).contDiffAt.comp _ (contDiff_snd.contDiffAt.div_const _)
    have hP' : ContDiffAt ℝ 1 (fun x : Plane => x.1/(G x).1*P (G x)) (φ Y) :=
      (contDiff_fst.contDiffAt.div hG.fst (by rw [hgY]; exact hY.1.ne')).mul
        ((hgY.symm ▸ hP).comp _ hG)
    refine hP'.congr_of_eventuallyEq ?_
    filter_upwards [hright,hGpos,hUpper.mem_nhds hx] with p hp' hGp hpP
    have hmem' : p ∈ B ↔ G p ∈ A := by
      constructor
      · rintro ⟨Z,hZ,hZp⟩
        exact hinj (hZp.trans hp'.symm) ▸ hZ
      · exact fun h => ⟨G p,h,hp'⟩
    by_cases h : G p ∈ A
    · rw [Function.uncurry_apply_pair]
      have hz := show 0 < p.2 from hpP.2
      rw [isolatedRingAmplitude_eq_of_mem (hmem'.2 h) hz]
      conv_lhs => rw [← hp']
      rw [ht (G p) h]
      have he : initialVorticity α χ (G p).1 (G p).2 = P (G p) := by
        have hh := initialVorticity_on_upperRing hp hα (R := (G p).1) (Z := (G p).2) h
        dsimp only [P]
        rw [hh]
        ring
      rw [he,hp']
    · have hzero := virial_single_profile_zero_off χ n hGp h
      have hPzero : P (G p) = 0 := by unfold P; rw [mul_assoc,hzero,mul_zero,neg_zero]
      have hpB : p ∉ B := fun hh => h (hmem'.1 hh)
      change B.indicator (fun z => q z.1 p.2) (p.1,|p.2|) = _
      have hh : (p.1,|p.2|) ∉ B := by rwa [abs_of_pos (show 0 < p.2 from hpP.2)]
      rw [indicator_of_notMem hh,hPzero,mul_zero]
  · apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [hB.isClosed.isOpen_compl.mem_nhds hmem,hUpper.mem_nhds hx] with p hpB hp
    change B.indicator (fun z => q z.1 p.2) (p.1,|p.2|) = 0
    have hh : (p.1,|p.2|) ∉ B := by rwa [abs_of_pos (show 0 < p.2 from hp.2)]
    exact indicator_of_notMem hh _

/-- The actual isolated Cartesian vorticity is C¹. The transport of a
single smooth cutoff function handles the edge of the moving ring. -/
theorem transported_isolatedRing_source_contDiff {α : ℝ} (χ : RingCutoff) (hp : 0 < α)
    (hα : α < 1/3) (n : ℕ) {φ : Plane → Plane} {q : ℝ → ℝ → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hinj : Function.Injective φ)
    (hpos : ∀ Y ∈ upperRing α χ n, φ Y ∈ Upper)
    (hj : ∀ Y ∈ upperRing α χ n, (φ Y).1*LinearMap.det (fderiv ℝ φ Y).toLinearMap = Y.1)
    (ht : ∀ Y ∈ upperRing α χ n, q (φ Y).1 (φ Y).2 =
      (φ Y).1/Y.1*initialVorticity α χ Y.1 Y.2)
    (ho : ∀ r z, q r (-z) = -q r z) :
    let B := φ '' upperRing α χ n
    let w := azimuthalVorticity (isolatedRingAmplitude B q)
    ContDiff ℝ 1 w ∧ HasCompactSupport w := by
  let B := φ '' upperRing α χ n
  let S := reflectedCylindricalRing B
  let w := azimuthalVorticity (isolatedRingAmplitude B q)
  let Q := Function.uncurry (isolatedRingAmplitude B q)
  have hB := (isCompact_upperRing χ n hp hα).image hφ.continuous
  have hS : IsCompact S := isCompact_reflectedCylindricalRing hB
  have hsupport : Function.support w ⊆ S := by
    intro x hx
    by_contra hn
    have hn' : (cylindricalRadius x,|x 2|) ∉ B := hn
    exact hx (by simp [w,azimuthalVorticity,isolatedRingAmplitude,hn'])
  refine ⟨contDiff_iff_contDiffAt.mpr fun x => ?_, HasCompactSupport.of_support_subset_isCompact hS hsupport⟩
  by_cases hx : x ∈ S
  · obtain ⟨Y,hY,hYe⟩ := hx
    have hR : (φ Y).1 = cylindricalRadius x := congrArg Prod.fst hYe
    have hZ : (φ Y).2 = |x 2| := congrArg Prod.snd hYe
    have hrad : 0 < cylindricalRadius x := hR ▸ (hpos Y hY).1
    have hz : x 2 ≠ 0 := abs_pos.mp (hZ ▸ (hpos Y hY).2)
    have hcoord (i : Fin 3) : ContDiff ℝ 1 (fun y : Space => y i) := contDiff_piLp_apply 2
    have hs : x 0^2+x 1^2 ≠ 0 := by intro h; simp [cylindricalRadius,h] at hrad
    have hr : ContDiffAt ℝ 1 cylindricalRadius x :=
      (((hcoord 0).pow 2).add ((hcoord 1).pow 2)).contDiffAt.sqrt hs
    have hang : ContDiff ℝ 1 (fun y : Space => (WithLp.toLp 2 ![-y 1,y 0,0] : Space)) := by
      apply contDiff_piLp' 2
      intro i
      fin_cases i
      · exact (hcoord 1).neg
      · exact hcoord 0
      · exact contDiff_const
    have hlocal (p : Plane) (hpp : p ∈ Upper) : ContDiffAt ℝ 1 Q p :=
      contDiffAt_isolatedRingAmplitude_upper χ hp hα n hφ hinj hj ht hpp
    have hval : ContDiffAt ℝ 1 (fun y : Space => Q (cylindricalRadius y,y 2)) x := by
      rcases lt_or_gt_of_ne hz with hneg | hposz
      · have hn := hlocal (cylindricalRadius x,-x 2) ⟨hrad,neg_pos.mpr hneg⟩
        have hnegQ := (hn.comp x (hr.prodMk (hcoord 2).contDiffAt.neg)).neg
        apply hnegQ.congr_of_eventuallyEq
        exact Eventually.of_forall fun y => by simp [Q,isolatedRingAmplitude_odd ho]
      · exact (hlocal (cylindricalRadius x,x 2) ⟨hrad,hposz⟩).comp x (hr.prodMk (hcoord 2).contDiffAt)
    exact (hval.div hr hrad.ne').smul hang.contDiffAt
  · apply (contDiffAt_const (c := (0:Space))).congr_of_eventuallyEq
    filter_upwards [hS.isClosed.isOpen_compl.mem_nhds hx] with y hy
    exact Function.notMem_support.mp (fun hh => hy (hsupport hh))

/-- The isolated amplitude induces the same velocity as restricting the full
Cartesian vorticity integral to the two reflected material rings. -/
theorem transportedRingVelocity_eq_isolated {α : ℝ} (χ : RingCutoff) (hp : 0 < α)
    (hα : α < 1/3) (n : ℕ) {φ : Plane → Plane} {q : ℝ → ℝ → ℝ}
    (hφ : Continuous φ) :
    transportedRingVelocity α χ φ q n = fun x : Space => (4*Real.pi)⁻¹ •
      ∫ y, biotIntegrand (azimuthalVorticity (isolatedRingAmplitude (φ '' upperRing α χ n) q)) x y := by
  let B := φ '' upperRing α χ n
  let S := reflectedCylindricalRing B
  have hS := isCompact_reflectedCylindricalRing ((isCompact_upperRing χ n hp hα).image hφ)
  funext x
  unfold transportedRingVelocity
  rw [← integral_indicator hS.measurableSet]
  congr 1
  apply integral_congr_ae
  exact Eventually.of_forall fun y => by
    change S.indicator (biotIntegrand (azimuthalVorticity q) x) y =
      biotIntegrand (azimuthalVorticity (isolatedRingAmplitude B q)) x y
    by_cases hy : y ∈ S
    · have h : (cylindricalRadius y,|y 2|) ∈ B := hy
      simp only [indicator_of_mem hy,biotIntegrand,azimuthalVorticity,isolatedRingAmplitude,
        indicator_of_mem h]
    · have h : (cylindricalRadius y,|y 2|) ∉ B := hy
      simp [indicator_of_notMem hy,biotIntegrand,azimuthalVorticity,isolatedRingAmplitude,h,cartesianCross]

private theorem virial_holder_of_contDiff_compact {w : Space → Space} (hc : ContDiff ℝ 1 w)
    (hs : HasCompactSupport w) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y, ‖w x-w y‖ ≤ C*‖x-y‖^(1/2:ℝ) := by
  obtain ⟨A,hA⟩ := hs.exists_bound_of_continuous hc.continuous
  obtain ⟨B,hB⟩ := (hs.fderiv ℝ).exists_bound_of_continuous (hc.continuous_fderiv one_ne_zero)
  have hA₀ : 0 ≤ A := (norm_nonneg _).trans (hA 0)
  have hB₀ : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hl : LipschitzWith ⟨B,hB₀⟩ w := lipschitzWith_of_nnnorm_fderiv_le
    (hc.differentiable one_ne_zero) (fun x => hB x)
  refine ⟨B+2*A,by positivity,fun x y => ?_⟩
  by_cases h : ‖x-y‖ ≤ 1
  · have hpow : ‖x-y‖ ≤ ‖x-y‖^(1/2:ℝ) := by
      by_cases he : x = y
      · simp [he]
      · simpa using Real.rpow_le_rpow_of_exponent_ge (norm_pos_iff.mpr (sub_ne_zero.mpr he)) h
          (by norm_num : (1/2:ℝ) ≤ 1)
    exact (hl.norm_sub_le x y).trans
      (mul_le_mul (by dsimp; linarith) hpow (norm_nonneg _) (by positivity))
  · have hpow : 1 ≤ ‖x-y‖^(1/2:ℝ) := Real.one_le_rpow (le_of_not_ge h) (by norm_num)
    calc
      _ ≤ ‖w x‖ + ‖w y‖ := norm_sub_le ..
      _ ≤ (B+2*A)*1 := by linarith [hA x,hA y]
      _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by positivity)

/-- The Biot–Savart velocity of an compactly supported C¹ vorticity has a
continuous derivative. -/
theorem isolated_biotSavart_contDiff {w : Space → Space} (hc : ContDiff ℝ 1 w)
    (hs : HasCompactSupport w) :
    ContDiff ℝ 1 (fun x : Space => (4*Real.pi)⁻¹ • ∫ y, biotIntegrand w x y) := by
  obtain ⟨C,hC,hh⟩ := virial_holder_of_contDiff_compact hc hs
  exact (biotSavart_holderVelocity (by norm_num : 0 < (1/2:ℝ)) (by norm_num) hc.continuous hs hC hh).1

end
end EulerBlowup
