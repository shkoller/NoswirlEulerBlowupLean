import EulerBlowup.GreenVirial
import EulerBlowup.MovingStrain

/-! The radial kinetic term and the clock-weighted exterior linear variation. -/
namespace EulerBlowup
open Set Filter MeasureTheory MeasureTheory.Measure
noncomputable section
local notation "Plane" => ℝ × ℝ
local notation "Upper" => SProd.sprod (Ioi (0:ℝ)) (Ioi (0:ℝ))

/-- The radial kinetic integral can be evaluated over all positive meridional labels.
The factor multiplying the square on the label side is the initial radius. -/
theorem euler_radial_kinetic_change_variables {α b s : ℝ} {I : Set ℝ} {u₀ : Space → Space}
    {u : Space → ℝ → Space} {p : Space → ℝ → ℝ} {φ : Plane → ℝ → Plane}
    (he : ClassicalEulerOn α I u₀ u p) (hn : NoSwirlOn I u) (hf : IsMeridionalFlowOn I u φ)
    (hI : Icc 0 b ⊆ I) (hs : s ∈ Icc 0 b)
    (hplane : ∀ t ∈ Icc 0 b, ∀ r : ℝ, u (meridionalEmbedding (r,0)) t 2 = 0)
    (W : Space → Space) :
    (∫ x in Upper, x.1 * (W (meridionalEmbedding x) 0)^2) =
      ∫ Y in Upper, |W (meridionalEmbedding (φ Y s)) 0|^2 * Y.1 := by
  let g := fun x : Plane => x.1 * (W (meridionalEmbedding x) 0)^2
  letI : (volume : Measure Plane).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  have hUpper : MeasurableSet (Upper : Set Plane) := measurableSet_Ioi.prod measurableSet_Ioi
  have hsub : Icc 0 s ⊆ Icc 0 b := Icc_subset_Icc_right hs.2
  have hquad := (meridionalFlow_image he hn hf hs.1 (hsub.trans hI)
    (fun t ht => hplane t (hsub ht))).2.2
  have hchange := integral_image_eq_integral_abs_det_fderiv_smul volume hUpper
    (fun Y _ => ((hf.2.1 s (hI hs)).differentiable one_ne_zero Y).hasFDerivAt.hasFDerivWithinAt)
    hquad.injOn g
  rw [hquad.image_eq] at hchange
  rw [hchange]
  apply setIntegral_congr_fun hUpper
  intro Y hY
  have hJ := euler_meridional_volume he hn hf hI Y hs
  have hdet : 0 < LinearMap.det (fderiv ℝ (φ · s) Y).toLinearMap :=
    pos_of_mul_pos_right (hJ ▸ hY.1) (hquad.mapsTo hY).1.le
  simp only [smul_eq_mul, abs_of_pos hdet, g, sq_abs]
  calc
    _ = ((φ Y s).1 * LinearMap.det (fderiv ℝ (φ · s) Y).toLinearMap) *
        (W (meridionalEmbedding (φ Y s)) 0)^2 := by ring
    _ = _ := by rw [hJ, mul_comm]

/-- At a fixed time the exterior half-strain and its complementary interior part
sum to the total coarser half-strain. -/
theorem coarseHalfStrain_partition {α : ℝ} (χ : RingCutoff) (hp : 0 < α)
    (hα : α < 1/3) (n : ℕ) {φ : Plane → ℝ → Plane} {s : ℝ} {D : ℝ → Set Plane}
    (hD : MeasurableSet (D s)) (hc : Continuous (φ · s))
    (hpos : ∀ i, ∀ Y ∈ upperRing α χ i, 0 < (φ Y s).2) :
    coarseHalfStrain α χ φ n D s + coarseHalfStrain α χ φ n (fun t => (D t)ᶜ) s =
      -(∑ i ∈ Finset.range n, labelStrain (ringMeasure α χ) φ i s)/2 := by
  unfold coarseHalfStrain
  rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  have hi := transportedRing_label_kernel_integrable χ hp hα i hc.continuousOn (hpos i)
  rw [integral_add_compl hD (by
    simpa only [halfAxialKernel_eq_axialKernel, div_eq_mul_inv] using hi.mul_const ((2:ℝ)⁻¹))]
  simp only [halfAxialKernel_eq_axialKernel, integral_div, labelStrain, neg_neg]

/-- The full clock derivative and the two-label exterior linear variation leave
the interior strain and a radial kinetic term, both with nonpositive signs. -/
theorem euler_ring_clock_weighted_exterior_linear {α b s : ℝ} (χ : RingCutoff) (hp : 0 < α)
    (hα : α < 1/3) (n : ℕ) {I : Set ℝ} {u₀ : Space → Space}
    {u : Space → ℝ → Space} {p : Space → ℝ → ℝ} {φ : Plane → ℝ → Plane}
    (he : ClassicalEulerOn α I u₀ u p) (hn : NoSwirlOn I u) (hf : IsMeridionalFlowOn I u φ)
    (hI : Icc 0 b ⊆ I) (hs : s ∈ Icc 0 b) {q : ℝ → ℝ → ℝ → ℝ}
    (hrep : ∀ t ∈ Icc 0 b, (u · t) = fun x => (4*Real.pi)⁻¹ • ∫ y, biotIntegrand (azimuthalVorticity (q t)) x y)
    (hq : ∀ t ∈ Icc 0 b, Continuous (azimuthalVorticity (q t)) ∧
      HasCompactSupport (azimuthalVorticity (q t)) ∧ ∀ r z, q t r (-z) = -q t r z)
    (ht : ∀ Y ∈ upperRing α χ n, q s (φ Y s).1 (φ Y s).2 =
      (φ Y s).1/Y.1*initialVorticity α χ Y.1 Y.2) (ρ : ℝ → ℝ) :
    let μ := ringMeasure α χ n
    let E := ringGreenEnergy μ φ s
    let W := labelStrain (ringMeasure α χ) φ
    let J := ringClock W n
    let D := fun t => {Y | ρ t ≤ meridionalRadius (φ Y t)}
    let a := coarseHalfStrain α χ φ n D s
    let aIn := coarseHalfStrain α χ φ n (fun t => (D t)ᶜ) s
    let V := fun x : Plane => (a*x.1,-2*a*x.2)
    let uRing := transportedRingVelocity α χ (φ · s) (q s) n
    let K := ∫ Y in Upper, |uRing (meridionalEmbedding (φ Y s)) 0|^2 * Y.1
    let dJ := 2*(∑ i ∈ Finset.range n, W i s)*J s^4
    let F := J s^4*(2*Real.pi*(∫ Y, ∫ Z,
      greenSpatialD (φ Y s) (φ Z s) (V (φ Y s)) +
        greenSpatialD (φ Z s) (φ Y s) (V (φ Z s)) ∂μ ∂μ)) + dJ*E
    HasDerivWithinAt (fun t => J t^4) dJ (Icc 0 b) s ∧
      F = -4*aIn*(J s^4*E)-12*Real.pi*J s^4*a*K ∧ F ≤ 0 := by
  dsimp only
  let μ := ringMeasure α χ n
  let E := ringGreenEnergy μ φ s
  let W := labelStrain (ringMeasure α χ) φ
  let J := ringClock W n
  let D := fun t => {Y | ρ t ≤ meridionalRadius (φ Y t)}
  let a := coarseHalfStrain α χ φ n D s
  let aIn := coarseHalfStrain α χ φ n (fun t => (D t)ᶜ) s
  let V := fun x : Plane => (a*x.1,-2*a*x.2)
  let A := fun x : Plane => (x.1,-2*x.2)
  let uRing := transportedRingVelocity α χ (φ · s) (q s) n
  let K := ∫ Y in Upper, |uRing (meridionalEmbedding (φ Y s)) 0|^2 * Y.1
  let dJ := 2*(∑ i ∈ Finset.range n, W i s)*J s^4
  let F := J s^4*(2*Real.pi*(∫ Y, ∫ Z,
    greenSpatialD (φ Y s) (φ Z s) (V (φ Y s)) +
      greenSpatialD (φ Z s) (φ Y s) (V (φ Z s)) ∂μ ∂μ)) + dJ*E
  change HasDerivWithinAt (fun t => J t^4) dJ (Icc 0 b) s ∧
    F = -4*aIn*(J s^4*E)-12*Real.pi*J s^4*a*K ∧ F ≤ 0
  have hplane (t : ℝ) (hti : t ∈ Icc 0 b) (r : ℝ) : u (meridionalEmbedding (r,0)) t 2 = 0 := by
    change (u · t) _ 2 = 0
    rw [hrep t hti]
    obtain ⟨hqc,hqsp,hqo⟩ := hq t hti
    exact biotSavart_equatorial_zero hqc hqsp hqo r
  have hpos (Y : Plane) (hR : 0 < Y.1) (hZ : 0 < Y.2) (t : ℝ) (hti : t ∈ Icc 0 b) :
      φ Y t ∈ (Upper : Set Plane) :=
    meridionalFlow_positive_quadrant he hn hf hI hplane hti hR hZ
  have hcont (i : ℕ) : ContinuousOn (W i) (Icc 0 b) :=
    (labelStrain_continuousOn_interval χ hp hα i (meridionalFlow_joint_continuous he hf hI)
      (fun Y hR hZ t hti => (hpos Y hR hZ t hti).2)).2
  have hJ := ((HasDerivWithinAt.fun_sum (u := Finset.range n) fun i _ =>
    derivative_of_primitive_on_slab hs (hcont i)).div_const 2).exp
  have hpow : HasDerivWithinAt (fun t => J t^4) dJ (Icc 0 b) s := by
    convert hJ.pow 4 using 1
    dsimp only [dJ, J, ringClock]
    ring
  have hφ := (hf.2.1 s (hI hs)).continuous
  have hD : MeasurableSet (D s) := measurableSet_le measurable_const
    (continuous_meridionalRadius.comp hφ).measurable
  have hposRing (i : ℕ) (Y : Plane) (hY : Y ∈ upperRing α χ i) := hpos Y hY.1 hY.2.1 s hs
  have hsplit : a+aIn = -(∑ i ∈ Finset.range n, W i s)/2 :=
    coarseHalfStrain_partition χ hp hα n hD hφ (fun i Y hY => (hposRing i Y hY).2)
  have ha : 0 ≤ a := (coarseHalfStrain_bounds χ hp hα n φ D s hφ
    (fun i Y hY => (hposRing i Y hY).2)).1
  have haIn : 0 ≤ aIn := (coarseHalfStrain_bounds χ hp hα n φ (fun t => (D t)ᶜ) s hφ
    (fun i Y hY => (hposRing i Y hY).2)).1
  have hK : 0 ≤ K := setIntegral_nonneg (measurableSet_Ioi.prod measurableSet_Ioi)
    (fun Y hY => mul_nonneg (sq_nonneg _) hY.1.le)
  have hE : 0 ≤ E := by
    letI : IsFiniteMeasure μ := ringMeasure_isFiniteMeasure α χ n hp hα
    obtain ⟨C,hC⟩ := ringMeasure_le_smul_volume χ n hp hα
    obtain ⟨_,hinj,_⟩ := meridionalFlow_image he hn hf hs.1
      ((Icc_subset_Icc_right hs.2).trans hI) (fun t ht => hplane t (Icc_subset_Icc_right hs.2 ht))
    have hμ := ringMeasure_ae_mem_upperRing α χ n
    have hG : ∀ᵐ P : Plane × Plane ∂μ.prod μ, 0 ≤ meridionalGreen (φ P.1 s) (φ P.2 s) := by
      filter_upwards [quasiMeasurePreserving_fst.ae hμ, quasiMeasurePreserving_snd.ae hμ,
        ae_label_pair_ne hC] with P h₁ h₂ hne
      obtain ⟨hr,hz⟩ := hposRing n P.1 h₁
      obtain ⟨hr',hz'⟩ := hposRing n P.2 h₂
      exact (meridionalGreen_pos hr hz hr' hz' (fun eq => hne (hinj eq))).le
    exact mul_nonneg (by positivity) (integral_nonneg_of_ae ((ae_ae_of_ae_prod hG).mono
      (fun _ hY => integral_nonneg_of_ae hY)))
  have hlinear := (euler_ring_coulomb_linear χ hp hα n he hn hf hI hs hrep hq ht).2.1
  change 2*Real.pi*(∫ Y, ∫ Z, greenSpatialD (φ Y s) (φ Z s) (A (φ Y s)) +
    greenSpatialD (φ Z s) (φ Y s) (A (φ Z s)) ∂μ ∂μ) =
      4*E-12*Real.pi*(∫ x in Upper, x.1*(uRing (meridionalEmbedding x) 0)^2) at hlinear
  rw [euler_radial_kinetic_change_variables he hn hf hI hs hplane uRing] at hlinear
  have hV (x : Plane) : V x = a • A x := by
    apply Prod.ext
    · rfl
    · change -2*a*x.2 = a*(-2*x.2)
      ring
  have hF : F = -4*aIn*(J s^4*E)-12*Real.pi*J s^4*a*K := by
    have hsign : 2*(∑ i ∈ Finset.range n, W i s) = -4*(a+aIn) := by linarith
    have hexterior : 2*Real.pi*(∫ Y, ∫ Z, greenSpatialD (φ Y s) (φ Z s) (V (φ Y s)) +
        greenSpatialD (φ Z s) (φ Y s) (V (φ Z s)) ∂μ ∂μ) = a*(4*E-12*Real.pi*K) := by
      simp only [hV, map_smul, smul_eq_mul, ← mul_add, integral_const_mul]
      linear_combination a * hlinear
    dsimp only [F, dJ]
    rw [hexterior, hsign]
    ring
  exact ⟨hpow, hF, hF.le.trans (sub_nonpos.mpr (by
    exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) (mul_nonneg (pow_nonneg (ringClock_pos ..).le _) hE)).trans
      (by positivity)))⟩

end
end EulerBlowup
