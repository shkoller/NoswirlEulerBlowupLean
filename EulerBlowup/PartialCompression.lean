import EulerBlowup.TransportedRing
import EulerBlowup.AxialCompression

/-! Comparison of the full axial strain with the strain of finitely many vortex rings. -/
namespace EulerBlowup
open Set MeasureTheory Filter
noncomputable section
local notation "Plane" => ℝ × ℝ
local notation "Q" => SProd.sprod (Ioi (0:ℝ)) (Ioi (0:ℝ))

/-- Absolute convergence in the upper meridional quadrant follows from the
Cartesian Biot–Savart integrability at the axis. -/
theorem integrableOn_axial_quadrant {q : ℝ → ℝ → ℝ} {α H : ℝ}
    (hm : Measurable (Function.uncurry q)) (hc : Continuous (azimuthalVorticity q))
    (hs : HasCompactSupport (azimuthalVorticity q)) (hα : 0 < α) (hH : 0 ≤ H)
    (hh : ∀ x y, ‖azimuthalVorticity q x - azimuthalVorticity q y‖ ≤ H*‖x-y‖^α) :
    IntegrableOn (fun x : Plane => axialKernel x.1 x.2 * q x.1 x.2) Q := by
  let f := fun r z : ℝ => z * (r^2+z^2)^(-5/2:ℝ) * (r*q r z)
  have hfm : Measurable (Function.uncurry f) :=
    (measurable_snd.mul (((measurable_fst.pow_const 2).add
      (measurable_snd.pow_const 2)).pow_const _)).mul (measurable_fst.mul hm)
  have hi := integrable_azimuthalBiotSavart_density hc hs hα hH hh
  have hrad (x : Space) : (cylindricalRadius x^2 + x 2^2)^(-5/2:ℝ) = ‖x‖^(-5:ℝ) := by
    have hsq : cylindricalRadius x^2 + x 2^2 = ‖x‖^2 := by
      simp [cylindricalRadius,Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _)),
        EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    rw [hsq, ← Real.rpow_natCast_mul (norm_nonneg x)]
    norm_num
  have hf : Integrable (fun x : Space => f (cylindricalRadius x) (x 2)) := by
    simpa only [f,hrad] using hi
  have hstrip := (integrable_cylindricalRadius_height hfm hf).const_mul 3
  rw [IntegrableOn,Measure.volume_eq_prod,← Measure.prod_restrict]
  have hsub := hstrip.integrableOn (s := (univ : Set ℝ) ×ˢ Ioi (0:ℝ))
  rw [IntegrableOn,← Measure.prod_restrict,Measure.restrict_univ] at hsub
  apply hsub.congr
  filter_upwards with x
  dsimp [axialKernel,f]
  rw [show (-5/2:ℝ) = -(5/2) by norm_num,Real.rpow_neg (by positivity)]
  ring

/-- The integral over the complement of the transported images has nonpositive sign.
The estimate includes the empty family, which gives the sign of the full axial strain. -/
theorem axial_strain_le_sum_labelStrain {α : ℝ} (χ : RingCutoff) (hp : 0 < α) (hα : α < 1/3)
    {φ : Plane → ℝ → Plane} (s : ℝ) {q : ℝ → ℝ → ℝ}
    (hi : IntegrableOn (fun x : Plane => axialKernel x.1 x.2 * q x.1 x.2) Q)
    (hsign : ∀ x : Plane, x ∈ Q → q x.1 x.2 ≤ 0)
    (hc : Continuous (φ · s)) (hinj : Function.Injective (φ · s))
    (hupper : MapsTo (φ · s) Q Q)
    (hd : ∀ n Y, Y ∈ upperRing α χ n → DifferentiableAt ℝ (φ · s) Y)
    (hj : ∀ n Y, Y ∈ upperRing α χ n →
      (φ Y s).1 * LinearMap.det (fderiv ℝ (φ · s) Y).toLinearMap = Y.1)
    (hw : ∀ n Y, Y ∈ upperRing α χ n →
      q (φ Y s).1 (φ Y s).2 = (φ Y s).1 / Y.1 * initialVorticity α χ Y.1 Y.2) (k : ℕ) :
    (∫ z in Ioi (0:ℝ), ∫ r in Ioi (0:ℝ), axialKernel r z * q r z) ≤
      ∑ i ∈ Finset.range k, labelStrain (ringMeasure α χ) φ i s := by
  let f := fun x : Plane => axialKernel x.1 x.2 * q x.1 x.2
  let A := fun i => (φ · s) '' upperRing α χ i
  have sub (i : ℕ) : A i ⊆ Q := by rintro _ ⟨y,hy,rfl⟩; exact hupper ⟨hy.1,hy.2.1⟩
  have hm (i : ℕ) : MeasurableSet (A i) :=
    (hc.measurableEmbedding hinj).measurableSet_image.mpr (measurableSet_upperRing ..)
  have eqi (i : ℕ) : labelStrain (ringMeasure α χ) φ i s = ∫ x in A i, f x :=
    labelStrain_eq_current_integral χ hp hα i φ s (hd i) hinj.injOn
      (fun _ hy => (hupper ⟨hy.1,hy.2.1⟩).1) (hj i) (hw i)
  have hneg : 0 ≤ᵐ[volume.restrict Q] (fun x => -f x) := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure Plane)) (measurableSet_Ioi.prod measurableSet_Ioi)] with x hx
    have hz : 0 ≤ x.2 := le_of_lt hx.2
    exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (by dsimp [axialKernel]; positivity) (hsign x hx))
  have hsub : (⋃ i ∈ Finset.range k, A i) ⊆ Q := iUnion₂_subset fun i _ => sub i
  have hle := setIntegral_mono_set (s := ⋃ i ∈ Finset.range k, A i) (f := fun x => -f x) hi.neg hneg
    (Eventually.of_forall (fun x hx => hsub hx))
  simp only [integral_neg,neg_le_neg_iff] at hle
  have hu := integral_biUnion_finset (f := f) (Finset.range k) (fun i _ => hm i)
    (fun i _ j _ hij => disjoint_image_of_injective hinj (upperRing_pairwiseDisjoint α χ hp hα hij))
    (fun i _ => hi.mono_set (sub i))
  rw [hu] at hle
  simp_rw [eqi]
  convert hle using 1
  rw [IntegrableOn,Measure.volume_eq_prod,← Measure.prod_restrict] at hi
  rw [Measure.volume_eq_prod,← Measure.prod_restrict,integral_prod_symm f hi]


/-- Countable additivity on the disjoint transported rings gives the full
axial strain. Vorticity transport makes the integrand zero elsewhere. -/
theorem axial_strain_hasSum_labelStrain {α : ℝ} (χ : RingCutoff) (hp : 0 < α) (hα : α < 1/3)
    {φ : Plane → ℝ → Plane} (s : ℝ) {q : ℝ → ℝ → ℝ}
    (hi : IntegrableOn (fun x : Plane => axialKernel x.1 x.2 * q x.1 x.2) Q)
    (hc : Continuous (φ · s)) (hinj : Function.Injective (φ · s)) (hb : BijOn (φ · s) Q Q)
    (hd : ∀ Y ∈ Q, DifferentiableAt ℝ (φ · s) Y)
    (hj : ∀ Y ∈ Q, (φ Y s).1 * LinearMap.det (fderiv ℝ (φ · s) Y).toLinearMap = Y.1)
    (ht : ∀ Y ∈ Q, q (φ Y s).1 (φ Y s).2 = (φ Y s).1 / Y.1 * initialVorticity α χ Y.1 Y.2) :
    HasSum (fun i => labelStrain (ringMeasure α χ) φ i s)
      (∫ z in Ioi (0:ℝ), ∫ r in Ioi (0:ℝ), axialKernel r z * q r z) := by
  let f := fun x : Plane => axialKernel x.1 x.2 * q x.1 x.2
  let A := fun i => (φ · s) '' upperRing α χ i
  have sub (i : ℕ) : A i ⊆ Q := by rintro _ ⟨y,hy,rfl⟩; exact hb.mapsTo ⟨hy.1,hy.2.1⟩
  have hm (i : ℕ) : MeasurableSet (A i) :=
    (hc.measurableEmbedding hinj).measurableSet_image.mpr (measurableSet_upperRing ..)
  have hdis : Pairwise (fun i j => Disjoint (A i) (A j)) :=
    fun i j hij => disjoint_image_of_injective hinj (upperRing_pairwiseDisjoint α χ hp hα hij)
  have eqi (i : ℕ) : labelStrain (ringMeasure α χ) φ i s = ∫ x in A i, f x :=
    labelStrain_eq_current_integral χ hp hα i φ s (fun y hy => hd y ⟨hy.1,hy.2.1⟩) hinj.injOn
      (fun _ hy => (hb.mapsTo ⟨hy.1,hy.2.1⟩).1) (fun y hy => hj y ⟨hy.1,hy.2.1⟩) (fun y hy => ht y ⟨hy.1,hy.2.1⟩)
  have hu : ⋃ i, A i ⊆ Q := iUnion_subset sub
  have hz (x : Plane) (hx : x ∈ Q \ (⋃ i, A i)) : f x = 0 := by
    obtain ⟨y,hy,rfl⟩ := hb.surjOn hx.1
    have hnone (i : ℕ) (hY : y ∈ upperRing α χ i) := hx.2 (mem_iUnion.mpr ⟨i,mem_image_of_mem _ hY⟩)
    simp [f,ht y hy,initialVorticity_of_pos α χ hy.1 hy.2,upperVorticity,
      (ringTerms_hasSum_off_upperRings hy.1 hy.2 hnone).tsum_eq]
  have hh := hasSum_integral_iUnion hm hdis (hi.mono_set hu)
  simp_rw [eqi]
  rw [← setIntegral_eq_of_subset_of_forall_diff_eq_zero (measurableSet_Ioi.prod measurableSet_Ioi) hu hz] at hh
  convert hh using 1
  rw [IntegrableOn,Measure.volume_eq_prod,← Measure.prod_restrict] at hi
  rw [Measure.volume_eq_prod,← Measure.prod_restrict,integral_prod_symm f hi]

end
end EulerBlowup
