import EulerBlowup.AxialMean

/-! Time continuity of the vertical self-interaction and differentiation of
the clock-weighted mean with its self-interaction subtracted. -/

namespace EulerBlowup

open Set MeasureTheory MeasureTheory.Measure Filter
open scoped Topology Interval

noncomputable section

local notation "Plane" => ℝ × ℝ

private theorem verticalPair_sq_dist_le_denominator (b : Bool) {x y : Plane}
    (hx : 0 ≤ x.1) (hy : 0 ≤ y.1) (hxz : 0 ≤ x.2) (hyz : 0 ≤ y.2) (θ : ℝ) :
    ‖x-y‖ ^ 2 ≤ verticalPairDenominator b x y θ := by
  have hp : 0 ≤ 2*x.1*y.1*(1-Real.cos θ) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr (Real.cos_le_one _))
  have hd : ‖x-y‖ ^ 2 ≤ verticalPairDenominator false x y θ := by
    refine (norm_plane_sq_le (x-y)).trans ?_
    change (x.1-y.1)^2+(x.2-y.2)^2 ≤ (x.1-y.1)^2 + 2*x.1*y.1*(1-Real.cos θ) + (x.2-y.2)^2
    linarith only [hp]
  cases b
  · exact hd
  · exact hd.trans (by rw [verticalPairDenominator_reflected]; exact le_add_of_nonneg_right (by positivity))

private theorem norm_verticalPairSymmetricKernel_le_inverse {a : ℝ} (ha : 0 < a)
    (b : Bool) {x y : Plane} (hx : 0 ≤ x.1) (hy : 0 ≤ y.1) (hxz : 0 ≤ x.2) (hyz : 0 ≤ y.2)
    (hxy : a ≤ ‖x-y‖) (θ : ℝ) : ‖verticalPairSymmetricKernel b x y θ‖ ≤ a⁻¹ := by
  let D := verticalPairDenominator b x y θ
  have hD : a^2 ≤ D := (pow_le_pow_left₀ ha.le hxy 2).trans
    (verticalPair_sq_dist_le_denominator b hx hy hxz hyz θ)
  have hp : 0 < D := (pow_pos ha 2).trans_le hD
  have hs : a ≤ Real.sqrt D := by simpa only [Real.sqrt_sq ha.le] using Real.sqrt_le_sqrt hD
  have hH : 0 ≤ verticalPairHorizontal x y θ := verticalPairHorizontal_nonneg hx hy θ
  have hHD : verticalPairHorizontal x y θ ≤ D := le_add_of_nonneg_right (sq_nonneg _)
  change ‖verticalPairHorizontal x y θ * (D * Real.sqrt D)⁻¹‖ ≤ a⁻¹
  rw [Real.norm_of_nonneg (mul_nonneg hH (by positivity))]
  calc
    _ ≤ D * (D * Real.sqrt D)⁻¹ := mul_le_mul_of_nonneg_right hHD (by positivity)
    _ = (Real.sqrt D)⁻¹ := by rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ hp.ne', one_mul]
    _ ≤ _ := inv_anti₀ ha hs

private theorem continuousOn_verticalPair_kernel_integral {α : ℝ} (χ : RingCutoff)
    (hp : 0 < α) (hα : α < 1/3) (n : ℕ) {b : ℝ} {φ : Plane → ℝ → Plane}
    (hφ : ContinuousOn (fun q : Plane × ℝ => φ q.1 q.2) (univ ×ˢ Icc 0 b))
    (hpos : ∀ t ∈ Icc 0 b, ∀ y ∈ upperRing α χ n, 0 < (φ y t).1 ∧ 0 < (φ y t).2)
    {c : ℝ} (hc : 0 < c) (hsep : ∀ t ∈ Icc 0 b, ∀ x ∈ upperRing α χ n,
      ∀ y ∈ upperRing α χ n, c*‖x-y‖ ≤ ‖φ x t-φ y t‖) (reflected : Bool) :
    ContinuousOn (fun t => ∫ p : (Plane × Plane) × ℝ,
      verticalPairSymmetricKernel reflected (φ p.1.1 t) (φ p.1.2 t) p.2
      ∂((ringMeasure α χ n).prod (ringMeasure α χ n)).prod verticalPairAngleMeasure) (Icc 0 b) := by
  let μ := ringMeasure α χ n
  let κ := (μ.prod μ).prod verticalPairAngleMeasure
  let A := upperRing α χ n
  let F := fun t (p : (Plane × Plane) × ℝ) =>
    verticalPairSymmetricKernel reflected (φ p.1.1 t) (φ p.1.2 t) p.2
  letI := ringMeasure_isFiniteMeasure α χ n hp hα
  obtain ⟨C, hC⟩ := ringMeasure_le_smul_volume χ n hp hα
  have hA : ∀ᵐ y ∂μ, y ∈ A := ringMeasure_ae_mem_upperRing α χ n
  have hpairs : QuasiMeasurePreserving (Prod.fst : (Plane × Plane) × ℝ → Plane × Plane) κ (μ.prod μ) :=
    quasiMeasurePreserving_fst
  have hx := ((quasiMeasurePreserving_fst (μ := μ) (ν := μ)).comp hpairs).ae hA
  have hy := ((quasiMeasurePreserving_snd (μ := μ) (ν := μ)).comp hpairs).ae hA
  have hne := hpairs.ae (ae_label_pair_ne hC)
  have hcurve (y : Plane) : ContinuousOn (φ y) (Icc 0 b) :=
    hφ.comp (f := fun t : ℝ => (y,t)) (continuous_const.prodMk continuous_id).continuousOn
      (fun _ ht => ⟨mem_univ _,ht⟩)
  have hslice {t : ℝ} (ht : t ∈ Icc 0 b) : Continuous (φ · t) := by
    rw [← continuousOn_univ]
    exact hφ.comp (f := fun y : Plane => (y,t)) (continuous_id.prodMk continuous_const).continuousOn
      (fun _ hy => ⟨hy,ht⟩)
  intro t ht
  have hneighborhood : ∀ᶠ τ in 𝓝[Icc 0 b] t, τ ∈ Icc 0 b := self_mem_nhdsWithin
  apply continuousWithinAt_of_dominated (μ := κ) (F := F)
    (bound := fun p : (Plane × Plane) × ℝ => c⁻¹ * ‖p.1.1-p.1.2‖⁻¹)
  · refine hneighborhood.mono fun τ hτ => ?_
    have hm : Measurable (φ · τ) := (hslice hτ).measurable
    apply Measurable.aestronglyMeasurable
    cases reflected <;> simp [F, verticalPairSymmetricKernel, verticalPairDenominator, verticalPairHorizontal] <;>
      fun_prop
  · refine hneighborhood.mono fun τ hτ => ?_
    filter_upwards [hx, hy, hne] with p hx hy hne
    have hτ' := norm_verticalPairSymmetricKernel_le_inverse
      (mul_pos hc (norm_pos_iff.mpr (sub_ne_zero.mpr hne))) reflected
      (hpos τ hτ _ hx).1.le (hpos τ hτ _ hy).1.le (hpos τ hτ _ hx).2.le (hpos τ hτ _ hy).2.le
      (hsep τ hτ _ hx _ hy) p.2
    simpa only [F, mul_inv] using hτ'
  · exact (((integrable_inverseLabelDistance hC).comp_fst verticalPairAngleMeasure).const_mul c⁻¹)
  · filter_upwards [hx, hy, hne] with p hx hy hne
    have hHt : ContinuousOn (fun τ => verticalPairHorizontal (φ p.1.1 τ) (φ p.1.2 τ) p.2) (Icc 0 b) := by
      have h₁ := hcurve p.1.1
      have h₂ := hcurve p.1.2
      unfold verticalPairHorizontal
      fun_prop
    have hDt : ContinuousOn (fun τ => verticalPairDenominator reflected (φ p.1.1 τ) (φ p.1.2 τ) p.2)
        (Icc 0 b) := by
      have h₁ := hcurve p.1.1
      have h₂ := hcurve p.1.2
      cases reflected <;> simp [verticalPairDenominator] <;> fun_prop
    have hd : 0 < verticalPairDenominator reflected (φ p.1.1 t) (φ p.1.2 t) p.2 := by
      have hdist := (mul_pos hc (norm_pos_iff.mpr (sub_ne_zero.mpr hne))).trans_le (hsep t ht _ hx _ hy)
      exact (pow_pos hdist 2).trans_le (verticalPair_sq_dist_le_denominator reflected
        (hpos t ht _ hx).1.le (hpos t ht _ hy).1.le (hpos t ht _ hx).2.le (hpos t ht _ hy).2.le _)
    exact (hHt t ht).mul (((hDt t ht).mul (hDt t ht).sqrt).inv₀ (mul_pos hd (Real.sqrt_pos.mpr hd)).ne')

/-- The signed mean self-velocity is continuous on a compact slab with
positive transported meridional coordinates and uniform inverse Lipschitz control. -/
theorem verticalPairMean_continuousOn {α : ℝ} (χ : RingCutoff) (hp : 0 < α) (hα : α < 1/3)
    (n : ℕ) {b : ℝ} {φ : Plane → ℝ → Plane}
    (hφ : ContinuousOn (fun q : Plane × ℝ => φ q.1 q.2) (univ ×ˢ Icc 0 b))
    (hpos : ∀ t ∈ Icc 0 b, ∀ y ∈ upperRing α χ n, 0 < (φ y t).1 ∧ 0 < (φ y t).2)
    {c : ℝ} (hc : 0 < c) (hsep : ∀ t ∈ Icc 0 b, ∀ x ∈ upperRing α χ n,
      ∀ y ∈ upperRing α χ n, c*‖x-y‖ ≤ ‖φ x t-φ y t‖) :
    ContinuousOn (fun t => ∫ y, verticalPairVelocity (ringMeasure α χ n) (φ · t) y ∂ringMeasure α χ n)
      (Icc 0 b) := by
  let μ := ringMeasure α χ n
  letI : IsFiniteMeasure μ := ringMeasure_isFiniteMeasure α χ n hp hα
  let κ := (μ.prod μ).prod verticalPairAngleMeasure
  let F := fun (reflected : Bool) t (p : (Plane × Plane) × ℝ) =>
    verticalPairSymmetricKernel reflected (φ p.1.1 t) (φ p.1.2 t) p.2
  have H (reflected : Bool) : ContinuousOn (fun t => ∫ p, F reflected t p ∂κ) (Icc 0 b) :=
    continuousOn_verticalPair_kernel_integral χ hp hα n hφ hpos hc hsep reflected
  apply ((H false).const_mul (-(8*Real.pi)⁻¹)).add ((H true).const_mul (8*Real.pi)⁻¹) |>.congr
  intro t ht
  have hslice : Continuous (φ · t) := by
    rw [← continuousOn_univ]
    exact hφ.comp (f := fun y : Plane => (y,t)) (continuous_id.prodMk continuous_const).continuousOn
      (fun _ hy => ⟨hy,ht⟩)
  obtain ⟨_, hi, heq, _⟩ := verticalPair_symmetrized_ring χ n hp hα hslice (hpos t ht) hc (hsep t ht)
  change (∫ y, verticalPairVelocity μ (φ · t) y ∂μ) =
    -(8*Real.pi)⁻¹ * (∫ p, F false t p ∂κ) + (8*Real.pi)⁻¹ * (∫ p, F true t p ∂κ)
  rw [heq]
  have hI (reflected : Bool) : Integrable (F reflected t) κ := hi reflected
  rw [verticalPair_integral_iterated (hI false), verticalPair_integral_iterated (hI true)]

theorem ringClock_continuousOn_slab {W : ℕ → ℝ → ℝ} {n : ℕ} {b : ℝ}
    (hw : ∀ i < n, ContinuousOn (W i) (Icc 0 b)) : ContinuousOn (ringClock W n) (Icc 0 b) := by
  have hsum : ContinuousOn (fun t => ∑ i ∈ Finset.range n, ∫ s in (0:ℝ)..t, W i s) (Icc 0 b) :=
    continuousOn_finset_sum _ fun i hi t ht =>
      (derivative_of_primitive_on_slab ht (hw i (Finset.mem_range.mp hi))).continuousWithinAt
  exact Real.continuous_exp.comp_continuousOn (hsum.div_const 2)

theorem clockWeightedVerticalPairMean_continuousOn {α : ℝ} (χ : RingCutoff)
    (hp : 0 < α) (hα : α < 1/3) (n : ℕ) {b : ℝ} {φ : Plane → ℝ → Plane}
    (hφ : ContinuousOn (fun q : Plane × ℝ => φ q.1 q.2) (univ ×ˢ Icc 0 b))
    (hpos : ∀ t ∈ Icc 0 b, ∀ y ∈ upperRing α χ n, 0 < (φ y t).1 ∧ 0 < (φ y t).2)
    {c : ℝ} (hc : 0 < c) (hsep : ∀ t ∈ Icc 0 b, ∀ x ∈ upperRing α χ n,
      ∀ y ∈ upperRing α χ n, c*‖x-y‖ ≤ ‖φ x t-φ y t‖)
    {W : ℕ → ℝ → ℝ} (hw : ∀ i < n, ContinuousOn (W i) (Icc 0 b)) :
    ContinuousOn (fun t => (∫ y, verticalPairVelocity (ringMeasure α χ n) (φ · t) y
      ∂ringMeasure α χ n) / (ringClock W n t)^2) (Icc 0 b) :=
  (verticalPairMean_continuousOn χ hp hα n hφ hpos hc hsep).div
    ((ringClock_continuousOn_slab hw).pow 2) (fun t _ => pow_ne_zero 2 (ringClock_pos W n t).ne')

/-- The clock-weighted axial mean after subtracting its accumulated
clock-weighted self-velocity. -/
def clockCorrectedAxialMean (μ : Measure Plane) (φ : Plane → ℝ → Plane) (J : ℝ → ℝ) (t : ℝ) : ℝ :=
  (∫ y, (φ y t).2 ∂μ) / (J t)^2 -
    ∫ s in (0:ℝ)..t, (∫ y, verticalPairVelocity μ (φ · s) y ∂μ) / (J s)^2

/-- The corrected mean dominates the instantaneous clock-weighted mean
throughout the compact slab. -/
theorem clockCorrectedAxialMean_ge {α : ℝ} (χ : RingCutoff) (hp : 0 < α) (hα : α < 1/3)
    (n : ℕ) {b s : ℝ} (hs : s ∈ Icc 0 b) {φ : Plane → ℝ → Plane}
    (hφ : ContinuousOn (fun q : Plane × ℝ => φ q.1 q.2) (univ ×ˢ Icc 0 b))
    (hpos : ∀ t ∈ Icc 0 b, ∀ y ∈ upperRing α χ n, 0 < (φ y t).1 ∧ 0 < (φ y t).2)
    {c : ℝ} (hc : 0 < c) (hsep : ∀ t ∈ Icc 0 b, ∀ x ∈ upperRing α χ n,
      ∀ y ∈ upperRing α χ n, c*‖x-y‖ ≤ ‖φ x t-φ y t‖)
    {W : ℕ → ℝ → ℝ} (hw : ∀ i < n, ContinuousOn (W i) (Icc 0 b)) :
    let μ := ringMeasure α χ n
    let J := ringClock W n
    (∫ y, (φ y s).2 ∂μ) / (J s)^2 ≤ clockCorrectedAxialMean μ φ J s := by
  let μ := ringMeasure α χ n
  let J := ringClock W n
  let g := fun t => (∫ y, verticalPairVelocity μ (φ · t) y ∂μ) / (J t)^2
  have hg : ContinuousOn g (Icc 0 b) :=
    clockWeightedVerticalPairMean_continuousOn χ hp hα n hφ hpos hc hsep hw
  have hle : ∀ t ∈ Icc 0 s, g t ≤ 0 := by
    intro t ht
    have ht' : t ∈ Icc 0 b := ⟨ht.1,ht.2.trans hs.2⟩
    have hslice : Continuous (φ · t) := by
      rw [← continuousOn_univ]
      exact hφ.comp (f := fun y : Plane => (y,t)) (continuous_id.prodMk continuous_const).continuousOn
        (fun _ hy => ⟨hy,ht'⟩)
    obtain ⟨_, _, _, hneg⟩ := verticalPair_symmetrized_ring χ n hp hα hslice (hpos t ht') hc (hsep t ht')
    exact div_nonpos_of_nonpos_of_nonneg hneg.le (sq_nonneg _)
  have hi : IntervalIntegrable g volume 0 s :=
    (hg.mono (Icc_subset_Icc_right hs.2)).intervalIntegrable_of_Icc hs.1
  have htime : (∫ t in (0:ℝ)..s, g t) ≤ 0 := by
    simpa only [intervalIntegral.integral_zero] using
      intervalIntegral.integral_mono_on hs.1 hi (intervalIntegrable_const (c := (0:ℝ))) hle
  exact le_sub_iff_add_le.mpr (add_le_of_nonpos_right htime)

/-- The derivative of the moment after the ring's own vertical velocity
has been subtracted from its clock-weighted integral. -/
theorem clockCorrectedAxialMean_hasDerivAt {α : ℝ} (χ : RingCutoff) (hp : 0 < α) (hα : α < 1/3)
    (n : ℕ) {b s : ℝ} (hs : s ∈ Ioo 0 b) {φ : Plane → ℝ → Plane}
    {u : Space → ℝ → Space} {u₀ : Space → Space} {p : Space → ℝ → ℝ} {I : Set ℝ}
    (h : ClassicalEulerOn α I u₀ u p) (hf : IsMeridionalFlowOn I u φ) (hI : Icc 0 b ⊆ I)
    (hφ : ContinuousOn (fun q : Plane × ℝ => φ q.1 q.2) (univ ×ˢ Icc 0 b))
    (hpos : ∀ t ∈ Icc 0 b, ∀ y ∈ upperRing α χ n, 0 < (φ y t).1 ∧ 0 < (φ y t).2)
    {c : ℝ} (hc : 0 < c) (hsep : ∀ t ∈ Icc 0 b, ∀ x ∈ upperRing α χ n,
      ∀ y ∈ upperRing α χ n, c*‖x-y‖ ≤ ‖φ x t-φ y t‖)
    {W : ℕ → ℝ → ℝ} (hw : ∀ i < n, ContinuousOn (W i) (Icc 0 b)) :
    let μ := ringMeasure α χ n
    let J := ringClock W n
    HasDerivAt (clockCorrectedAxialMean μ φ J)
      ((∫ y, u (meridionalEmbedding (φ y s)) s 2 - verticalPairVelocity μ (φ · s) y -
        (∑ i ∈ Finset.range n, W i s)*(φ y s).2 ∂μ)/(J s)^2) s := by
  let μ := ringMeasure α χ n
  let J := ringClock W n
  let U := fun y => u (meridionalEmbedding (φ y s)) s 2
  let v := verticalPairVelocity μ (φ · s)
  let Z := fun y => (φ y s).2
  let A := ∑ i ∈ Finset.range n, W i s
  have hsc : s ∈ Icc 0 b := Ioo_subset_Icc_self hs
  have hslice : Continuous (φ · s) := (hf.2.1 s (hI hsc)).continuous
  obtain ⟨hiU, hraw⟩ := axial_flow_mean_hasDerivAt χ hp hα n hs h hf hI hφ
  obtain ⟨hiv, _, _, _⟩ := verticalPair_symmetrized_ring χ n hp hα hslice (hpos s hsc) hc (hsep s hsc)
  have hZ : Integrable Z μ := integrable_continuous_ringMeasure χ hp hα n hslice.snd
  have hJ : 0 < J s := ringClock_pos ..
  have hj : HasDerivAt J (J s * (A/2)) s :=
    ringClock_hasDerivAt (fun i hi => (hw i hi).mono Ico_subset_Icc_self) hs
  have hquot := hraw.div (hj.pow 2) (pow_ne_zero 2 hJ.ne')
  have hprimitive := (derivative_of_primitive_on_slab hsc
    (clockWeightedVerticalPairMean_continuousOn χ hp hα n hφ hpos hc hsep hw)).hasDerivAt
      (Icc_mem_nhds hs.1 hs.2)
  have hdiff := hquot.sub hprimitive
  have hrhs : (∫ y, U y - v y - A*Z y ∂μ) =
      (∫ y, U y ∂μ) - (∫ y, v y ∂μ) - A*(∫ y, Z y ∂μ) := by
    have hiUv : Integrable (fun y => U y - v y) μ := hiU.sub hiv
    rw [integral_sub hiUv (hZ.const_mul A), integral_sub (show Integrable U μ from hiU)
      (show Integrable v μ from hiv), integral_const_mul]
  change HasDerivAt (clockCorrectedAxialMean μ φ J) ((∫ y, U y - v y - A*Z y ∂μ)/(J s)^2) s
  rw [hrhs]
  convert hdiff using 1
  change ((∫ y, U y ∂μ) - (∫ y, v y ∂μ) - A*(∫ y, Z y ∂μ))/(J s)^2 =
    ((∫ y, U y ∂μ)*J s^2 - (∫ y, Z y ∂μ)*(2*J s^(2-1)*(J s*(A/2))))/(J s^2)^2 -
      (∫ y, v y ∂μ)/(J s)^2
  field_simp [hJ.ne']
  ring

private theorem continuous_ringMean_slice {E : Type*} [TopologicalSpace E] {b t : ℝ}
    {f : Plane × ℝ → E} (hf : ContinuousOn f (univ ×ˢ Icc 0 b)) (ht : t ∈ Icc 0 b) :
    Continuous (fun y => f (y,t)) := by
  rw [← continuousOn_univ]
  exact hf.comp (f := fun y : Plane => (y,t)) (continuous_id.prodMk continuous_const).continuousOn
    (fun _ hy => ⟨hy,ht⟩)

private theorem continuousOn_ringMeasure_mean {α : ℝ} (χ : RingCutoff) (hp : 0 < α)
    (hα : α < 1/3) (n : ℕ) {b : ℝ} {f : Plane × ℝ → ℝ}
    (hf : ContinuousOn f (univ ×ˢ Icc 0 b)) :
    ContinuousOn (fun t => ∫ y, f (y,t) ∂ringMeasure α χ n) (Icc 0 b) := by
  let μ := ringMeasure α χ n
  letI : IsFiniteMeasure μ := ringMeasure_isFiniteMeasure α χ n hp hα
  have hk := (isCompact_upperRing χ n hp hα).prod (isCompact_Icc (a := (0:ℝ)) (b := b))
  obtain ⟨C, hC⟩ := hk.exists_bound_of_continuousOn (hf.mono (prod_mono (subset_univ _) Subset.rfl))
  intro t ht
  have hneigh : ∀ᶠ τ in 𝓝[Icc 0 b] t, τ ∈ Icc 0 b := self_mem_nhdsWithin
  apply continuousWithinAt_of_dominated (μ := μ) (F := fun τ y => f (y,τ)) (bound := fun _ => C)
  · exact hneigh.mono fun τ hτ => (continuous_ringMean_slice hf hτ).aestronglyMeasurable
  · exact hneigh.mono fun τ hτ => (ringMeasure_ae_mem_upperRing α χ n).mono fun y hy => hC (y,τ) ⟨hy,hτ⟩
  · exact integrable_const C
  · exact Eventually.of_forall fun y =>
      (hf.comp (f := fun τ : ℝ => (y,τ)) (continuous_const.prodMk continuous_id).continuousOn
        (fun _ hτ => ⟨mem_univ _,hτ⟩)) t ht

/-- The corrected mean has the same derivative within the closed slab,
including the one-sided derivatives at its endpoints. -/
theorem clockCorrectedAxialMean_hasDerivWithinAt {α : ℝ} (χ : RingCutoff) (hp : 0 < α) (hα : α < 1/3)
    (n : ℕ) {b s : ℝ} (hs : s ∈ Icc 0 b) {φ : Plane → ℝ → Plane}
    {u : Space → ℝ → Space} {u₀ : Space → Space} {p : Space → ℝ → ℝ} {I : Set ℝ}
    (h : ClassicalEulerOn α I u₀ u p) (hf : IsMeridionalFlowOn I u φ) (hI : Icc 0 b ⊆ I)
    (hφ : ContinuousOn (fun q : Plane × ℝ => φ q.1 q.2) (univ ×ˢ Icc 0 b))
    (hpos : ∀ t ∈ Icc 0 b, ∀ y ∈ upperRing α χ n, 0 < (φ y t).1 ∧ 0 < (φ y t).2)
    {c : ℝ} (hc : 0 < c) (hsep : ∀ t ∈ Icc 0 b, ∀ x ∈ upperRing α χ n,
      ∀ y ∈ upperRing α χ n, c*‖x-y‖ ≤ ‖φ x t-φ y t‖)
    {W : ℕ → ℝ → ℝ} (hw : ∀ i < n, ContinuousOn (W i) (Icc 0 b)) :
    let μ := ringMeasure α χ n
    let J := ringClock W n
    HasDerivWithinAt (clockCorrectedAxialMean μ φ J)
      ((∫ y, u (meridionalEmbedding (φ y s)) s 2 - verticalPairVelocity μ (φ · s) y -
        (∑ i ∈ Finset.range n, W i s)*(φ y s).2 ∂μ)/(J s)^2) (Icc 0 b) s := by
  let μ := ringMeasure α χ n
  let J := ringClock W n
  let A := fun t => ∑ i ∈ Finset.range n, W i t
  let Z := fun q : Plane × ℝ => (φ q.1 q.2).2
  let U := fun q : Plane × ℝ => u (meridionalEmbedding (φ q.1 q.2)) q.2 2
  let v := fun t => verticalPairVelocity μ (φ · t)
  let R := fun t => (∫ y, U (y,t) - v t y - A t * Z (y,t) ∂μ)/(J t)^2
  let M := clockCorrectedAxialMean μ φ J
  have hZ : ContinuousOn Z (univ ×ˢ Icc 0 b) := continuous_snd.comp_continuousOn hφ
  have hU : ContinuousOn U (univ ×ˢ Icc 0 b) := by
    have hcφ := (meridionalEmbedding.continuous.comp_continuousOn hφ).prodMk continuous_snd.continuousOn
    exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp_continuousOn
      (h.joint_continuity.1.comp hcφ (fun q hq => ⟨mem_univ _, hI hq.2⟩))
  have hmeanZ := continuousOn_ringMeasure_mean χ hp hα n hZ
  have hmeanU := continuousOn_ringMeasure_mean χ hp hα n hU
  have hmeanv := verticalPairMean_continuousOn χ hp hα n hφ hpos hc hsep
  have hA : ContinuousOn A (Icc 0 b) := continuousOn_finset_sum _ fun i hi => hw i (Finset.mem_range.mp hi)
  have hJ := ringClock_continuousOn_slab hw
  have hJ₂ (t : ℝ) (_ : t ∈ Icc 0 b) : (J t)^2 ≠ 0 := pow_ne_zero 2 (ringClock_pos W n t).ne'
  have hrate : ContinuousOn R (Icc 0 b) := by
    apply (((hmeanU.sub hmeanv).sub (hA.mul hmeanZ)).div (hJ.pow 2) hJ₂).congr
    intro t ht
    have hiU : Integrable (fun y => U (y,t)) μ :=
      integrable_continuous_ringMeasure χ hp hα n (continuous_ringMean_slice hU ht)
    have hiZ : Integrable (fun y => Z (y,t)) μ :=
      integrable_continuous_ringMeasure χ hp hα n (continuous_ringMean_slice hZ ht)
    have hslice : Continuous (φ · t) := (hf.2.1 t (hI ht)).continuous
    obtain ⟨hiv, _, _, _⟩ := verticalPair_symmetrized_ring χ n hp hα hslice (hpos t ht) hc (hsep t ht)
    have hiUv : Integrable (fun y => U (y,t) - v t y) μ := hiU.sub hiv
    change R t = ((∫ y, U (y,t) ∂μ) - (∫ y, v t y ∂μ) - A t * (∫ y, Z (y,t) ∂μ))/(J t)^2
    dsimp only [R]
    rw [integral_sub hiUv (hiZ.const_mul _), integral_sub hiU (show Integrable (v t) μ from hiv),
      integral_const_mul]
  have hM : ContinuousOn M (Icc 0 b) := by
    have hprim : ContinuousOn (fun t => ∫ r in (0:ℝ)..t, (∫ y, v r y ∂μ)/(J r)^2) (Icc 0 b) :=
      fun t ht => (derivative_of_primitive_on_slab ht
        (clockWeightedVerticalPairMean_continuousOn χ hp hα n hφ hpos hc hsep hw)).continuousWithinAt
    exact (hmeanZ.div (hJ.pow 2) hJ₂).sub hprim
  have hEq (t : ℝ) (ht : t ∈ Icc 0 b) : M t = M 0 + ∫ r in (0:ℝ)..t, R r := by
    have hsub : Icc 0 t ⊆ Icc 0 b := Icc_subset_Icc_right ht.2
    have hcalc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 (hM.mono hsub)
      (fun r hr => clockCorrectedAxialMean_hasDerivAt χ hp hα n (Ioo_subset_Ioo_right ht.2 hr)
        h hf hI hφ hpos hc hsep hw) ((hrate.mono hsub).intervalIntegrable_of_Icc ht.1)
    rw [hcalc]
    abel
  exact ((derivative_of_primitive_on_slab hs hrate).const_add (M 0)).congr hEq (hEq s hs)

end

end EulerBlowup
