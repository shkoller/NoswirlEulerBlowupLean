import EulerBlowup.VerticalPairKernel

/-! The exchange of labels in the vertical velocity of a reflected vortex ring. -/

namespace EulerBlowup

open MeasureTheory MeasureTheory.Measure Set Filter

noncomputable section

local notation "Plane" => ℝ × ℝ

/-- Lebesgue measure on a full turn. The endpoint choice has measure zero. -/
def verticalPairAngleMeasure : Measure ℝ := volume.restrict (Ioc 0 (2*Real.pi))

theorem verticalPairAngleMeasure_eq_restrict_Ico :
    verticalPairAngleMeasure = volume.restrict (Ico 0 (2*Real.pi)) :=
  Measure.restrict_congr_set Ico_ae_eq_Ioc.symm

instance : IsFiniteMeasure verticalPairAngleMeasure := ⟨by
  simp only [verticalPairAngleMeasure, Measure.restrict_apply_univ, Real.volume_Ioc]
  exact ENNReal.ofReal_lt_top⟩

theorem verticalPairAngleMeasure_ae_pos :
    ∀ᵐ θ ∂verticalPairAngleMeasure, θ ∈ Ioo 0 (2*Real.pi) := by
  have hmem := ae_restrict_mem (μ := volume) (s := Ioc (0 : ℝ) (2*Real.pi)) measurableSet_Ioc
  have hne : ∀ᵐ θ ∂verticalPairAngleMeasure, θ ≠ 2*Real.pi :=
    (volume.ae_ne (2*Real.pi)).filter_mono (ae_mono Measure.restrict_le_self)
  filter_upwards [hmem, hne] with θ hθ hne'
  exact ⟨hθ.1, lt_of_le_of_ne hθ.2 hne'⟩

theorem verticalPairAngleMeasure_pos : 0 < verticalPairAngleMeasure univ := by
  simp only [verticalPairAngleMeasure, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero,
    ENNReal.ofReal_pos]
  exact mul_pos two_pos Real.pi_pos

/-- The axial velocity with the upper ring and its odd reflection folded
into the same label integral. -/
def verticalPairVelocity {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) (φ : Y → Plane)
    (x : Y) : ℝ :=
  (4*Real.pi)⁻¹ * ∫ y, ∫ θ, (verticalPairKernel false (φ x) (φ y) θ -
    verticalPairKernel true (φ x) (φ y) θ) ∂verticalPairAngleMeasure ∂μ

theorem verticalPair_integral_iterated {Y : Type*} [MeasurableSpace Y]
    {μ : Measure Y} [IsFiniteMeasure μ] {f : (Y × Y) × ℝ → ℝ}
    (h : Integrable f ((μ.prod μ).prod verticalPairAngleMeasure)) :
    (∫ p, f p ∂((μ.prod μ).prod verticalPairAngleMeasure)) =
      ∫ x, ∫ y, ∫ θ, f ((x,y), θ) ∂verticalPairAngleMeasure ∂μ ∂μ := by
  rw [integral_prod _ h, integral_prod _ h.integral_prod_left]

private theorem verticalPair_sym_kernel_integrable_and_half {Y : Type*} [MeasurableSpace Y]
    {μ : Measure Y} [IsFiniteMeasure μ] {φ : Y → Plane} (b : Bool)
    (hi : Integrable (fun p : (Y × Y) × ℝ => verticalPairKernel b (φ p.1.1) (φ p.1.2) p.2)
      ((μ.prod μ).prod verticalPairAngleMeasure)) :
    let κ := (μ.prod μ).prod verticalPairAngleMeasure
    let K := fun p : (Y × Y) × ℝ => verticalPairKernel b (φ p.1.1) (φ p.1.2) p.2
    let S := fun p : (Y × Y) × ℝ => verticalPairSymmetricKernel b (φ p.1.1) (φ p.1.2) p.2
    Integrable S κ ∧ (∫ p, K p ∂κ) = -(1/2 : ℝ) * ∫ p, S p ∂κ := by
  let κ := (μ.prod μ).prod verticalPairAngleMeasure
  let K := fun p : (Y × Y) × ℝ => verticalPairKernel b (φ p.1.1) (φ p.1.2) p.2
  let S := fun p : (Y × Y) × ℝ => verticalPairSymmetricKernel b (φ p.1.1) (φ p.1.2) p.2
  let e : ((Y × Y) × ℝ) ≃ᵐ ((Y × Y) × ℝ) :=
    MeasurableEquiv.prodComm.prodCongr (MeasurableEquiv.refl ℝ)
  have he : MeasurePreserving e κ κ :=
    (measurePreserving_swap (μ := μ) (ν := μ)).prod (MeasurePreserving.id verticalPairAngleMeasure)
  have hK : Integrable K κ := hi
  have hswap : Integrable (fun p => K (e p)) κ := (he.integrable_comp_emb e.measurableEmbedding).2 hK
  have hsym (p : (Y × Y) × ℝ) : K p + K (e p) = -S p := verticalPairKernel_add_swap b _ _ _
  have hSi : Integrable (-S) κ := (hK.add hswap).congr (Eventually.of_forall hsym)
  refine ⟨by simpa only [neg_neg] using hSi.neg, ?_⟩
  have hsum : (∫ p, K p ∂κ) + (∫ p, K p ∂κ) = -(∫ p, S p ∂κ) := by
    calc
      _ = (∫ p, K p ∂κ) + (∫ p, K (e p) ∂κ) := congrArg ((∫ p, K p ∂κ) + ·)
        (he.integral_comp' K).symm
      _ = ∫ p, K p + K (e p) ∂κ := (integral_add hK hswap).symm
      _ = _ := by rw [show (fun p => K p + K (e p)) = (fun p => - S p) from funext hsym, integral_neg]
  linarith

/-- Exchange the two labels in both parts of the reflected Biot–Savart integral.
The direct term strictly dominates the reflected term on almost every angle. -/
theorem verticalPair_symmetrized_of_integrable {Y : Type*} [MeasurableSpace Y]
    {μ : Measure Y} [IsFiniteMeasure μ] {φ : Y → Plane} (hμ : 0 < μ univ)
    (hpos : ∀ᵐ x ∂μ, 0 < (φ x).1 ∧ 0 < (φ x).2)
    (hi : ∀ b : Bool, Integrable (fun p : (Y × Y) × ℝ =>
      verticalPairKernel b (φ p.1.1) (φ p.1.2) p.2) ((μ.prod μ).prod verticalPairAngleMeasure)) :
    Integrable (verticalPairVelocity μ φ) μ ∧
    (∀ b : Bool, Integrable (fun p : (Y × Y) × ℝ =>
      verticalPairSymmetricKernel b (φ p.1.1) (φ p.1.2) p.2) ((μ.prod μ).prod verticalPairAngleMeasure)) ∧
    (∫ x, verticalPairVelocity μ φ x ∂μ) =
      -(8*Real.pi)⁻¹ * (∫ x, ∫ y, ∫ θ, verticalPairSymmetricKernel false (φ x) (φ y) θ
        ∂verticalPairAngleMeasure ∂μ ∂μ) +
      (8*Real.pi)⁻¹ * (∫ x, ∫ y, ∫ θ, verticalPairSymmetricKernel true (φ x) (φ y) θ
        ∂verticalPairAngleMeasure ∂μ ∂μ) ∧
    (∫ x, verticalPairVelocity μ φ x ∂μ) < 0 := by
  let κ := (μ.prod μ).prod verticalPairAngleMeasure
  let K := fun (b : Bool) (p : (Y × Y) × ℝ) => verticalPairKernel b (φ p.1.1) (φ p.1.2) p.2
  let S := fun (b : Bool) (p : (Y × Y) × ℝ) => verticalPairSymmetricKernel b (φ p.1.1) (φ p.1.2) p.2
  have hhalf (b : Bool) : Integrable (S b) κ ∧ (∫ p, K b p ∂κ) = -(1/2 : ℝ) * ∫ p, S b p ∂κ :=
    verticalPair_sym_kernel_integrable_and_half b (hi b)
  have hdiff : Integrable (fun p => K false p - K true p) κ := (hi false).sub (hi true)
  have hvalue : (∫ x, verticalPairVelocity μ φ x ∂μ) =
      -(8*Real.pi)⁻¹ * (∫ p, S false p ∂κ) + (8*Real.pi)⁻¹ * (∫ p, S true p ∂κ) := by
    unfold verticalPairVelocity
    rw [integral_const_mul, ← verticalPair_integral_iterated hdiff, integral_sub (hi false) (hi true),
      (hhalf false).2, (hhalf true).2]
    ring
  refine ⟨hdiff.integral_prod_left.integral_prod_left.const_mul _, fun b => (hhalf b).1, ?_, ?_⟩
  · change _ = -(8*Real.pi)⁻¹ * (∫ x, ∫ y, ∫ θ, S false ((x,y),θ) ∂verticalPairAngleMeasure ∂μ ∂μ) +
      (8*Real.pi)⁻¹ * (∫ x, ∫ y, ∫ θ, S true ((x,y),θ) ∂verticalPairAngleMeasure ∂μ ∂μ)
    rw [hvalue, verticalPair_integral_iterated (hhalf false).1, verticalPair_integral_iterated (hhalf true).1]
  have hpair : QuasiMeasurePreserving (Prod.fst : (Y × Y) × ℝ → Y × Y) κ (μ.prod μ) :=
    quasiMeasurePreserving_fst
  have hx := ((quasiMeasurePreserving_fst (μ := μ) (ν := μ)).comp hpair).ae hpos
  have hy := ((quasiMeasurePreserving_snd (μ := μ) (ν := μ)).comp hpair).ae hpos
  have ht := (quasiMeasurePreserving_snd (μ := μ.prod μ) (ν := verticalPairAngleMeasure)).ae
    verticalPairAngleMeasure_ae_pos
  have hstrict : ∀ᵐ p ∂κ, 0 < S false p - S true p := by
    filter_upwards [hx, hy, ht] with p hx hy ht
    exact sub_pos.mpr (verticalPairSymmetricKernel_reflected_lt hx.1 hy.1 hx.2 hy.2 ht)
  have hsupport : Function.support (fun p => S false p - S true p) =ᵐ[κ] univ := by
    filter_upwards [hstrict] with p hp
    change (S false p - S true p ≠ 0) = True
    exact eq_true hp.ne'
  have hκ : 0 < κ univ := by
    dsimp only [κ]
    rw [← univ_prod_univ, Measure.prod_prod, ← univ_prod_univ, Measure.prod_prod]
    exact ENNReal.mul_pos (ENNReal.mul_pos hμ.ne' hμ.ne').ne' verticalPairAngleMeasure_pos.ne'
  have hin := ((hhalf false).1.sub (hhalf true).1)
  have hsign := (integral_pos_iff_support_of_nonneg_ae (hstrict.mono fun _ h => h.le) hin).2
    ((measure_congr hsupport).symm ▸ hκ)
  rw [integral_sub (hhalf false).1 (hhalf true).1] at hsign
  rw [hvalue]
  calc
    _ = -((8*Real.pi)⁻¹ * ((∫ p, S false p ∂κ) - (∫ p, S true p ∂κ))) := by ring
    _ < 0 := neg_neg_of_pos (mul_pos (by positivity) hsign)

end

end EulerBlowup
