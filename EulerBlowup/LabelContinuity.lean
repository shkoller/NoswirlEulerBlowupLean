import EulerBlowup.Lifetime
import EulerBlowup.InitialSupport
import EulerBlowup.RingMeasure

/-! Continuity of the strain integral on each transported compact vortex ring. -/
namespace EulerBlowup
open Set MeasureTheory Filter
noncomputable section
local notation "Plane" => ℝ × ℝ

/-- Positivity of the transported height on the upper quadrant keeps the strain
integrand bounded on the product of one compact label rectangle and a compact time interval. -/
theorem labelStrain_continuousOn_interval {α : ℝ} (χ : RingCutoff) (hp : 0 < α) (hα : α < 1/3)
    (n : ℕ) {b : ℝ} {φ : Plane → ℝ → Plane}
    (hc : ContinuousOn (fun p : Plane × ℝ => φ p.1 p.2) (univ ×ˢ Icc 0 b))
    (hz : ∀ y : Plane, 0 < y.1 → 0 < y.2 → ∀ t ∈ Icc 0 b, 0 < (φ y t).2) :
    (∀ t ∈ Icc 0 b, Integrable (fun y => axialKernel (φ y t).1 (φ y t).2) (ringMeasure α χ n)) ∧
    ContinuousOn (labelStrain (ringMeasure α χ) φ n) (Icc 0 b) := by
  let R := initialR α n
  let Z := initialZ α n
  let K := Icc R (2*R) ×ˢ Icc Z (2*Z)
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hmK : MeasurableSet K := hK.measurableSet
  have hsubset : upperRing α χ n ⊆ K := by
    intro y hy
    obtain ⟨a,b⟩ := upperRing_radial_bounds hp hα hy
    obtain ⟨c,d⟩ := upperRing_axial_bounds hy
    exact ⟨⟨a.le,b.le⟩,⟨c.le,d.le⟩⟩
  have hμ := ringMeasure_ae_mem_upperRing α χ n
  have haek : ∀ᵐ y ∂ringMeasure α χ n, y ∈ K := hμ.mono (fun _ hy => hsubset hy)
  let g := fun (p : Plane × ℝ) => axialKernel (φ p.1 p.2).1 (φ p.1 p.2).2
  have hcoord := hc.mono (prod_mono (subset_univ K) (Subset.rfl (s := Icc 0 b)))
  have hg : ContinuousOn g (K ×ˢ Icc 0 b) := by
    have hr := hcoord.fst
    have hv := hcoord.snd
    apply ((continuousOn_const.mul (hr.pow 2)).mul hv).div
      (((hr.pow 2).add (hv.pow 2)).rpow_const (fun _ _ => Or.inr (by norm_num)))
    intro p h
    have hpos := hz p.1 ((initialR_pos α hp hα n).trans_le h.1.1.1)
      ((initialZ_pos α n).trans_le h.1.2.1) p.2 h.2
    exact (Real.rpow_pos_of_pos (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hpos)) _).ne'
  obtain ⟨C,hC⟩ := (hK.prod isCompact_Icc).exists_bound_of_continuousOn hg
  letI := ringMeasure_isFiniteMeasure α χ n hp hα
  have hme (s : ℝ) (hs : s ∈ Icc 0 b) : AEStronglyMeasurable (fun y => g (y,s)) (ringMeasure α χ n) := by
    have hn : ContinuousOn (fun y => g (y,s)) K :=
      hg.comp (f := fun y => (y,s)) (continuous_id.prodMk continuous_const).continuousOn (fun _ h => ⟨h,hs⟩)
    have hrest : (ringMeasure α χ n).restrict K = ringMeasure α χ n := Measure.restrict_eq_self_of_ae_mem haek
    rw [← hrest]
    exact hn.aestronglyMeasurable hmK
  have hbnd (s : ℝ) (hs : s ∈ Icc 0 b) : ∀ᵐ y ∂ringMeasure α χ n, ‖g (y,s)‖ ≤ C :=
    haek.mono fun y hy => hC (y,s) ⟨hy,hs⟩
  refine ⟨fun s hs => (integrable_const C).mono' (hme s hs) (hbnd s hs),?_⟩
  apply ContinuousOn.neg
  apply continuousOn_of_dominated hme hbnd (integrable_const C)
  filter_upwards [haek] with y hy
  exact hg.comp (f := fun s => (y,s)) (continuous_const.prodMk continuous_id).continuousOn (fun _ h => ⟨hy,h⟩)

theorem integrable_continuous_ringMeasure {α : ℝ} (χ : RingCutoff) (hp : 0 < α)
    (hα : α < 1/3) (n : ℕ) {f : Plane → ℝ} (hf : Continuous f) :
    Integrable f (ringMeasure α χ n) := by
  letI := ringMeasure_isFiniteMeasure α χ n hp hα
  let K := Icc (initialR α n) (2*initialR α n) ×ˢ Icc (initialZ α n) (2*initialZ α n)
  have hk : IsCompact K := isCompact_Icc.prod isCompact_Icc
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn hf.continuousOn
  apply (integrable_const C).mono' hf.aestronglyMeasurable
  filter_upwards [ringMeasure_ae_mem_upperRing α χ n] with y hy
  obtain ⟨r,R⟩ := upperRing_radial_bounds hp hα hy
  obtain ⟨z,Z⟩ := upperRing_axial_bounds hy
  exact hC y ⟨⟨r.le,R.le⟩,⟨z.le,Z.le⟩⟩

/-- A single transported upper vortex ring produces strictly negative label strain. -/
theorem labelStrain_strictly_negative {α : ℝ} (χ : RingCutoff) (hp : 0 < α) (hα : α < 1/3)
    (n : ℕ) {φ : Plane → ℝ → Plane} (s : ℝ)
    (hi : Integrable (fun y => axialKernel (φ y s).1 (φ y s).2) (ringMeasure α χ n))
    (hpos : ∀ y ∈ upperRing α χ n, 0 < (φ y s).1 ∧ 0 < (φ y s).2) :
    labelStrain (ringMeasure α χ) φ n s < 0 := by
  let μ := ringMeasure α χ n
  let f := fun y => axialKernel (φ y s).1 (φ y s).2
  have hpos' : ∀ᵐ y ∂μ, 0 < f y := by
    filter_upwards [ringMeasure_ae_mem_upperRing α χ n] with y hy
    obtain ⟨hr,hz⟩ := hpos y hy
    dsimp [f,axialKernel]; positivity
  have heq : Function.support f =ᵐ[μ] univ := by
    filter_upwards [hpos'] with y h
    apply propext
    change (f y ≠ 0) ↔ True
    exact iff_true_intro h.ne'
  have hmass := (show 0 < initialR α n ^ (1+α) * initialZ α n / 4 by
    exact div_pos (mul_pos (Real.rpow_pos_of_pos (initialR_pos α hp hα n) _) (initialZ_pos α n)) (by norm_num)).trans_le
    (ringMeasure_mass_lower_quarter α χ n hp hα)
  change -(∫ y, f y ∂μ) < 0
  apply neg_neg_of_pos
  apply (integral_pos_iff_support_of_nonneg_ae (hpos'.mono (fun _ h => h.le)) hi).mpr
  rw [measure_congr heq]
  exact (ENNReal.toReal_pos_iff.mp hmass).1

end
end EulerBlowup
