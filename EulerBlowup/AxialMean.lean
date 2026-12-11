import EulerBlowup.EulerClock
import EulerBlowup.LabelContinuity
import EulerBlowup.VerticalPair

/-! Differentiation of the axial average on a vortex ring, with its signed self-velocity. -/
namespace EulerBlowup
open Set MeasureTheory Filter
open scoped Topology
noncomputable section
local notation "Plane" => ℝ × ℝ

/-- The vertical particle equation can be differentiated inside the prescribed
label integral on every interior time of a compact classical interval. -/
theorem axial_flow_mean_hasDerivAt {α : ℝ} (χ : RingCutoff) (hp : 0 < α) (hα : α < 1/3)
    (n : ℕ) {b s : ℝ} (hs : s ∈ Ioo 0 b) {φ : Plane → ℝ → Plane}
    {u : Space → ℝ → Space} {u₀ : Space → Space} {p : Space → ℝ → ℝ} {I : Set ℝ}
    (h : ClassicalEulerOn α I u₀ u p) (hf : IsMeridionalFlowOn I u φ) (hI : Icc 0 b ⊆ I)
    (hcφ : ContinuousOn (fun q : Plane × ℝ => φ q.1 q.2) (univ ×ˢ Icc 0 b)) :
    let μ := ringMeasure α χ n
    let v := fun t y => u (meridionalEmbedding (φ y t)) t 2
    Integrable (v s) μ ∧ HasDerivAt (fun t => ∫ y, (φ y t).2 ∂μ) (∫ y, v s y ∂μ) s := by
  let μ := ringMeasure α χ n
  letI := ringMeasure_isFiniteMeasure α χ n hp hα
  let v := fun (t : ℝ) (y : Plane) => u (meridionalEmbedding (φ y t)) t 2
  have hm (q : Plane × ℝ) (hq : q ∈ univ ×ˢ Icc 0 b) :
      (meridionalEmbedding (φ q.1 q.2),q.2) ∈ univ ×ˢ I := ⟨mem_univ _,hI hq.2⟩
  have hcv : ContinuousOn (fun q : Plane × ℝ => v q.2 q.1) (univ ×ˢ Icc 0 b) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2:Fin 3)).continuous.comp_continuousOn
      (h.joint_continuity.1.comp ((meridionalEmbedding.continuous.comp_continuousOn hcφ).prodMk continuous_snd.continuousOn) hm)
  obtain ⟨C,hC⟩ := ((isCompact_upperRing χ n hp hα).prod (isCompact_Icc (α := ℝ) (a := 0) (b := b))).exists_bound_of_continuousOn
    (hcv.mono (prod_mono (subset_univ _) Subset.rfl))
  have hmz (t : ℝ) (ht : t ∈ Icc 0 b) : Continuous (fun y => (φ y t).2) := (hf.2.1 t (hI ht)).continuous.snd
  have huv : Continuous (v s) := by
    rw [← continuousOn_univ]
    have hh : Continuous (fun y : Plane => (y,s)) := continuous_id.prodMk continuous_const
    exact hcv.comp (f := fun y : Plane => (y,s)) hh.continuousOn (fun _ hy => ⟨hy,Ioo_subset_Icc_self hs⟩)
  change Integrable (v s) μ ∧ HasDerivAt (fun t => ∫ y, (φ y t).2 ∂μ) (∫ y, v s y ∂μ) s
  apply hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun (t : ℝ) (y : Plane) => (φ y t).2)
    (μ := μ) (x₀ := s) (F' := v) (s := Ioo 0 b) (bound := fun _ => C)
    (isOpen_Ioo.mem_nhds hs)
    (Filter.Eventually.mono (isOpen_Ioo.mem_nhds hs) (fun t ht => (hmz t (Ioo_subset_Icc_self ht)).aestronglyMeasurable))
    (integrable_continuous_ringMeasure χ hp hα n (hmz s (Ioo_subset_Icc_self hs))) huv.aestronglyMeasurable
    ((ringMeasure_ae_mem_upperRing α χ n).mono (fun y hy t ht => hC (y,t) ⟨hy,Ioo_subset_Icc_self ht⟩))
    (integrable_const C)
  apply Eventually.of_forall
  intro y t ht
  have hd := (hf.2.2 t (hI (Ioo_subset_Icc_self ht)) y).hasDerivAt
    (mem_of_superset (Icc_mem_nhds ht.1 ht.2) hI)
  simpa [v,meridionalEmbedding_coords] using (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hd

/-- The signed two-label term decreases the clock-rescaled mean. All terms on
the right refer to the same time and the same positive initial label measure. -/
theorem clock_weighted_axial_mean_deriv_le {α : ℝ} (χ : RingCutoff) (hp : 0 < α) (hα : α < 1/3)
    (n : ℕ) {b s : ℝ} (hs : s ∈ Ioo 0 b) {φ : Plane → ℝ → Plane} {U : Plane → ℝ}
    (hφ : Continuous (φ · s)) (hpos : ∀ y ∈ upperRing α χ n, 0 < (φ y s).1 ∧ 0 < (φ y s).2)
    {c : ℝ} (hc : 0 < c) (hsep : ∀ x ∈ upperRing α χ n, ∀ y ∈ upperRing α χ n,
      c*‖x-y‖ ≤ ‖φ x s-φ y s‖) (hU : Integrable U (ringMeasure α χ n))
    (hd : HasDerivAt (fun t => ∫ y, (φ y t).2 ∂ringMeasure α χ n) (∫ y, U y ∂ringMeasure α χ n) s)
    {W : ℕ → ℝ → ℝ} (hw : ∀ i < n, ContinuousOn (W i) (Ico 0 b)) :
    let μ := ringMeasure α χ n
    let J := ringClock W n
    deriv (fun t => (∫ y, (φ y t).2 ∂μ)/(J t)^2) s ≤
      (∫ y, U y - verticalPairVelocity μ (φ · s) y - (∑ i ∈ Finset.range n, W i s)*(φ y s).2 ∂μ)/(J s)^2 := by
  let μ := ringMeasure α χ n
  let J := ringClock W n
  let v := verticalPairVelocity μ (φ · s)
  let A := ∑ i ∈ Finset.range n, W i s
  obtain ⟨hi,_,_,hneg⟩ := verticalPair_symmetrized_ring χ n hp hα hφ hpos hc hsep
  have hz := integrable_continuous_ringMeasure χ hp hα n hφ.snd
  have hJ : 0 < J s := ringClock_pos .. 
  have dj := ringClock_hasDerivAt hw hs
  have hquot := hd.div (dj.pow 2) (pow_ne_zero 2 hJ.ne')
  have heq : deriv (fun t => (∫ y, (φ y t).2 ∂μ)/(J t)^2) s = _ := hquot.deriv
  dsimp only
  have hrhs : (∫ y, U y - v y - A*(φ y s).2 ∂μ) =
      (∫ y, U y ∂μ) - (∫ y, v y ∂μ) - A*(∫ y, (φ y s).2 ∂μ) := by
    have hdiff : Integrable (fun y => U y - v y) μ := hU.sub hi
    rw [integral_sub hdiff (hz.const_mul A), integral_sub hU (show Integrable v μ from hi), integral_const_mul]
  rw [heq, hrhs]
  change ((∫ y, U y ∂μ)*J s^2 - (∫ y, (φ y s).2 ∂μ) *
    (2*J s^(2-1)*(J s*(A/2))))/(J s^2)^2 ≤
    ((∫ y, U y ∂μ) - (∫ y, v y ∂μ) - A*(∫ y, (φ y s).2 ∂μ))/J s^2
  change ∫ y, v y ∂μ < 0 at hneg
  calc
    _ = ((∫ y, U y ∂μ) - A * (∫ y, (φ y s).2 ∂μ)) / (J s)^2 := by
      field_simp [hJ.ne']
      ring
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      linarith only [hneg]

end
end EulerBlowup
