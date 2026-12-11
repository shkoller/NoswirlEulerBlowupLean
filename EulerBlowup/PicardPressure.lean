import EulerBlowup.PicardPressureCurl
import EulerBlowup.PicardPressurePrimitive

/-! The scalar Euler pressure of a material solution. -/
namespace EulerBlowup
open Set Filter MeasureTheory Metric Function
open scoped Topology ContDiff
noncomputable section

private theorem continuous_pair_on_slab {T : ℝ} {b : Space → ℝ → Space}
    (bc : ContinuousOn (fun p : Space × ℝ => b p.1 p.2) (univ ×ˢ Icc 0 T))
    (i : Fin 3) (q : Space → ℝ) (qc : Continuous q) (qs : HasCompactSupport q) :
    ContinuousOn (fun t => componentPairing (b · t) i q) (Icc 0 T) := by
  have joint := bc.mono (Set.prod_mono (subset_univ (tsupport q)) (Subset.rfl : Icc 0 T ⊆ Icc 0 T))
  obtain ⟨K,bound⟩ := (qs.prod isCompact_Icc).exists_bound_of_continuousOn joint
  apply continuousOn_of_dominated (bound := fun x => K*‖q x‖)
  · intro t ht
    have slice : Continuous (b · t) := continuousOn_univ.mp <|
      bc.comp (continuous_id.prodMk continuous_const).continuousOn (fun x _ => ⟨mem_univ x,ht⟩)
    exact (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp slice).mul qc).aestronglyMeasurable
  · intro t ht
    filter_upwards with x
    by_cases h : x∈tsupport q
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_right ((PiLp.norm_apply_le (b x t) i).trans (bound (x,t) ⟨h,ht⟩)) (norm_nonneg _)
    · simp [image_eq_zero_of_notMem_tsupport h]
  · exact (qc.integrable_of_hasCompactSupport qs).norm.const_mul K
  · filter_upwards with x
    have slice : ContinuousOn (b x) (Icc 0 T) :=
      bc.comp (continuous_const.prodMk continuous_id).continuousOn (fun t ht => ⟨mem_univ x,ht⟩)
    exact ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn slice).mul continuousOn_const

theorem picard_pressure_of_material_acceleration {T : ℝ} (hT : 0<T) (b : Space → ℝ → Space)
    (bc : ContinuousOn (fun p : Space × ℝ => b p.1 p.2) (univ ×ˢ Icc 0 T))
    (weak : ∀ t∈Ioo 0 T, ∀ ψ : Space → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → ∀ i : Fin 3,
      componentPairing (b · t) (i+1) (coordinateDerivative (i+2) ψ) =
      componentPairing (b · t) (i+2) (coordinateDerivative (i+1) ψ)) :
    ∃ p : Space → ℝ → ℝ, (∀ t∈Icc 0 T, ∀ x, HasGradientAt (p · t) (-b x t) x) ∧
      ContinuousOn (fun z : Space × ℝ => gradient (p · z.2) z.1) (univ ×ˢ Icc 0 T) := by
  classical
  have existsP (t) (ht : t∈Icc 0 T) : ∃ p : Space → ℝ, ∀ x, HasGradientAt p (-b x t) x := by
    have slice : Continuous (b · t) := continuousOn_univ.mp <| bc.comp
      (continuous_id.prodMk continuous_const).continuousOn (fun x _ => ⟨mem_univ x,ht⟩)
    apply exists_pressure_primitive_of_weak_symmetry (b := fun x => -b x t) slice.neg
    intro ψ test hs i j
    have cyclic (k : Fin 3) : componentPairing (b · t) (k+1) (coordinateDerivative (k+2) ψ) =
        componentPairing (b · t) (k+2) (coordinateDerivative (k+1) ψ) := by
      have along : EqOn (fun s => componentPairing (b · s) (k+1) (coordinateDerivative (k+2) ψ))
          (fun s => componentPairing (b · s) (k+2) (coordinateDerivative (k+1) ψ)) (Ioo 0 T) :=
        fun s h => weak s h ψ test hs k
      exact along.of_subset_closure (continuous_pair_on_slab bc _ _ (coord_smooth test _).continuous (hs.fderiv_apply ℝ _))
        (continuous_pair_on_slab bc _ _ (coord_smooth test _).continuous (hs.fderiv_apply ℝ _)) Ioo_subset_Icc_self
        (by rw [closure_Ioo hT.ne]) ht
    have all (i j : Fin 3) : componentPairing (b · t) i (coordinateDerivative j ψ) =
        componentPairing (b · t) j (coordinateDerivative i ψ) := by
      fin_cases i <;> fin_cases j
      · rfl
      · exact cyclic 2
      · exact (cyclic 1).symm
      · exact (cyclic 2).symm
      · rfl
      · exact cyclic 0
      · exact cyclic 1
      · exact (cyclic 0).symm
      · rfl
    simpa only [PiLp.neg_apply,neg_mul,integral_neg,neg_inj,componentPairing] using all i j
  let p := fun x t => if ht : t∈Icc 0 T then (existsP t ht).choose x else 0
  have grad (t) (ht : t∈Icc 0 T) (x) : HasGradientAt (p · t) (-b x t) x := by
    simpa only [p,dif_pos ht] using (existsP t ht).choose_spec x
  refine ⟨p,grad,bc.neg.congr (fun z hz => ?_)⟩
  exact (grad z.2 hz.2 z.1).gradient

end
end EulerBlowup
