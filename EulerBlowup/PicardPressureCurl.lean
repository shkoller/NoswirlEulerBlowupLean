import EulerBlowup.PicardCurlIdentity
import EulerBlowup.PicardVorticityEquation
import EulerBlowup.EulerContinuity

/-! The continuous material acceleration has zero distributional curl. -/
namespace EulerBlowup
open MeasureTheory Set Filter Function Metric
open scoped Topology ContDiff
noncomputable section
set_option maxHeartbeats 1100000

/-- Spatial testing of a velocity whose pointwise time derivative is jointly
continuous on compact sets. Compactness supplies the dominating function. -/
private theorem derivative_pair {T : ℝ} {u d : Space → ℝ → Space}
    (uc : ∀ s∈Icc 0 T, Continuous (u · s))
    (dc : ContinuousOn (fun p : Space × ℝ => d p.1 p.2) (univ ×ˢ Icc 0 T))
    (der : ∀ s∈Icc 0 T, ∀ x, HasDerivWithinAt (u x) (d x s) (Icc 0 T) s)
    (q : Space → ℝ) (qc : Continuous q) (qs : HasCompactSupport q) (i : Fin 3) {t : ℝ} (ht : t∈Ioo 0 T) :
    HasDerivAt (fun s => componentPairing (u · s) i q) (componentPairing (d · t) i q) t := by
  let F := fun s x => u x s i*q x
  let D := fun s x => d x s i*q x
  have dcs s (hs : s∈Icc 0 T) : Continuous (fun x => d x s) :=
    continuousOn_univ.mp <| dc.comp (continuous_id.prodMk continuous_const).continuousOn (fun x _ => ⟨mem_univ x,hs⟩)
  have hj : ContinuousOn (fun p : Space × ℝ => d p.1 p.2) (tsupport q ×ˢ Icc 0 T) :=
    dc.mono (Set.prod_mono (subset_univ _) Subset.rfl)
  obtain ⟨B,bnd⟩ := (qs.prod isCompact_Icc).exists_bound_of_continuousOn hj
  have fc s hs : Continuous (F s) := (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous).comp (uc s hs)).mul qc
  have dco : Continuous (D t) := (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous).comp
    (dcs t (Ioo_subset_Icc_self ht))).mul qc
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Ioo 0 T) (F := F) (F' := D) (bound := fun x => B*‖q x‖)
    (isOpen_Ioo.mem_nhds ht) (Eventually.mono (isOpen_Ioo.mem_nhds ht) (fun s hs => (fc s (Ioo_subset_Icc_self hs)).aestronglyMeasurable))
    ((fc t (Ioo_subset_Icc_self ht)).integrable_of_hasCompactSupport qs.mul_left) dco.aestronglyMeasurable
    _ ((qc.integrable_of_hasCompactSupport qs).norm.const_mul B) _).2
  · filter_upwards with x s hs
    by_cases h : x∈tsupport q
    · rw [show D s x = d x s i*q x from rfl,norm_mul]
      exact mul_le_mul_of_nonneg_right ((PiLp.norm_apply_le (d x s) i).trans
        (bnd (x,s) ⟨h,Ioo_subset_Icc_self hs⟩)) (norm_nonneg _)
    · simp [D,image_eq_zero_of_notMem_tsupport h]
  · filter_upwards with x s hs
    exact (((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt s
      ((der s (Ioo_subset_Icc_self hs) x).hasDerivAt (Icc_mem_nhds hs.1 hs.2))).mul_const (q x))

/-- The curl of the physical acceleration vanishes against every smooth
compactly supported test at each interior time. -/
theorem picard_acceleration_weak_curl_interior {T : ℝ} (u b : Space → ℝ → Space)
    (reg : ∀ s∈Icc 0 T, ContDiff ℝ 1 (u · s))
    (dc : ContinuousOn (fun p : Space × ℝ => b p.1 p.2-fderiv ℝ (u · p.2) p.1 (u p.1 p.2)) (univ ×ˢ Icc 0 T))
    (der : ∀ s∈Icc 0 T, ∀ x, HasDerivWithinAt (u x) (b x s-fderiv ℝ (u · s) x (u x s)) (Icc 0 T) s)
    (sol : ∀ s∈Icc 0 T, ∀ q : Space → ℝ, ContDiff ℝ 1 q → (∫ x, fderiv ℝ q x (velocityCurl (u · s) x))=0)
    {t : ℝ} (ht : t∈Ioo 0 T) (ψ : Space → ℝ) (test : ContDiff ℝ ∞ ψ) (hs : HasCompactSupport ψ)
    (weak : HasDerivAt (fun s => ∫ x, ψ x • velocityCurl (u · s) x)
      (∫ x, fderiv ℝ ψ x (u x t) • velocityCurl (u · t) x + ψ x • fderiv ℝ (u · t) x (velocityCurl (u · t) x)) t)
    (i : Fin 3) : componentPairing (b · t) (i+1) (coordinateDerivative (i+2) ψ) =
      componentPairing (b · t) (i+2) (coordinateDerivative (i+1) ψ) := by
  have atT := Ioo_subset_Icc_self ht
  let v := (u · t)
  let W := velocityCurl v
  let c := fun x => fderiv ℝ v x (v x)
  let dt := fun x s => b x s-fderiv ℝ (u · s) x (u x s)
  let rhs := fun x => fderiv ℝ ψ x (v x) • W x+ψ x • fderiv ℝ v x (W x)
  have r := reg t atT
  have cψ : Continuous (fderiv ℝ ψ) := test.continuous_fderiv (by simp)
  have cw (s) (hs : s∈Icc 0 T) : Continuous (velocityCurl (u · s)) :=
    curlOfGradient.continuous.comp ((reg s hs).continuous_fderiv one_ne_zero)
  have contW := cw t atT
  have suppD : HasCompactSupport (fun x => fderiv ℝ ψ x (v x)) := (hs.fderiv ℝ).mono (fun x h => by
    contrapose! h; simp [notMem_support.mp h])
  have R1 : Integrable (fun x => fderiv ℝ ψ x (v x) • W x) :=
    ((cψ.clm_apply r.continuous).smul contW).integrable_of_hasCompactSupport
      suppD.smul_right
  have R2 : Integrable (fun x => ψ x • fderiv ℝ v x (W x)) :=
    (test.continuous.smul ((r.continuous_fderiv one_ne_zero).clm_apply contW)).integrable_of_hasCompactSupport hs.smul_right
  have ri : Integrable rhs volume := R1.add R2
  have comp (s) (h : s∈Icc 0 T) : (EuclideanSpace.proj (𝕜 := ℝ) i) (∫ x, ψ x • velocityCurl (u · s) x) =
      componentPairing (velocityCurl (u · s)) i ψ := by
    have integ : Integrable (fun x => ψ x • velocityCurl (u · s) x) volume := (test.continuous.smul (cw s h)).integrable_of_hasCompactSupport hs.smul_right
    rw [←ContinuousLinearMap.integral_comp_comm (EuclideanSpace.proj (𝕜 := ℝ) i) integ]
    simp [componentPairing,PiLp.smul_apply,mul_comm]
  have compR : (EuclideanSpace.proj (𝕜 := ℝ) i) (∫ x, rhs x) =
      ∫ x, fderiv ℝ ψ x (v x)*W x i+ψ x*fderiv ℝ v x (W x) i := by
    rw [←ContinuousLinearMap.integral_comp_comm (EuclideanSpace.proj (𝕜 := ℝ) i) ri]
    rfl
  have wo := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t weak
  change HasDerivAt _ ((EuclideanSpace.proj (𝕜 := ℝ) i) (∫ x, rhs x)) t at wo
  rw [compR] at wo
  have wo' : HasDerivAt (fun s => componentPairing (u · s) (i+1) (coordinateDerivative (i+2) ψ) -
      componentPairing (u · s) (i+2) (coordinateDerivative (i+1) ψ)) _ t :=
    wo.congr_of_eventuallyEq (Eventually.mono (isOpen_Ioo.mem_nhds ht) (fun s h => by
      have h' := Ioo_subset_Icc_self h
      exact (comp s h' |>.trans (pair_curl (reg s h') i (test.of_le (by simp)) hs)).symm))
  have diff (j k : Fin 3) := derivative_pair (d := dt) (fun s h => (reg s h).continuous) dc der
    (coordinateDerivative k ψ) (coord_smooth test k).continuous (hs.fderiv_apply ℝ _) j ht
  have time := wo'.unique ((diff (i+1) (i+2)).sub (diff (i+2) (i+1)))
  have eq := picard_convective_curl_test r (sol t atT) ψ test hs i
  have ds : Continuous (dt · t) := continuousOn_univ.mp <|
    dc.comp (continuous_id.prodMk continuous_const).continuousOn (fun x _ => ⟨mem_univ x,atT⟩)
  have cc : Continuous c := (r.continuous_fderiv one_ne_zero).clm_apply r.continuous
  have split (j k : Fin 3) : componentPairing (b · t) j (coordinateDerivative k ψ) =
      componentPairing (dt · t) j (coordinateDerivative k ψ)+componentPairing c j (coordinateDerivative k ψ) := by
    have add (x) : b x t j*coordinateDerivative k ψ x=dt x t j*coordinateDerivative k ψ x+c x j*coordinateDerivative k ψ x := by
      change _ = ((b x t j)-(fderiv ℝ (u · t) x (u x t)) j)*_+(fderiv ℝ (u · t) x (u x t)) j*_
      ring
    unfold componentPairing
    simp_rw [add]
    apply integral_add
    · exact ((((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp ds).mul (coord_smooth test k).continuous)).integrable_of_hasCompactSupport
        (hs.fderiv_apply ℝ _).mul_left
    · exact ((((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp cc).mul (coord_smooth test k).continuous)).integrable_of_hasCompactSupport
        (hs.fderiv_apply ℝ _).mul_left
  rw [split,split]
  linarith only [time,eq]

end
end EulerBlowup
