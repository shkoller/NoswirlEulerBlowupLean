import EulerBlowup.InteriorComponents
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Taylor estimates for the normalized reflected Green kernel. -/
namespace EulerBlowup
open Set Filter MeasureTheory ContinuousLinearMap
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section

/-- The denominator for a normalized angular and height parameter. -/
def exteriorUnitDenominator (v x : Space) : ℝ := ‖x-v‖^2+1-‖v‖^2

def exteriorUnitWeight (v x : Space) : ℝ := (exteriorUnitDenominator v x)^(-(5/2:ℝ))

def exteriorUnitWeightD (v x : Space) : Space →L[ℝ] ℝ :=
  (-5*(exteriorUnitDenominator v x)^(-(7/2:ℝ))) • innerSL ℝ (x-v)

private abbrev exteriorInnerCLM : Space →L[ℝ] (Space →L[ℝ] ℝ) :=
  innerSL ℝ (E := Space)

def exteriorUnitWeightDD (v x : Space) : Space →L[ℝ] (Space →L[ℝ] ℝ) :=
  (35*(exteriorUnitDenominator v x)^(-(9/2:ℝ))) • ((innerSL ℝ (x-v)).smulRight (innerSL ℝ (x-v))) -
  (5*(exteriorUnitDenominator v x)^(-(7/2:ℝ))) • exteriorInnerCLM

theorem exteriorUnitDenominator_eq (v x : Space) :
    exteriorUnitDenominator v x = 1+‖x‖^2-2*⟪x,v⟫ := by
  rw [exteriorUnitDenominator,norm_sub_sq_real]
  ring

theorem exteriorUnitDenominator_lower {v : Space} (hv : ‖v‖ ≤ 1) (x : Space) :
    (1-‖x‖)^2 ≤ exteriorUnitDenominator v x := by
  rw [exteriorUnitDenominator_eq]
  have hb := (le_abs_self _).trans ((abs_real_inner_le_norm x v).trans (mul_le_of_le_one_right (norm_nonneg _) hv))
  nlinarith only [hb]

private theorem exteriorUnitDenominator_pos {v x : Space} (hv : ‖v‖ ≤ 1) (hx : ‖x‖ < 1) :
    0 < exteriorUnitDenominator v x :=
  (sq_pos_of_pos (sub_pos.mpr hx)).trans_le (exteriorUnitDenominator_lower hv x)

theorem exteriorUnitDenominator_hasFDerivAt (v x : Space) :
    HasFDerivAt (exteriorUnitDenominator v) ((2:ℝ) • innerSL ℝ (x-v)) x := by
  have h := (((hasFDerivAt_id x).sub_const v).norm_sq.add_const 1).sub_const (‖v‖^2)
  change HasFDerivAt (exteriorUnitDenominator v)
    ((2:ℕ) • (innerSL ℝ (x-v)).comp (ContinuousLinearMap.id ℝ Space)) x at h
  rw [ContinuousLinearMap.comp_id, ← Nat.cast_smul_eq_nsmul ℝ] at h
  exact h

theorem exteriorUnitWeight_hasFDerivAt {v x : Space} (hv : ‖v‖ ≤ 1) (hx : ‖x‖ < 1) :
    HasFDerivAt (exteriorUnitWeight v) (exteriorUnitWeightD v x) x := by
  have h := (exteriorUnitDenominator_hasFDerivAt v x).rpow_const (p := -(5/2:ℝ))
    (Or.inl (exteriorUnitDenominator_pos hv hx).ne')
  change HasFDerivAt (exteriorUnitWeight v)
    ((-(5/2:ℝ)*exteriorUnitDenominator v x^(-(5/2:ℝ)-1)) • (2:ℝ) • innerSL ℝ (x-v)) x at h
  rw [smul_smul,show (-(5/2:ℝ))-1 = -(7/2) by norm_num,
    show -(5/2:ℝ)*exteriorUnitDenominator v x^(-(7/2:ℝ))*2 =
      -5*exteriorUnitDenominator v x^(-(7/2:ℝ)) by ring] at h
  exact h

private theorem exteriorInnerCLM_apply (y z : Space) :
    exteriorInnerCLM y z = ⟪y,z⟫ := rfl

private theorem exteriorUnitWeightDD_apply (v x y z : Space) :
    exteriorUnitWeightDD v x y z =
      35*(exteriorUnitDenominator v x)^(-(9/2:ℝ))*⟪x-v,y⟫*⟪x-v,z⟫ -
      5*(exteriorUnitDenominator v x)^(-(7/2:ℝ))*⟪y,z⟫ := by
  unfold exteriorUnitWeightDD
  simp only [ContinuousLinearMap.sub_apply,exteriorInnerCLM_apply,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.smulRight_apply,smul_eq_mul,innerSL_apply_apply]
  ring

theorem exteriorUnitWeightD_hasFDerivAt {v x : Space} (hv : ‖v‖ ≤ 1) (hx : ‖x‖ < 1) :
    HasFDerivAt (exteriorUnitWeightD v) (exteriorUnitWeightDD v x) x := by
  have h := ((exteriorUnitDenominator_hasFDerivAt v x).rpow_const (p := -(7/2:ℝ))
    (Or.inl (exteriorUnitDenominator_pos hv hx).ne')).const_mul (-5)
  have hp : HasFDerivAt (fun y => innerSL ℝ (y-v)) exteriorInnerCLM x := by
    simpa only [ContinuousLinearMap.comp_id] using
      exteriorInnerCLM.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const v)
  convert h.smul hp using 1
  apply ContinuousLinearMap.ext
  intro y
  apply ContinuousLinearMap.ext
  intro z
  rw [exteriorUnitWeightDD_apply]
  simp only [ContinuousLinearMap.add_apply,exteriorInnerCLM_apply,
    ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,innerSL_apply_apply,
    show (-(7/2:ℝ))-1 = -(9/2) by norm_num]
  ring

theorem exteriorUnitWeight_at_zero (v : Space) : exteriorUnitWeight v 0 = 1 := by
  simp [exteriorUnitWeight,exteriorUnitDenominator_eq]

theorem exteriorUnitWeightD_at_zero (v : Space) : exteriorUnitWeightD v 0 = (5:ℝ) • innerSL ℝ v := by
  simp [exteriorUnitWeightD,exteriorUnitDenominator_eq,smul_neg]

/-- The second derivative has size at most 40 times the denominator to power −7/2. -/
theorem norm_exteriorUnitWeightDD_le {v x : Space} (hv : ‖v‖ ≤ 1) (hx : ‖x‖ < 1) :
    ‖exteriorUnitWeightDD v x‖ ≤ 40*(exteriorUnitDenominator v x)^(-(7/2:ℝ)) := by
  let D := exteriorUnitDenominator v x
  have hD : 0 < D := exteriorUnitDenominator_pos hv hx
  have hDv : ‖x-v‖^2 ≤ D := by
    have hv' := pow_le_pow_left₀ (norm_nonneg _) hv 2
    unfold D exteriorUnitDenominator
    linarith
  have hp : D^(-(9/2:ℝ))*D = D^(-(7/2:ℝ)) := by
    nth_rewrite 2 [← Real.rpow_one D]
    rw [← Real.rpow_add hD]
    norm_num
  have hP : 0 ≤ D^(-(9/2:ℝ)) := by positivity
  have hQ : 0 ≤ D^(-(7/2:ℝ)) := by positivity
  refine (exteriorUnitWeightDD v x).opNorm_le_bound (by positivity) fun y => ?_
  refine (exteriorUnitWeightDD v x y).opNorm_le_bound (by positivity) fun z => ?_
  rw [exteriorUnitWeightDD_apply]
  change |35*D^(-(9/2:ℝ))*⟪x-v,y⟫*⟪x-v,z⟫-5*D^(-(7/2:ℝ))*⟪y,z⟫| ≤ _
  refine (abs_sub ..).trans ?_
  simp only [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 35),abs_of_nonneg (by norm_num : (0:ℝ) ≤ 5),
    abs_of_nonneg hP,abs_of_nonneg hQ]
  calc
    _ ≤ 35*D^(-(9/2:ℝ))*(‖x-v‖*‖y‖)*(‖x-v‖*‖z‖)+5*D^(-(7/2:ℝ))*(‖y‖*‖z‖) := by
      exact add_le_add
        (mul_le_mul (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm ..) (by positivity))
          (abs_real_inner_le_norm ..) (abs_nonneg _) (by positivity))
        (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm ..) (by positivity))
    _ = (35*D^(-(9/2:ℝ))*‖x-v‖^2+5*D^(-(7/2:ℝ)))*‖y‖*‖z‖ := by ring
    _ ≤ (35*D^(-(9/2:ℝ))*D+5*D^(-(7/2:ℝ)))*‖y‖*‖z‖ := by
      gcongr
    _ = _ := by rw [mul_assoc 35,hp]; ring

theorem norm_exteriorUnitWeightDD_le_radius {v x : Space} (hv : ‖v‖ ≤ 1) {a : ℝ}
    (ha : a < 1) (hx : ‖x‖ ≤ a) :
    ‖exteriorUnitWeightDD v x‖ ≤ 40/((1-a)^7) := by
  have h₁ : 0 < 1-a := sub_pos.mpr ha
  have h₂ : (1-a)^2 ≤ exteriorUnitDenominator v x :=
    (pow_le_pow_left₀ h₁.le (sub_le_sub_left hx 1) 2).trans (exteriorUnitDenominator_lower hv x)
  have h₃ := Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos h₁) h₂ (by norm_num : (-(7/2:ℝ)) ≤ 0)
  refine (norm_exteriorUnitWeightDD_le hv (hx.trans_lt ha)).trans ((mul_le_mul_of_nonneg_left h₃ (by norm_num)).trans_eq ?_)
  rw [← Real.rpow_natCast,← Real.rpow_mul h₁.le]
  norm_num [Real.rpow_neg,Real.rpow_natCast,h₁.le,div_eq_mul_inv]; rfl

theorem exteriorUnitWeightD_lipschitzOn {v : Space} (hv : ‖v‖ ≤ 1) {a : ℝ} (ha : a < 1)
    {x y : Space} (hx : ‖x‖ ≤ a) (hy : ‖y‖ ≤ a) :
    ‖exteriorUnitWeightD v x-exteriorUnitWeightD v y‖ ≤ (40/(1-a)^7)*‖x-y‖ := by
  have hx' : x ∈ Metric.closedBall (0:Space) a := by simpa only [Metric.mem_closedBall,dist_zero_right]
  have hy' : y ∈ Metric.closedBall (0:Space) a := by simpa only [Metric.mem_closedBall,dist_zero_right]
  have h (z : Space) (hz : z ∈ Metric.closedBall (0:Space) a) : ‖z‖ ≤ a := by
    simpa only [Metric.mem_closedBall,dist_zero_right] using hz
  exact (convex_closedBall (0:Space) a).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z hz => (exteriorUnitWeightD_hasFDerivAt hv ((h z hz).trans_lt ha)).hasFDerivWithinAt)
    (fun z hz => norm_exteriorUnitWeightDD_le_radius hv ha (h z hz)) hy' hx'

/-- The Taylor remainder after subtracting the actual linear term. -/
theorem exteriorUnitWeight_taylor {v x : Space} (hv : ‖v‖ ≤ 1) {a : ℝ}
    (ha : a < 1) (hx : ‖x‖ ≤ a) :
    ‖exteriorUnitWeight v x-1-(exteriorUnitWeightD v 0) x‖ ≤ (20/(1-a)^7)*‖x‖^2 := by
  let M := 40/(1-a)^7
  let f := fun t : ℝ => exteriorUnitWeight v (t • x)-t*(exteriorUnitWeightD v 0) x
  let g := fun t : ℝ => (exteriorUnitWeightD v (t • x)-exteriorUnitWeightD v 0) x
  have hM : 0 ≤ M := by unfold M; positivity [sub_pos.mpr ha]
  have ht (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : ‖t • x‖ ≤ a := by
    simpa only [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1] using
      (mul_le_of_le_one_left (norm_nonneg x) ht.2).trans hx
  have hd (t : ℝ) (h : t ∈ Icc (0:ℝ) 1) : HasDerivAt f (g t) t := by
    have h₁ := (exteriorUnitWeight_hasFDerivAt hv ((ht t h).trans_lt ha)).comp_hasDerivAt t
      ((hasDerivAt_id t).smul_const x)
    simpa [f,g] using h₁.sub ((hasDerivAt_id t).mul_const ((exteriorUnitWeightD v 0) x))
  have hgc : ContinuousOn g (Icc (0:ℝ) 1) := by
    refine continuousOn_of_forall_continuousAt fun t ht' => ?_
    have hh : ContinuousAt (exteriorUnitWeightD v) (t • x) :=
      (exteriorUnitWeightD_hasFDerivAt hv ((ht t ht').trans_lt ha)).continuousAt
    have hcomp : ContinuousAt (fun t : ℝ => exteriorUnitWeightD v (t • x)) t :=
      hh.comp (f := fun u : ℝ => u • x) (continuous_id.smul continuous_const).continuousAt
    exact (hcomp.sub continuousAt_const).clm_apply continuousAt_const
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht' => hd t (by simpa only [uIcc_of_le zero_le_one] using ht'))
    (hgc.intervalIntegrable_of_Icc zero_le_one)
  have hineq : ‖∫ t in (0:ℝ)..1, g t‖ ≤ ∫ t in (0:ℝ)..1, t*(M*‖x‖^2) := by
    apply intervalIntegral.norm_integral_le_of_norm_le zero_le_one ?_
      ((continuous_id.mul continuous_const).intervalIntegrable _ _)
    apply Eventually.of_forall
    intro t ht'
    have hh := exteriorUnitWeightD_lipschitzOn hv ha (ht t (Ioc_subset_Icc_self ht'))
      (show ‖(0:Space)‖ ≤ a by simpa using (norm_nonneg x).trans hx)
    simp only [sub_zero,norm_smul,Real.norm_eq_abs,abs_of_pos ht'.1] at hh
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      ((mul_le_mul_of_nonneg_right hh (norm_nonneg _)).trans_eq (by
        change (40/(1-a)^7*(t*‖x‖))*‖x‖ = t*(M*‖x‖^2)
        unfold M
        ring))
  have hval : (∫ t in (0:ℝ)..1, t*(M*‖x‖^2)) = (20/(1-a)^7)*‖x‖^2 := by
    rw [intervalIntegral.integral_mul_const,integral_id]
    norm_num [M]
    ring
  rw [hi,hval] at hineq
  have hr : f 1-f 0 = exteriorUnitWeight v x-1-(exteriorUnitWeightD v 0) x := by
    simp only [f,zero_smul,one_smul,one_mul,zero_mul,sub_zero,exteriorUnitWeight_at_zero]
    ring
  rwa [hr] at hineq

end
end EulerBlowup
