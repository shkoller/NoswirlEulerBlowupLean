import EulerBlowup.FlowVariation
import EulerBlowup.PhysicalBKMNorm

/-! Integration of the logarithmic gradient estimate up to an open endpoint. -/
namespace EulerBlowup
open Set Filter MeasureTheory Real
open scoped Topology
noncomputable section

/-- A cubic bound in the inverse Lipschitz constant exp ∫κ gives a linear
bound in ∫κ after taking the logarithm. The resulting estimate is uniform
up to any finite endpoint with a bounded time integral of M. -/
theorem integrated_log_gradient_bound {b B C : ℝ} (hb : 0≤b) (hB : 0≤B) (hC : 0≤C)
    {κ M : ℝ → ℝ} (hk : ContinuousOn κ (Icc 0 b)) (hm : ContinuousOn M (Icc 0 b))
    (hk₀ : ∀ t∈Icc 0 b, 0≤κ t) (hm₀ : ∀ t∈Icc 0 b, 0≤M t)
    (h : ∀ t∈Icc 0 b, κ t ≤ C*(1+M t)*(1+log (1+B*(exp (∫ s in (0:ℝ)..t, κ s))^3))) :
    1+(∫ s in (0:ℝ)..b, κ s) ≤ exp ((C*(4+log (1+B)))*(b+∫ s in (0:ℝ)..b, M s)) := by
  let F := fun t => ∫ s in (0:ℝ)..t, κ s
  let D := C*(4+log (1+B))
  have hlog : 0≤log (1+B) := log_nonneg (by linarith)
  have Fpos t (ht:t∈Icc 0 b) : 0≤F t :=
    intervalIntegral.integral_nonneg ht.1 (fun s hs => hk₀ s ⟨hs.1,hs.2.trans ht.2⟩)
  have der t (ht:t∈Icc 0 b) : HasDerivWithinAt (fun s => log (1+F s))
      (κ t/(1+F t)) (Icc 0 b) t := by
    simpa only [zero_add] using ((derivative_of_primitive_on_slab ht hk).const_add 1).log (by linarith [Fpos t ht])
  have den t (ht:t∈Icc 0 b) : 0<1+F t := by linarith [Fpos t ht]
  have bd t (ht:t∈Icc 0 b) : κ t/(1+F t) ≤ D*(1+M t) := by
    have ge : 1≤(exp (F t))^3 := one_le_pow₀ (one_le_exp (Fpos t ht))
    have L : log (1+B*(exp (F t))^3) ≤ log (1+B)+3*F t := by
      calc
        _ ≤ log ((1+B)*(exp (F t))^3) := Real.log_le_log (by positivity) (by linarith only [ge,show (1+B)*(exp (F t))^3=(exp (F t))^3+B*(exp (F t))^3 by ring])
        _ = _ := by rw [log_mul (by linarith) (pow_ne_zero _ (exp_ne_zero _)),log_pow,log_exp];norm_num
    have scale : 1+log (1+B*(exp (F t))^3) ≤ (4+log (1+B))*(1+F t) := by
      nlinarith [mul_nonneg hlog (Fpos t ht),Fpos t ht]
    apply (div_le_iff₀ (den t ht)).mpr
    exact (h t ht).trans ((mul_le_mul_of_nonneg_left scale (mul_nonneg hC (by linarith [hm₀ t ht]))).trans_eq (by dsimp only [D];ring))
  have gcont : ContinuousOn (fun t => κ t/(1+F t)) (Icc 0 b) :=
    hk.div (continuousOn_const.add (fun t ht => (derivative_of_primitive_on_slab ht hk).continuousWithinAt)) (fun t ht => (den t ht).ne')
  have hft := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hb
    (fun t ht => (der t ht).continuousWithinAt) (fun t ht => (der t ⟨ht.1.le,ht.2.le⟩).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
    (gcont.intervalIntegrable_of_Icc hb)
  have hupper := intervalIntegral.integral_mono_on (μ:=volume) hb (gcont.intervalIntegrable_of_Icc hb)
    ((continuousOn_const.mul (continuousOn_const.add hm)).intervalIntegrable_of_Icc hb) bd
  change (∫ t in (0:ℝ)..b, κ t/(1+F t)) ≤ ∫ t in (0:ℝ)..b, D*(1+M t) at hupper
  rw [hft,show F 0=0 by simp [F],add_zero,log_one,sub_zero,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (intervalIntegrable_const (c:=(1:ℝ))) (hm.intervalIntegrable_of_Icc hb)] at hupper
  have hh : log (1+F b) ≤ D*(b+∫ s in (0:ℝ)..b, M s) := by simpa using hupper
  simpa only [exp_log (den b (right_mem_Icc.mpr hb))] using (exp_le_exp.mpr hh)

end
end EulerBlowup
