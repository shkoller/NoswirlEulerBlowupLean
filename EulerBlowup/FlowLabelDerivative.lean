import EulerBlowup.LinearFlowODE
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Differentiability in the initial label of trajectories of a C¹,α velocity. -/
namespace EulerBlowup
open Set Filter Metric
open scoped Topology NNReal
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [Nontrivial E]

omit [CompleteSpace E] [Nontrivial E] in
private theorem holder_taylor {α H : ℝ} (hα : 0≤α) (hH : 0≤H)
    {v : E → E} (hv : Differentiable ℝ v)
    (h : ∀ x y, ‖fderiv ℝ v x - fderiv ℝ v y‖ ≤ H*‖x-y‖^α) (x y : E) :
    ‖v y-v x-(fderiv ℝ v x) (y-x)‖ ≤ (H*‖y-x‖^α)*‖y-x‖ := by
  let A := fderiv ℝ v x
  have hc := (convex_closedBall x ‖y-x‖).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    (f := fun z => v z-A z) (fun z _ => (hv z).sub A.differentiableAt)
    (fun z hz => by
      rw [fderiv_fun_sub (hv z) A.differentiableAt,A.fderiv]
      exact (h z x).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (norm_nonneg _) (show ‖z-x‖≤‖y-x‖ from by simpa only [mem_closedBall,dist_eq_norm] using hz) hα) hH))
    (mem_closedBall_self (norm_nonneg _)) (show y∈closedBall x ‖y-x‖ from by simp [mem_closedBall,dist_eq_norm])
  convert hc using 2
  dsimp [A];simp only [map_sub];abel

omit [CompleteSpace E] [Nontrivial E] in
private theorem linear_error_bound {b K ε : ℝ} {f g : ℝ → E}
    (hf : ∀ t∈Icc 0 b, HasDerivWithinAt f (g t) (Icc 0 b) t) (h₀ : f 0=0)
    (h : ∀ t∈Icc 0 b, ‖g t‖≤K*‖f t‖+ε) (hK : 0<K) {t : ℝ} (ht:t∈Icc 0 b) :
    ‖f t‖≤ ε*((Real.exp (K*t)-1)/K) := by
  have r := norm_le_gronwallBound_of_norm_deriv_right_le (fun t hh => (hf t hh).continuousWithinAt)
    (fun t hh => (hf t (Ico_subset_Icc_self hh)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hh))
    (show ‖f 0‖≤0 by simp [h₀]) (fun s hs => h s (Ico_subset_Icc_self hs)) t ht
  simpa [gronwallBound_of_K_ne_0 hK.ne',div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm] using r

/-- A bounded derivative with a common spatial Hölder modulus gives a C¹
flow in the label. No label derivative of the trajectory is assumed. -/
theorem flow_label_derivative_estimates {α b : ℝ} (hp : 0<α) (hb : 0≤b)
    {v F : E → ℝ → E} (h₀ : ∀ y, F y 0=y)
    (hF : ∀ y s, s∈Icc 0 b → HasDerivWithinAt (F y) (v (F y s) s) (Icc 0 b) s)
    (hv : ∀ s∈Icc 0 b, Differentiable ℝ (v · s))
    {K : ℝ≥0} (hK : 0<K) (hD : ∀ s∈Icc 0 b, ∀ x, ‖fderiv ℝ (v · s) x‖≤K)
    (hDc : ∀ y, ContinuousOn (fun s => fderiv ℝ (v · s) (F y s)) (Icc 0 b))
    {H : ℝ} (hH : 0≤H) (hHölder : ∀ s∈Icc 0 b, ∀ x y,
      ‖fderiv ℝ (v · s) x-fderiv ℝ (v · s) y‖≤H*‖x-y‖^α)
    {P : ℝ≥0} (hL : ∀ s∈Icc 0 b, LipschitzWith P (F · s)) :
    ∃ B : ℝ, 0≤B ∧ ∀ s∈Icc 0 b, ContDiff ℝ 1 (F · s) ∧
      ∀ x y, ‖fderiv ℝ (F · s) y-fderiv ℝ (F · s) x‖≤B*‖y-x‖^α := by
  let A := fun y s => fderiv ℝ (v · s) (F y s)
  let B := fun y s => ContinuousLinearMap.compL ℝ E E E (A y s)
  have hB y s (hs:s∈Icc 0 b) : ‖B y s‖≤K := by
    apply ContinuousLinearMap.opNorm_le_bound _ K.coe_nonneg
    intro W
    exact ((A y s).opNorm_comp_le W).trans (mul_le_mul_of_nonneg_right (hD s hs _) (norm_nonneg _))
  have hc y : ContinuousOn (B y) (Icc 0 b) :=
    (ContinuousLinearMap.compL ℝ E E E).continuous.comp_continuousOn (hDc y)
  choose V V₀ hV using fun y => linearODE_on_slab hb (hc y) (hB y) (ContinuousLinearMap.id ℝ E)
  have VD y s (hs:s∈Icc 0 b) : HasDerivWithinAt (V y) ((A y s).comp (V y s)) (Icc 0 b) s := (hV y s hs).2
  let L := Real.exp (K*b)
  have hsize y s (hs:s∈Icc 0 b) : ‖V y s‖≤L := by
    exact ((hV y s hs).1.trans_eq (by rw [ContinuousLinearMap.norm_id,one_mul])).trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 K.coe_nonneg))
  have distF s (hs:s∈Icc 0 b) (x y:E) := (hL s hs).norm_sub_le y x
  have frac (x y:E) (s:ℝ) (hs:s∈Icc 0 b) : ‖F y s-F x s‖^α ≤ (P:ℝ)^α*‖y-x‖^α :=
    (Real.rpow_le_rpow (norm_nonneg _) (distF s hs x y) hp.le).trans_eq (Real.mul_rpow P.coe_nonneg (norm_nonneg _))
  let G := fun s : ℝ => (Real.exp (K*s)-1)/K
  have hGb : 0≤G b := div_nonneg (sub_nonneg.mpr (Real.one_le_exp (mul_nonneg K.coe_nonneg hb))) K.coe_nonneg
  refine ⟨H*(P:ℝ)^α*L*G b,by dsimp only [L]; positivity,?_⟩
  intro t ht
  have hGt : 0≤G t := div_nonneg (sub_nonneg.mpr (Real.one_le_exp (mul_nonneg K.coe_nonneg ht.1))) K.coe_nonneg
  have taylor (x y : E) :
      ‖F y t - F x t - V x t (y-x)‖ ≤
        (H*((P:ℝ)^α*P)*G t)*‖y-x‖^α*‖y-x‖ := by
    let f := fun s => F y s-F x s-V x s (y-x)
    let g := fun s => v (F y s) s-v (F x s) s-A x s (V x s (y-x))
    have d s (hs:s∈Icc 0 b) : HasDerivWithinAt f (g s) (Icc 0 b) s :=
      ((hF y s hs).sub (hF x s hs)).sub (by simpa using (VD x s hs).clm_apply (hasDerivWithinAt_const s (Icc 0 b) (y-x)))
    have f₀ : f 0=0 := by simp [f,h₀,V₀]
    have bound s (hs:s∈Icc 0 b) : ‖g s‖ ≤ (K:ℝ)*‖f s‖+(H*((P:ℝ)^α*P))*‖y-x‖^α*‖y-x‖ := by
      have r := holder_taylor hp.le hH (hv s hs) (hHölder s hs) (F x s) (F y s)
      have e : g s = A x s (f s)+(v (F y s) s-v (F x s) s-A x s (F y s-F x s)) := by
        dsimp only [g,f];simp only [map_sub];abel
      rw [e];refine (norm_add_le ..).trans (add_le_add
        (((A x s).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hD s hs _) (norm_nonneg _))) ?_)
      refine r.trans ?_
      calc
        _ ≤ (H*((P:ℝ)^α*‖y-x‖^α))*(P*‖y-x‖) := by gcongr;exacts [frac x y s hs,distF s hs x y]
        _ = _ := by ring
    exact (linear_error_bound d f₀ bound hK ht).trans_eq (by dsimp only [G];ring)
  have derivative x : HasFDerivAt (F · t) (V x t) x := by
    rw [hasFDerivAt_iff_tendsto]
    let C₀ : ℝ := H*((P:ℝ)^α*P)*G t
    have lim : Tendsto (fun y:E => C₀*‖y-x‖^α) (𝓝 x) (𝓝 0) := by
      have h : Continuous (fun y:E => C₀*‖y-x‖^α) := continuous_const.mul
        ((continuous_id.sub continuous_const).norm.rpow_const (fun _ => Or.inr hp.le))
      simpa [Real.zero_rpow hp.ne'] using h.tendsto x
    apply squeeze_zero' (Eventually.of_forall (fun _ => mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _))) _ lim
    apply Eventually.of_forall;intro y
    by_cases h : y=x
    · simp [h,Real.zero_rpow hp.ne']
    · have hn : 0<‖y-x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h)
      rw [← div_eq_inv_mul]
      exact (div_le_iff₀ hn).mpr (taylor x y)
  have dEq : fderiv ℝ (F · t) = (V · t) := funext fun x => (derivative x).fderiv
  have near (x y:E) : ‖V y t-V x t‖≤(H*(P:ℝ)^α*L*G t)*‖y-x‖^α := by
    let f := fun s => V y s-V x s
    let g := fun s => (A y s).comp (V y s)-(A x s).comp (V x s)
    have d s (hs:s∈Icc 0 b) : HasDerivWithinAt f (g s) (Icc 0 b) s := (VD y s hs).sub (VD x s hs)
    have bound s (hs:s∈Icc 0 b) : ‖g s‖≤(K:ℝ)*‖f s‖+H*(P:ℝ)^α*L*‖y-x‖^α := by
      have e : g s = (A y s).comp (f s)+(A y s-A x s).comp (V x s) := by ext z;simp [g,f]
      rw [e];apply (norm_add_le ..).trans;apply add_le_add
      · exact ((A y s).opNorm_comp_le _).trans (mul_le_mul_of_nonneg_right (hD s hs _) (norm_nonneg _))
      · apply ((A y s-A x s).opNorm_comp_le _).trans
        have h := ((hHölder s hs (F y s) (F x s)).trans (mul_le_mul_of_nonneg_left (frac x y s hs) hH))
        exact (mul_le_mul h (hsize x s hs) (norm_nonneg _) (by positivity)).trans_eq (by ring)
    exact (linear_error_bound d (by simp [f,V₀]) bound hK ht).trans_eq (by dsimp only [G];ring)
  constructor
  · apply contDiff_one_iff_fderiv.mpr
    refine ⟨fun x => (derivative x).differentiableAt,?_⟩
    rw [dEq]
    apply continuous_iff_continuousAt.mpr
    intro x
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    apply squeeze_zero (fun _ => norm_nonneg _) (near x)
    have h : Continuous (fun y:E => (H*(P:ℝ)^α*L*G t)*‖y-x‖^α) := continuous_const.mul
      ((continuous_id.sub continuous_const).norm.rpow_const (fun _ => Or.inr hp.le))
    simpa [Real.zero_rpow hp.ne'] using h.tendsto x
  · intro x y
    rw [dEq]
    refine (near x y).trans ?_
    have hGle : G t ≤ G b := by
      dsimp only [G]
      exact div_le_div_of_nonneg_right (sub_le_sub_right (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left ht.2 K.coe_nonneg)) _) K.coe_nonneg
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hGle
      (by dsimp only [L]; positivity)) (Real.rpow_nonneg (norm_nonneg _) _)

/-- Existence of the classical label derivative. -/
theorem flow_contDiff_in_label {α b : ℝ} (hp : 0<α) (hb : 0≤b)
    {v F : E → ℝ → E} (h₀ : ∀ y, F y 0=y)
    (hF : ∀ y s, s∈Icc 0 b → HasDerivWithinAt (F y) (v (F y s) s) (Icc 0 b) s)
    (hv : ∀ s∈Icc 0 b, Differentiable ℝ (v · s))
    {K : ℝ≥0} (hK : 0<K) (hD : ∀ s∈Icc 0 b, ∀ x, ‖fderiv ℝ (v · s) x‖≤K)
    (hDc : ∀ y, ContinuousOn (fun s => fderiv ℝ (v · s) (F y s)) (Icc 0 b))
    {H : ℝ} (hH : 0≤H) (hHölder : ∀ s∈Icc 0 b, ∀ x y,
      ‖fderiv ℝ (v · s) x-fderiv ℝ (v · s) y‖≤H*‖x-y‖^α)
    {P : ℝ≥0} (hL : ∀ s∈Icc 0 b, LipschitzWith P (F · s)) :
    ∀ s∈Icc 0 b, ContDiff ℝ 1 (F · s) := by
  obtain ⟨_,_,h⟩ := flow_label_derivative_estimates hp hb h₀ hF hv hK hD hDc hH hHölder hL
  exact fun t ht => (h t ht).1

end
end EulerBlowup
