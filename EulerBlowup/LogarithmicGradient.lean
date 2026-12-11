import EulerBlowup.SchauderQuantitative

/-! The logarithmic gradient estimate for the physical Biot–Savart velocity. -/
namespace EulerBlowup
open Set Filter MeasureTheory Metric Real
noncomputable section

/-- The first N derivative annuli use only the supremum norm. Cancellation
on the remaining annuli gives a geometric tail with Hölder exponent α. -/
private theorem derivative_annuli_split {α H M : ℝ} (hp : 0<α) (hH : 0≤H)
    {ω : Space → Space} (hc : Continuous ω) (hs : HasCompactSupport ω)
    (hM : 0≤M) (hsup : ∀ x, ‖ω x‖≤M) (hh : ∀ x y, ‖ω x-ω y‖≤H*‖x-y‖^α)
    {B : ℝ} (hfar : ∀ x, ‖fderiv ℝ (biotKernelConvolution ω schauderFarKernel) x‖≤B)
    (N : ℕ) (x : Space) :
    ‖fderiv ℝ (fun x => ∫ y, biotIntegrand ω x y) x‖ ≤ B +
      N*(2*M*schauderAnnulusDerivativeMoment 0) +
      H*schauderAnnulusDerivativeMoment α*((2:ℝ)^(-α))^N*(1-(2:ℝ)^(-α))⁻¹ := by
  let q := (2:ℝ)^(-α)
  let A := H*schauderAnnulusDerivativeMoment α
  let v := fun n => biotKernelConvolution ω (schauderDyadicKernel n)
  have hq₀ : 0<q := Real.rpow_pos_of_pos (by norm_num) _
  have hq : q<1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr hp)
  have ht := (hasSum_geometric_of_lt_one hq₀.le hq).mul_left A
  have hD n y : ‖fderiv ℝ (v n) y‖ ≤ A*q^n := (schauderDyadicConvolution_uniform_estimates hc hp.le hH hh n).1 y
  have hD₀ n : ‖fderiv ℝ (v n) x‖ ≤ 2*M*schauderAnnulusDerivativeMoment 0 := by
    have h := schauderDyadicConvolution_uniform_estimates (α:=0) hc le_rfl (mul_nonneg zero_le_two hM)
      (fun x y => by simp only [Real.rpow_zero,mul_one];exact (norm_sub_le _ _).trans (by linarith [hsup x,hsup y])) n
    simpa only [neg_zero,Real.rpow_zero,one_pow,mul_one] using h.1 x
  obtain ⟨hf,_,_,_,_⟩ := schauderFarConvolution_estimates hc (hc.integrable_of_hasCompactSupport hs)
  have dh := (hf.differentiable (by norm_num) x).hasFDerivAt.add
    (hasFDerivAt_tsum ht.summable (fun n y => ((schauderDyadicConvolution_contDiff_two hc n).differentiable (by norm_num) y).hasFDerivAt)
    hD (schauderDyadicVelocity_summable hc hs 0) x)
  have full : (fun x => ∫ y, biotIntegrand ω x y) = _ := funext (biotIntegrand_integral_eq_far_add_tsum hc hs)
  rw [full]
  change ‖fderiv ℝ (biotKernelConvolution ω schauderFarKernel + fun y => ∑' n,v n y) x‖ ≤ _
  rw [dh.fderiv]
  let a := fun n => fderiv ℝ (v n) x
  have summ : Summable a := Summable.of_norm_bounded ht.summable (fun n => hD n x)
  change ‖fderiv ℝ (biotKernelConvolution ω schauderFarKernel) x+∑' n,a n‖≤_
  rw [←summ.sum_add_tsum_nat_add N]
  have head : ‖∑ n ∈ Finset.range N,a n‖ ≤ N*(2*M*schauderAnnulusDerivativeMoment 0) :=
    (norm_sum_le _ _).trans (by simpa using Finset.sum_le_sum (s:=Finset.range N) (fun n _ => hD₀ n))
  have tail : ‖∑' n,a (n+N)‖ ≤ (A*q^N)*(1-q)⁻¹ := by
    apply tsum_of_norm_bounded ((hasSum_geometric_of_lt_one hq₀.le hq).mul_left (A*q^N))
    intro n;exact (hD (n+N) x).trans_eq (by rw [pow_add];ring)
  exact (norm_add_le ..).trans ((add_le_add (hfar x) ((norm_add_le ..).trans (add_le_add head tail))).trans_eq (by dsimp only [A,q];ring))

/-- Logarithmic control with a uniform L¹ bound per unit of vorticity amplitude. -/
theorem biotSavart_logarithmic_gradient_of_integral {α : ℝ} (hp : 0<α) {V : ℝ} (hV : 0≤V) :
    ∃ C : ℝ, 0<C ∧ ∀ {ω : Space → Space} {M H : ℝ}, Continuous ω →
      HasCompactSupport ω → (∫ y, ‖ω y‖) ≤ V*M → 0≤M → 0≤H → (∀ x, ‖ω x‖≤M) →
      (∀ x y, ‖ω x-ω y‖≤H*‖x-y‖^α) → ∀ x,
      ‖fderiv ℝ (fun x => (4*Real.pi)⁻¹ • ∫ y, biotIntegrand ω x y) x‖ ≤
        C*(1+M)*(1+log (1+H)) := by
  obtain ⟨B,hB,hker⟩ := schauderFarKernel_uniform_bounds
  let W := schauderAnnulusDerivativeMoment α
  let W₀ := schauderAnnulusDerivativeMoment 0
  let a := α*log 2
  let q := (2:ℝ)^(-α)
  let d := (1-q)⁻¹
  let c := ‖(4*Real.pi)⁻¹‖
  have ha : 0<a := mul_pos hp (log_pos (by norm_num))
  have hq : q<1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr hp)
  have hd : 0≤d := inv_nonneg.mpr (sub_nonneg.mpr hq.le)
  have hW : 0≤W := schauderAnnulusDerivativeMoment_nonneg α
  have hW₀ : 0≤W₀ := schauderAnnulusDerivativeMoment_nonneg 0
  have hc : 0<c := by exact norm_pos_iff.mpr (inv_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero))
  let K := 1+B*V+2*W₀*(1+a⁻¹)+W*d
  have hK : 0<K := by dsimp only [K];positivity
  refine ⟨c*K,mul_pos hc hK,?_⟩
  intro ω M H hw hs' hv hM hH sup hh x
  let l := log (1+H)
  have hl : 0≤l := log_nonneg (by linarith)
  let N := ⌈l/a⌉₊
  have nlo : l/a ≤ (N:ℝ) := Nat.le_ceil _
  have nhi : (N:ℝ) ≤ l/a+1 := (Nat.ceil_lt_add_one (div_nonneg hl ha.le)).le
  have decay : H*q^N ≤ 1 := by
    have hlog : l ≤ (N:ℝ)*a := (div_le_iff₀ ha).mp nlo
    have qexp : q=exp (-a) := by rw [show q=(2:ℝ)^(-α) from rfl,Real.rpow_def_of_pos (by norm_num)];congr 1;dsimp [a];ring
    have hpow : q^N ≤ exp (-l) := by
      rw [qexp,←Real.exp_nat_mul,Real.exp_le_exp];linarith
    have h' := mul_le_mul_of_nonneg_left hpow hH
    rw [Real.exp_neg,show exp l=1+H from Real.exp_log (by linarith)] at h'
    exact h'.trans (by rw [←div_eq_mul_inv,div_le_one (by linarith)];linarith)
  have hi := hw.integrable_of_hasCompactSupport (μ:=volume) hs'
  obtain ⟨_,hfar,_⟩ := schauderFarConvolution_estimates_of_kernel_bound hw hi hB hker
  have bound := derivative_annuli_split hp hH hw hs' hM sup hh hfar N x
  let u := fun y => ∫ z,biotIntegrand ω y z
  have du : fderiv ℝ (fun y => (4*Real.pi)⁻¹ • u y) x = (4*Real.pi)⁻¹ • fderiv ℝ u x := by
    letI := invertibleOfNonzero (show (4*Real.pi)⁻¹≠0 from inv_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero))
    exact fderiv_const_smul_of_invertible ((4*Real.pi)⁻¹)
  rw [du,norm_smul]
  have ht : H*W*q^N*d ≤ W*d := by
    calc _ = (H*q^N)*(W*d) := by ring
         _ ≤ 1*(W*d) := mul_le_mul_of_nonneg_right decay (mul_nonneg hW hd)
         _ = _ := one_mul _
  have hN : (N:ℝ) ≤ (1+a⁻¹)*(1+l) := by rw [div_eq_mul_inv] at nhi; linarith only [nhi,hl,inv_nonneg.mpr ha.le, show (1+a⁻¹)*(1+l)=1+l+a⁻¹+l*a⁻¹ by ring]
  have F := mul_le_mul_of_nonneg_left hv hB
  have G := mul_le_mul_of_nonneg_right hN (mul_nonneg (mul_nonneg zero_le_two hM) hW₀)
  change c*_ ≤ c*K*(1+M)*(1+l)
  rw [show c*K*(1+M)*(1+l) = c*(K*((1+M)*(1+l))) by ring]
  apply mul_le_mul_of_nonneg_left _ hc.le
  refine bound.trans ?_
  change B*(∫ y, ‖ω y‖) + (N:ℝ)*(2*M*W₀) + H*W*q^N*d ≤ _
  refine (add_le_add (add_le_add F G) ht).trans ?_
  dsimp only [K]
  have h1 : B*V*M ≤ B*V*((1+M)*(1+l)) := by apply mul_le_mul_of_nonneg_left _ (mul_nonneg hB hV); nlinarith [mul_nonneg hM hl]
  have h2 : (1+a⁻¹)*(1+l)*(2*M*W₀) ≤ (2*W₀*(1+a⁻¹))*((1+M)*(1+l)) := by
    calc _ = 2*W₀*(1+a⁻¹)*(M*(1+l)) := by ring
         _ ≤ _ := by gcongr;linarith
  have h3 : W*d ≤ W*d*((1+M)*(1+l)) := le_mul_of_one_le_right (mul_nonneg hW hd) (by nlinarith [mul_nonneg hM hl])
  nlinarith only [h1,h2,h3,mul_nonneg (add_nonneg zero_le_one hM) (add_nonneg zero_le_one hl)]

/-- On a fixed support ball the constant only depends on its radius and α. -/
theorem biotSavart_logarithmic_gradient {α : ℝ} (hp : 0<α) (S : ℝ) :
    ∃ C : ℝ, 0<C ∧ ∀ {ω : Space → Space} {M H : ℝ}, Continuous ω →
      tsupport ω ⊆ closedBall 0 S → 0≤M → 0≤H → (∀ x, ‖ω x‖≤M) →
      (∀ x y, ‖ω x-ω y‖≤H*‖x-y‖^α) → ∀ x,
      ‖fderiv ℝ (fun x => (4*Real.pi)⁻¹ • ∫ y, biotIntegrand ω x y) x‖ ≤
        C*(1+M)*(1+log (1+H)) := by
  obtain ⟨C,hC,K⟩ := biotSavart_logarithmic_gradient_of_integral hp
    (ENNReal.toReal_nonneg (a := volume (closedBall (0:Space) S)))
  refine ⟨C,hC,?_⟩
  intro ω M H hw hs hM hH sup hh
  exact K hw (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _)
    ((subset_tsupport _).trans hs)) (integral_norm_le_of_tsupport_subset_closedBall hw hs sup) hM hH sup hh

end
end EulerBlowup
