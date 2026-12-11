import EulerBlowup.BiotSavartRecovery
import EulerBlowup.SchauderQuantitative

/-! Uniform energy control for continuously varying vorticity in a fixed ball. -/
namespace EulerBlowup
open Set Filter MeasureTheory Metric
open scoped Topology
noncomputable section

/-- The L² norm of the velocity is bounded by a constant depending only on
the support radius times the uniform norm of the source. -/
theorem biotSavart_uniform_energy_estimate (S : ℝ) :
    ∃ C : ℝ, 0<C ∧ ∀ {ω : Space → Space} {M : ℝ}, Continuous ω →
      tsupport ω ⊆ closedBall 0 S → 0≤M → (∀ x, ‖ω x‖≤M) →
      eLpNorm (fun x => (4*Real.pi)⁻¹ • ∫ y, biotIntegrand ω x y) 2 volume ≤ ENNReal.ofReal (C*M) := by
  classical
  obtain ⟨N,hN,hnear⟩ := biotIntegrand_integral_uniform_bound
  let R := max 1 S
  have hR : 0<R := zero_lt_one.trans_le (le_max_left ..)
  let V := (volume (closedBall (0:Space) S)).toReal
  let c := ‖(4*Real.pi)⁻¹‖
  let D := c*(N+V)+4*c*V
  have hV : 0≤V := ENNReal.toReal_nonneg
  have hc : 0≤c := norm_nonneg _
  have hD : 0≤D := by dsimp only [D];positivity
  let K := closedBall (0:Space) (2*R)
  let F := fun x:Space => if x∈K then D else D*(‖x‖^2)⁻¹
  have hm : Measurable F := Measurable.ite isClosed_closedBall.measurableSet measurable_const
    (measurable_const.mul ((continuous_norm.measurable.pow_const 2).inv))
  have fpos x : 0≤F x := by dsimp only [F];split <;> positivity
  have lp : MemLp F 2 volume := by
    apply (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).2
    have inside := (integrableOn_const (μ:=volume) (s:=K) (C:=D^2) measure_closedBall_lt_top.ne).integrable_indicator isClosed_closedBall.measurableSet
    have outside := (integrable_exterior_inverse_fourth (A:=2*R) (by positivity)).const_mul (D^2)
    apply (inside.add outside).congr
    apply Eventually.of_forall; intro x
    by_cases hx : x∈K
    · have hx' : ‖x‖ ≤ 2*R := by simpa [K] using hx
      simp [F,hx,if_neg (not_lt.mpr hx'),Real.norm_eq_abs,sq_abs]
    · have hx' : 2*R < ‖x‖ := lt_of_not_ge (fun h => hx (by simpa [K] using h))
      simp [F,hx,hx',Real.norm_eq_abs,sq_abs,mul_pow,← inv_pow,← pow_mul]
  let C := (eLpNorm F 2 volume).toReal + 1
  refine ⟨C,by dsimp only [C];positivity,?_⟩
  intro ω M hw hs hM hbound
  have compact := HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _) ((subset_tsupport _).trans hs)
  have vol : (∫ y, ‖ω y‖) ≤ V*M := integral_norm_le_of_tsupport_subset_closedBall hw hs hbound
  have upper x : ‖(4*Real.pi)⁻¹ • ∫ y, biotIntegrand ω x y‖ ≤ M * F x := by
    by_cases hx : x∈K
    · rw [show F x = D from if_pos hx,norm_smul]
      have h := hnear (hw.integrable_of_hasCompactSupport (μ:=volume) compact) hbound x
      calc
        _ ≤ c*(M*N+V*M) := mul_le_mul_of_nonneg_left (h.trans (add_le_add le_rfl vol)) hc
        _ = M*(c*(N+V)) := by ring
        _ ≤ M*D := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) hM
    · have hx' : 2*R ≤ ‖x‖ := (lt_of_not_ge (fun h => hx (by simpa [K] using h))).le
      have bound := biotSavart_inverse_square_bound hw compact hR (fun y hy =>
        (show ‖y‖≤S from by simpa only [mem_closedBall,dist_zero_right] using hs (subset_tsupport _ hy)).trans (le_max_right ..)) x hx'
      rw [show F x = D*(‖x‖^2)⁻¹ from if_neg hx]
      refine bound.trans ?_
      calc
        _ ≤ (4*c*(V*M))*(‖x‖^2)⁻¹ := by gcongr
        _ ≤ _ := by dsimp only [D];nlinarith [mul_nonneg (mul_nonneg (mul_nonneg hM hc) (add_nonneg hN hV)) (inv_nonneg.mpr (sq_nonneg ‖x‖))]
  calc
    _ ≤ eLpNorm (M • F) 2 volume := eLpNorm_mono (fun x => by simpa only [Pi.smul_apply,Real.norm_eq_abs,smul_eq_mul,abs_of_nonneg (mul_nonneg hM (fpos x))] using upper x)
    _ = ENNReal.ofReal M * eLpNorm F 2 volume := by rw [eLpNorm_const_smul];simp [Real.enorm_eq_ofReal hM]
    _ ≤ ENNReal.ofReal (C*M) := by
      rw [mul_comm C M,ENNReal.ofReal_mul hM]
      gcongr
      rw [←ENNReal.ofReal_toReal lp.2.ne]
      exact ENNReal.ofReal_le_ofReal (by dsimp only [C];linarith)

/-- Strong continuity of compactly supported vorticity at the original exponent
implies continuity in the exact velocity topology of the theorem statement. -/
theorem biotSavart_continuousVelocityOn {α S : ℝ} (hα : 0 < α) (hα₁ : α < 1)
    {I : Set ℝ} {ω : ℝ → Space → Space}
    (hc : ∀ t ∈ I, Continuous (ω t))
    (hs : ∀ t ∈ I, tsupport (ω t) ⊆ closedBall 0 S)
    (hh : ∀ t ∈ I, ∃ H : ℝ, 0 ≤ H ∧ ∀ x y, ‖ω t x-ω t y‖ ≤ H*‖x-y‖^α)
    (ht : ∀ t ∈ I, ∀ δ : ℝ, 0 < δ → ∀ᶠ s in 𝓝[I] t,
      (∀ x, ‖ω s x-ω t x‖ ≤ δ) ∧
      ∀ x y, ‖(ω s x-ω t x)-(ω s y-ω t y)‖ ≤ δ*‖x-y‖^α) :
    ContinuousVelocityOn α I (fun x t => (4*Real.pi)⁻¹ • ∫ y, biotIntegrand (ω t) x y) := by
  let v := fun t (x:Space) => (4*Real.pi)⁻¹ • ∫ y, biotIntegrand (ω t) x y
  have compact t (ht' : t ∈ I) : HasCompactSupport (ω t) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _) ((subset_tsupport _).trans (hs t ht'))
  obtain ⟨C,hC,sch⟩ := biotSavart_uniform_holder_sub_estimates hα hα₁ S
  obtain ⟨B,hB,energy⟩ := biotSavart_uniform_energy_estimate S
  have hd t (h : t ∈ I) : Differentiable ℝ (v t) := by
    obtain ⟨H,hH,D⟩ := hh t h
    obtain ⟨M,hM'⟩ := (compact t h).exists_bound_of_continuous (hc t h)
    have hM := (norm_nonneg (ω t 0)).trans (hM' 0)
    obtain ⟨K,hK,K'⟩ := biotSavart_uniform_holder_estimates hα hα₁ S
    exact (K' (hc t h) (hs t h) hM hH hM' D).1.differentiable one_ne_zero
  intro t hIt ε hε
  let δ := ε/(2*C+B+1)
  have hp : 0 < 2*C+B+1 := by linarith
  have hδ : 0 < δ := div_pos hε hp
  have ident : δ*(2*C+B+1)=ε := div_mul_cancel₀ _ hp.ne'
  have small : C*(δ+δ) ≤ ε := by nlinarith [mul_pos hδ hB]
  have smallL : B*δ < ε := by nlinarith [mul_pos hδ hC]
  filter_upwards [self_mem_nhdsWithin, ht t hIt δ hδ] with s hIs ht'
  obtain ⟨D,K⟩ := ht'
  let ξ := fun x => ω s x - ω t x
  have hball : tsupport ξ ⊆ closedBall 0 S := by
    apply closure_minimal _ isClosed_closedBall
    intro x hx
    by_contra hn
    have hsz : ω s x = 0 := by by_contra h;exact hn (hs s hIs (subset_tsupport _ h))
    have htz : ω t x = 0 := by by_contra h;exact hn (hs t hIt (subset_tsupport _ h))
    exact hx (by simp [ξ,hsz,htz])
  have eq (x:Space) : (4*Real.pi)⁻¹ • (∫ y, biotIntegrand ξ x y) = v s x-v t x := by
    dsimp only [ξ,v]
    simp_rw [biotIntegrand_sub]
    rw [integral_sub (biotIntegrand_integrable (hc s hIs) (compact s hIs) x)
      (biotIntegrand_integrable (hc t hIt) (compact t hIt) x),smul_sub]
  have normL := energy ((hc s hIs).sub (hc t hIt)) hball hδ.le D
  rw [show (fun x => (4*Real.pi)⁻¹ • ∫ y, biotIntegrand ξ x y) = _ from funext eq] at normL
  obtain ⟨_,hD,hH⟩ := sch (hc s hIs) (hc t hIt) (hs s hIs) (hs t hIt) hδ.le hδ.le D K
  have der (x:Space) : fderiv ℝ (fun z => v s z-v t z) x =
      fderiv ℝ (v s) x-fderiv ℝ (v t) x := ((hd s hIs x).hasFDerivAt.sub (hd t hIt x).hasFDerivAt).fderiv
  refine ⟨normL.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hε).mpr smallL), fun x => ?_, fun x y => ?_⟩
  · exact ⟨((hD x).1).trans small, (der x ▸ (hD x).2).trans small⟩
  · change ‖(fderiv ℝ (v s) x-fderiv ℝ (v t) x)-(fderiv ℝ (v s) y-fderiv ℝ (v t) y)‖ ≤ _
    rw [←der,←der]
    exact (hH x y).trans (mul_le_mul_of_nonneg_right small (Real.rpow_nonneg (norm_nonneg _) _))

end
end EulerBlowup
