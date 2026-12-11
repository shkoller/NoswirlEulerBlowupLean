import EulerBlowup.InteriorStrain
import EulerBlowup.SupportVolume
import EulerBlowup.SchauderAnnulusCalculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Biot–Savart increments due to bounded vorticity in a ball. -/
namespace EulerBlowup
open Set MeasureTheory Metric Filter Real
noncomputable section

/-- A two-point estimate for the Newtonian gradient. Both endpoints are
allowed on the sphere of radius a. -/
theorem newtonGradient_increment {x y : Space} {a : ℝ} (ha : 0<a)
    (hx : a ≤ ‖x‖) (hy : a ≤ ‖y‖) :
    ‖newtonGradientKernel x - newtonGradientKernel y‖ ≤ 2*‖x-y‖/a^3 := by
  have px := ha.trans_le hx
  have py := ha.trans_le hy
  let g := fun x : Space => (1/‖x‖)^2 • x
  have H : ‖g x-g y‖ = (1/(‖x‖*‖y‖))*‖x-y‖ := by
    simpa only [g,dist_eq_norm,one_pow] using dist_div_norm_sq_smul (norm_pos_iff.mp px) (norm_pos_iff.mp py) (1:ℝ)
  have hg (w : Space) : newtonGradientKernel w = ‖w‖⁻¹ • g w := by
    simp [newtonGradientKernel,g,one_div,smul_smul,←inv_pow,←pow_succ']
  have hyg : ‖g y‖=‖y‖⁻¹ := by
    rw [show g y=(1/‖y‖)^2 • y from rfl,norm_smul,Real.norm_of_nonneg (sq_nonneg _)]
    field_simp [py.ne']
  have hdiff : |‖x‖⁻¹-‖y‖⁻¹| ≤ ‖x-y‖/(‖x‖*‖y‖) := by
    rw [inv_sub_inv px.ne' py.ne',abs_div,abs_of_pos (mul_pos px py)]
    exact div_le_div_of_nonneg_right (by simpa only [abs_sub_comm] using abs_norm_sub_norm_le x y) (mul_pos px py).le
  have hnorm : ‖newtonGradientKernel x-newtonGradientKernel y‖ ≤
      ‖x‖⁻¹*‖g x-g y‖ + |‖x‖⁻¹-‖y‖⁻¹| * ‖g y‖ := by
    rw [hg,hg,show ‖x‖⁻¹ • g x-‖y‖⁻¹ • g y =
      ‖x‖⁻¹ • (g x-g y)+(‖x‖⁻¹-‖y‖⁻¹) • g y by rw [smul_sub,sub_smul];abel]
    exact (norm_add_le _ _).trans_eq (by rw [norm_smul,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr px.le),Real.norm_eq_abs])
  rw [H,hyg] at hnorm
  have hc := add_le_add (le_refl (‖x‖⁻¹*(1/(‖x‖*‖y‖)*‖x-y‖))) (mul_le_mul_of_nonneg_right hdiff (inv_nonneg.mpr py.le))
  apply hnorm.trans (hc.trans ?_)
  have d₁ : a^3 ≤ ‖x‖*(‖x‖*‖y‖) := by
    simpa [pow_succ,mul_assoc] using mul_le_mul hx (mul_le_mul hx hy ha.le px.le) (mul_nonneg ha.le ha.le) px.le
  have d₂ : a^3 ≤ ‖y‖*(‖x‖*‖y‖) := by
    simpa [pow_succ,mul_assoc] using mul_le_mul hy (mul_le_mul hx hy ha.le px.le) (mul_nonneg ha.le ha.le) py.le
  have h₁ := div_le_div_of_nonneg_left (norm_nonneg (x-y)) (pow_pos ha 3) d₁
  have h₂ := div_le_div_of_nonneg_left (norm_nonneg (x-y)) (pow_pos ha 3) d₂
  calc _ = ‖x-y‖/(‖x‖*(‖x‖*‖y‖)) + ‖x-y‖/(‖y‖*(‖x‖*‖y‖)) := by ring
       _ ≤ _ := (add_le_add h₁ h₂).trans_eq (by ring)

private theorem biot_delta_bound {x x' y : Space} {a : ℝ} (ha : 0 < a)
    (hx : a ≤ ‖x-y‖) (hx' : a ≤ ‖x'-y‖) (ω : Space → Space) :
    ‖biotIntegrand ω x y-biotIntegrand ω x' y‖ ≤ ‖ω y‖*(2*‖x-x'‖/a^3) := by
  have H := newtonGradient_increment ha hx hx'
  rw [show x-y-(x'-y)=x-x' by abel] at H
  have eq (w : Space) : biotIntegrand ω w y = cartesianCrossCLM (ω y) (newtonGradientKernel (w-y)) := by
    rw [newtonGradientKernel,map_smul,cartesianCrossCLM_apply]; rfl
  rw [eq,eq,←map_sub,cartesianCrossCLM_apply]
  exact (norm_cartesianCross_le _ _).trans (mul_le_mul_of_nonneg_left H (norm_nonneg _))

private theorem biot_delta_far {x x' y : Space} {d : ℝ} (hd : 0 < d)
    (hdx : ‖x-x'‖ ≤ d) (hfar : 2*d ≤ ‖x-y‖) (ω : Space → Space) :
    ‖biotIntegrand ω x y-biotIntegrand ω x' y‖ ≤ 16*d*‖ω y‖/‖x-y‖^3 := by
  have hx : 0 < ‖x-y‖ := by linarith
  have hy : ‖x-y‖/2 ≤ ‖x'-y‖ := by
    have hh := norm_add_le (x-x') (x'-y)
    rw [sub_add_sub_cancel] at hh
    linarith
  apply (biot_delta_bound (by positivity : 0 < ‖x-y‖/2) (by linarith) hy ω).trans
  have h' := mul_le_mul_of_nonneg_right hdx (by positivity : 0≤16*‖ω y‖/‖x-y‖^3)
  calc _ = ‖x-x'‖*(16*‖ω y‖/‖x-y‖^3) := by ring
       _ ≤ _ := h'.trans_eq (by ring)

private def invSquareBall (a : ℝ) (x : Space) : ℝ := if ‖x‖ ≤ a then (‖x‖^2)⁻¹ else 0

private theorem invSquareBall_mass {a : ℝ} (ha : 0<a) :
    Integrable (invSquareBall a) ∧ ∫ x, invSquareBall a x = 4*π*a := by
  refine ⟨integrable_truncated_inverse_square a,?_⟩
  change (∫ x : Space, (fun r : ℝ => if r ≤ a then (r^2)⁻¹ else 0) ‖x‖) = _
  rw [integral_fun_norm_addHaar (volume : Measure Space) (fun r : ℝ => if r ≤ a then (r^2)⁻¹ else 0)]
  simp only [finrank_euclideanSpace_fin,Nat.reduceSub,nsmul_eq_mul,smul_eq_mul]
  have hi : (∫ r in Ioi (0:ℝ), r^2*(if r ≤ a then (r^2)⁻¹ else 0)) = a := by
    calc _ = ∫ r in Ioi (0:ℝ), (Ioc 0 a).indicator (fun _ => (1:ℝ)) r := by
            apply setIntegral_congr_fun measurableSet_Ioi
            intro r hr; have hr' : 0<r := hr
            by_cases h : r ≤ a
            · simp [h,indicator_of_mem (show r ∈ Ioc 0 a from ⟨hr',h⟩),hr'.ne']
            · simp [h]
         _ = a := by
            rw [setIntegral_indicator measurableSet_Ioc,inter_eq_right.mpr (fun _ h => h.1)]
            simp [Real.volume_real_Ioc_of_le ha.le]
  rw [hi]
  simp [Measure.real,ENNReal.toReal_ofReal (by positivity : 0≤Real.pi*4/3)]
  ring

private theorem invSquareBall_nonneg (a : ℝ) (y : Space) : 0 ≤ invSquareBall a y := by
  unfold invSquareBall; split <;> positivity

/-- The vorticity can be cut at any measurable subset of the ball. Only the
factor |y| in the source amplitude is used to obtain a linear increment at zero. -/
theorem interior_biot_increment_origin {ω : Space → Space} (hc : Continuous ω) (hs : HasCompactSupport ω)
    {D : Set Space} (hm : MeasurableSet D) {Q ρ : ℝ} (hQ : 0 ≤ Q) (hρ : 0 < ρ)
    (hD : ∀ y ∈ D, ‖y‖ ≤ ρ) (hω : ∀ y ∈ D, ‖ω y‖ ≤ Q*‖y‖)
    (x : Space) (hx : ‖x‖ ≤ ρ/2) :
    ‖(4*π)⁻¹ • (∫ y in D, biotIntegrand ω x y) -
      (4*π)⁻¹ • (∫ y in D, biotIntegrand ω 0 y)‖ ≤ 20*Q*ρ*‖x‖ := by
  by_cases hx₀ : x=0
  · simp [hx₀]
  let a := ‖x‖
  have ha : 0 < a := norm_pos_iff.mpr hx₀
  let N := fun y : Space => 3*Q*a*(invSquareBall (4*a) (x-y) + invSquareBall (3*a) y)
  let F := fun y : Space => 7*a*Q*invSquareBall ρ y
  obtain ⟨h₄,i₄⟩ := invSquareBall_mass (show 0 < 4*a by positivity)
  obtain ⟨h₃,i₃⟩ := invSquareBall_mass (show 0 < 3*a by positivity)
  obtain ⟨hr,ir⟩ := invSquareBall_mass hρ
  have h₄x := (integrable_comp_sub_left (invSquareBall (4*a)) x).2 h₄
  have hN : Integrable N := (h₄x.add h₃).const_mul _
  have hF : Integrable F := hr.const_mul _
  have hNp (y : Space) : 0 ≤ N y := mul_nonneg (by positivity) (add_nonneg (invSquareBall_nonneg ..) (invSquareBall_nonneg ..))
  have hFp (y : Space) : 0 ≤ F y := mul_nonneg (by positivity) (invSquareBall_nonneg ..)
  have H (y : Space) (hy : y ∈ D) : ‖biotIntegrand ω x y-biotIntegrand ω 0 y‖ ≤ N y+F y := by
    by_cases near : ‖y‖ ≤ 3*a
    · have hxy : ‖x-y‖ ≤ 4*a := by linarith [norm_sub_le x y,show ‖x‖=a from rfl]
      have hω' := (hω y hy).trans (mul_le_mul_of_nonneg_left near hQ)
      have H := (norm_sub_le _ _).trans (add_le_add (biotIntegrand_norm_le ω x y) (biotIntegrand_norm_le ω 0 y))
      apply H.trans ((le_add_of_nonneg_right (hFp y)).trans' ?_)
      simp only [N,invSquareBall,if_pos hxy,if_pos near,zero_sub,norm_neg]
      calc _ = ((‖x-y‖^2)⁻¹+(‖y‖^2)⁻¹)*‖ω y‖ := by ring
           _ ≤ _ := (mul_le_mul_of_nonneg_left hω' (by positivity)).trans_eq (by ring)
    · have hypos : 0<‖y‖ := by linarith
      have hxy : 2*‖y‖/3 ≤ ‖x-y‖ := by
        have ht := norm_add_le (y-x) x
        rw [sub_add_cancel,norm_sub_rev] at ht
        linarith [show ‖x‖=a from rfl]
      have H := biot_delta_bound (x' := 0) (by positivity : 0 < 2*‖y‖/3) hxy (by simp;linarith) ω
      rw [sub_zero] at H
      apply H.trans ((le_add_of_nonneg_left (hNp y)).trans' ?_)
      simp only [F,invSquareBall,if_pos (hD y hy)]
      calc _ ≤ Q*‖y‖*(2*a/(2*‖y‖/3)^3) := mul_le_mul_of_nonneg_right (hω y hy) (by positivity)
           _ = (27/4)*(a*Q*(‖y‖^2)⁻¹) := by field_simp;ring
           _ ≤ _ := (mul_le_mul_of_nonneg_right (by norm_num : (27/4:ℝ) ≤ 7) (by positivity : 0≤a*Q*(‖y‖^2)⁻¹)).trans_eq (by ring)
  have hd := (biotIntegrand_integrable hc hs x).integrableOn (s := D)
  have hz := (biotIntegrand_integrable hc hs 0).integrableOn (s := D)
  rw [←smul_sub,←integral_sub hd hz,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ (4*π)⁻¹),←div_eq_inv_mul]
  apply (div_le_iff₀ (by positivity : 0<4*π)).mpr
  apply (norm_integral_le_integral_norm _).trans
  apply (integral_mono_ae (hd.sub hz).norm (hN.add hF).integrableOn ((ae_restrict_mem hm).mono H)).trans
  apply (setIntegral_le_integral (hN.add hF) (ae_of_all _ fun y => add_nonneg (hNp y) (hFp y))).trans
  change (∫ y, N y + F y) ≤ _
  rw [integral_add hN hF]
  simp only [N,F,integral_const_mul,integral_add h₄x h₃,integral_sub_left_eq_self,i₄,i₃,ir]
  have h := mul_le_mul_of_nonneg_right (show a ≤ ρ/2 from hx) (show 0 ≤ 84*π*Q*a by positivity)
  dsimp [a] at *
  nlinarith only [h,mul_nonneg (mul_nonneg (mul_nonneg pi_pos.le hQ) hρ.le) (norm_nonneg x)]

private def inverseCubeShell (a b : ℝ) (x : Space) : ℝ :=
  if ‖x‖ ∈ Ioc a b then (‖x‖^3)⁻¹ else 0

private theorem invCubeShell_mass {a b : ℝ} (ha : 0<a) (hab : a≤b) :
    Integrable (inverseCubeShell a b) ∧ ∫ x, inverseCubeShell a b x = 4*π*log (b/a) := by
  have hb := ha.trans_le hab
  have hm : Measurable (inverseCubeShell a b) := by
    unfold inverseCubeShell
    exact Measurable.ite (measurable_id.norm measurableSet_Ioc) (measurable_id.norm.pow_const 3).inv measurable_const
  constructor
  · apply ((invSquareBall_mass hb).1.const_mul a⁻¹).mono' hm.aestronglyMeasurable
    apply ae_of_all
    intro x
    unfold inverseCubeShell
    by_cases h : ‖x‖ ∈ Ioc a b
    · rw [if_pos h,Real.norm_of_nonneg (by positivity),invSquareBall,if_pos h.2,pow_succ,mul_inv_rev]
      exact mul_le_mul_of_nonneg_right (inv_anti₀ ha h.1.le) (by positivity)
    · rw [if_neg h,norm_zero]; exact mul_nonneg (inv_nonneg.mpr ha.le) (invSquareBall_nonneg ..)
  · change (∫ x : Space, (fun r : ℝ => if r ∈ Ioc a b then (r^3)⁻¹ else 0) ‖x‖) = _
    rw [integral_fun_norm_addHaar (volume : Measure Space) (fun r : ℝ => if r ∈ Ioc a b then (r^3)⁻¹ else 0)]
    simp only [finrank_euclideanSpace_fin,Nat.reduceSub,nsmul_eq_mul,smul_eq_mul]
    have hi : (∫ r in Ioi (0:ℝ), r^2*(if r ∈ Ioc a b then (r^3)⁻¹ else 0)) = log (b/a) := by
      calc _ = ∫ r in Ioi (0:ℝ), (Ioc a b).indicator (fun r => r⁻¹) r := by
              apply setIntegral_congr_fun measurableSet_Ioi
              intro r h
              by_cases h' : r ∈ Ioc a b
              · simp only [if_pos h',indicator_of_mem h']; field_simp [(show 0<r from h).ne']
              · simp [h']
           _ = _ := by
              rw [setIntegral_indicator measurableSet_Ioc,inter_eq_right.mpr (show Ioc a b ⊆ Ioi 0 from fun _ h => ha.trans h.1),
                ← intervalIntegral.integral_of_le hab,integral_inv_of_pos ha hb]
    rw [hi]
    simp [Measure.real,ENNReal.toReal_ofReal (by positivity : 0≤Real.pi*4/3)]; ring

/-- Logarithmic increment for the two Cartesian observation points in the
inner half ball. The source may have an arbitrary measurable cut. -/
theorem interior_biot_log_increment {ω : Space → Space} (hc : Continuous ω) (hs : HasCompactSupport ω)
    {D : Set Space} (hm : MeasurableSet D) {Q ρ : ℝ} (hQ : 0 ≤ Q) (hρ : 0 < ρ)
    (hD : ∀ y ∈ D, ‖y‖ ≤ ρ) (hω : ∀ y ∈ D, ‖ω y‖ ≤ Q*ρ)
    (x x' : Space) (hx : ‖x‖ ≤ ρ/2) (hx' : ‖x'‖ ≤ ρ/2) :
    let d := ‖x-x'‖
    ‖(4*π)⁻¹ • (∫ y in D, biotIntegrand ω x y) -
      (4*π)⁻¹ • (∫ y in D, biotIntegrand ω x' y)‖ ≤ 16*Q*ρ*d*(1+log (ρ/d)) := by
  by_cases heq : x = x'
  · simp [heq]
  let d := ‖x-x'‖
  have hd : 0<d := norm_pos_iff.mpr (sub_ne_zero.mpr heq)
  have hdb : d ≤ ρ := by dsimp [d]; linarith [norm_sub_le x x']
  let N := fun y : Space => Q*ρ*(invSquareBall (2*d) (x-y)+invSquareBall (3*d) (x'-y))
  let F := fun y : Space => 16*d*(Q*ρ)*inverseCubeShell (2*d) (2*ρ) (x-y)
  obtain ⟨h₂,i₂⟩ := invSquareBall_mass (show 0<2*d by positivity)
  obtain ⟨h₃,i₃⟩ := invSquareBall_mass (show 0<3*d by positivity)
  obtain ⟨hf,it⟩ := invCubeShell_mass (show 0<2*d by positivity) (show 2*d≤2*ρ by linarith)
  have ha := (integrable_comp_sub_left _ x).2 h₂
  have hb := (integrable_comp_sub_left _ x').2 h₃
  have ht := (integrable_comp_sub_left _ x).2 hf
  have hN : Integrable N := (ha.add hb).const_mul _
  have hF : Integrable F := ht.const_mul _
  have hNp (y : Space) : 0 ≤ N y := mul_nonneg (by positivity) (add_nonneg (invSquareBall_nonneg ..) (invSquareBall_nonneg ..))
  have hFp (y : Space) : 0 ≤ F y := by
    dsimp [F,inverseCubeShell];split <;> positivity
  have H (y : Space) (hy : y ∈ D) : ‖biotIntegrand ω x y-biotIntegrand ω x' y‖ ≤ N y+F y := by
    by_cases near : ‖x-y‖ ≤ 2*d
    · have hn : ‖x'-y‖ ≤ 3*d := by
        have h := norm_add_le (x'-x) (x-y)
        rw [sub_add_sub_cancel,norm_sub_rev x' x] at h;linarith [show ‖x-x'‖=d from rfl]
      apply (norm_sub_le _ _).trans ((add_le_add (biotIntegrand_norm_le ω x y) (biotIntegrand_norm_le ω x' y)).trans ?_)
      apply (le_add_of_nonneg_right (hFp y)).trans'
      simp only [N,invSquareBall,if_pos near,if_pos hn]
      calc _ = ((‖x-y‖^2)⁻¹+(‖x'-y‖^2)⁻¹)*‖ω y‖ := by ring
           _ ≤ _ := (mul_le_mul_of_nonneg_left (hω y hy) (by positivity)).trans_eq (by ring)
    · have hfar : ‖x-y‖ ∈ Ioc (2*d) (2*ρ) := ⟨lt_of_not_ge near,by linarith [norm_sub_le x y,hD y hy]⟩
      apply (biot_delta_far hd (le_refl _) hfar.1.le ω).trans ((le_add_of_nonneg_left (hNp y)).trans' ?_)
      simp only [F,inverseCubeShell,if_pos hfar]
      exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hω y hy) (by positivity : 0≤16*d)) (by positivity)).trans_eq (by ring)
  have hi := (biotIntegrand_integrable hc hs x).integrableOn (s := D)
  have hj := (biotIntegrand_integrable hc hs x').integrableOn (s := D)
  dsimp only
  rw [←smul_sub,←integral_sub hi hj,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ (4*π)⁻¹),←div_eq_inv_mul]
  apply (div_le_iff₀ (by positivity : 0<4*π)).mpr
  apply (norm_integral_le_integral_norm _).trans
  apply (integral_mono_ae (hi.sub hj).norm (hN.add hF).integrableOn ((ae_restrict_mem hm).mono H)).trans
  apply (setIntegral_le_integral (hN.add hF) (ae_of_all _ fun y => add_nonneg (hNp y) (hFp y))).trans
  change (∫ y, N y+F y) ≤ _
  rw [integral_add hN hF]
  simp only [N,F,integral_const_mul,integral_add ha hb,integral_sub_left_eq_self,i₂,i₃,it]
  rw [show 2*ρ/(2*d)=ρ/d by ring]
  have h := mul_nonneg (mul_nonneg (mul_nonneg hQ hρ.le) hd.le) pi_pos.le
  dsimp [d] at *
  nlinarith only [h]

end
end EulerBlowup
