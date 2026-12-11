import EulerBlowup.FirstRingRadius
import EulerBlowup.GreenPairEvolution
import EulerBlowup.GreenCylinder

/-! Propagation of the Green integral for the first vortex ring. -/
namespace EulerBlowup
open Set MeasureTheory Real
noncomputable section
local notation "Plane" => ℝ × ℝ
local notation "Upper" => SProd.sprod (Ioi (0:ℝ)) (Ioi (0:ℝ))

private theorem first_ring_pair_error {α : ℝ} (hp : 0<α) (hα : α<1/3) :
    let P := (10:ℝ)^22*lambda α
    let B := 50*(P*((2:ℝ)^(1+1)-1))^(2/3-2*α)*exp (-(15*beta α/α+2-7*beta α)*lambda α*((2:ℝ)^1-1))
    (4*π*(2*(600*P^16)*(7000*P^16)*B))*(2*P^8) <
      exp (-100:ℝ)*initialR α 0^(3+α) := by
  let P := (10:ℝ)^22*lambda α
  let d := beta α*lambda α
  have hl := lambda_pos α hp hα
  have hb := beta_pos α hα
  have hd : 76800 ≤ d := beta_mul_lambda_ge α hp hα
  have hd₁ : 1 ≤ d := by linarith
  have hβ : beta α ≤ 1/16 := by unfold beta;linarith
  have hP : 1≤P := one_le_mul_of_one_le_of_one_le (by norm_num)
    (by nlinarith [mul_le_mul_of_nonneg_right hβ hl.le] : 1 ≤ lambda α)
  have hPp : 0<P := zero_lt_one.trans_le hP
  have hdec : exp (-(15*beta α/α+2-7*beta α)*lambda α) ≤ exp (-d/3) := by
    apply exp_le_exp.mpr
    have he : beta α/3 ≤ 15*beta α/α+2-7*beta α := by linarith [div_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤15) hb.le) hp.le]
    dsimp [d];nlinarith only [mul_le_mul_of_nonneg_right he hl.le]
  have hf : (P*3)^(2/3-2*α) ≤ P*3 := by
    exact (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith : 2/3-2*α≤1)).trans_eq (Real.rpow_one _)
  have hR : initialR α 0 = 1/P^2 := by norm_num [initialR,initialZ_zero,P]
  have hR₁ : initialR α 0 ≤ 1 := by simpa using initialR_le_initialZ α hp hα 0
  have hR' : (initialR α 0)^4 ≤ initialR α 0^(3+α) := by
    rw [←Real.rpow_ofNat (initialR α 0) 4]
    exact Real.rpow_le_rpow_of_exponent_ge (initialR_pos α hp hα 0) hR₁ (by linarith)
  have ht : P ≤ (10:ℝ)^22*d^2 := by
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    have H := stage_polynomial_scale_lt hp hα 0
    norm_num at H;change _ ≤ (beta α*lambda α)^2
    linarith
  have hpow : (10:ℝ)^11*P^49 ≤ (10:ℝ)^1100*d^150 := by
    calc _ ≤ (10:ℝ)^11*((10:ℝ)^22*d^2)^49 := by gcongr
         _ = (10:ℝ)^1089*d^98 := by rw [mul_pow,←pow_mul,←pow_mul,←mul_assoc,←pow_add]
         _ ≤ (10:ℝ)^1100*d^150 := mul_le_mul (pow_le_pow_right₀ (by norm_num) (by norm_num)) (pow_le_pow_right₀ hd₁ (by norm_num)) (by positivity) (by positivity)
  have hsmall := exponential_error_absorption hd
  have H := (mul_le_mul_of_nonneg_right hpow (exp_pos (-d/3)).le).trans_lt (hsmall.1.trans (exp_lt_exp.mpr (by norm_num : (-21000:ℝ)< -100)))
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left hR' (exp_pos _).le)
  rw [hR,div_pow,one_pow,←pow_mul]
  change 4*π*(2*(600*P^16)*(7000*P^16)*(50*(P*((2:ℝ)^(1+1)-1))^(2/3-2*α)*exp (-(15*beta α/α+2-7*beta α)*lambda α*((2:ℝ)^1-1))))*(2*P^8) < _
  norm_num only [Nat.reduceAdd, pow_one, Nat.reduceMul]
  rw [mul_one,mul_one_div]
  apply (lt_div_iff₀ (pow_pos hPp 8)).2
  calc _ ≤ 4*4*(2*(600*P^16)*(7000*P^16)*(50*(P*3)*exp (-d/3)))*(2*P^8)*P^8 := by gcongr; exact pi_lt_four.le
       _ ≤ (10:ℝ)^11*P^49*exp (-d/3) := by ring_nf;gcongr;norm_num
       _ < _ := H

/-- On the first time subinterval the error in the transported Green integral
is smaller than exp(−100) times its initial normalization. Only radii of
strictly finer vortex rings occur in the bootstrap premise. -/
theorem euler_first_ring_energy {α b : ℝ} (χ : RingCutoff) (hp : 0<α) (hα : α<1/3)
    {I : Set ℝ} {u₀ : Space → Space} {u : Space → ℝ → Space} {p : Space → ℝ → ℝ}
    {φ : Plane → ℝ → Plane} {q : ℝ → ℝ → ℝ → ℝ}
    (he : ClassicalEulerOn α I u₀ u p) (hn : NoSwirlOn I u) (hf : IsMeridionalFlowOn I u φ)
    (hI : Icc 0 b ⊆ I)
    (hrep : ∀ t∈Icc 0 b, (u · t) = fun x => (4*π)⁻¹ • ∫ y, biotIntegrand (azimuthalVorticity (q t)) x y)
    (hq : ∀ t∈Icc 0 b, Continuous (azimuthalVorticity (q t)) ∧ HasCompactSupport (azimuthalVorticity (q t)) ∧ ∀ r z, q t r (-z) = -q t r z)
    (ht : ∀ t∈Icc 0 b, ∀ Y∈Upper, q t (φ Y t).1 (φ Y t).2 = (φ Y t).1/Y.1*initialVorticity α χ Y.1 Y.2)
    (hrad : ∀ t∈Icc 0 b, ∀ k > 0, ∀ Y∈upperRing α χ k,
      (φ Y t).1 ≤ 5*exp (-2*(1-3*beta α)*lambda α*((2:ℝ)^k-1))*initialZ α k)
    (hcap : b ≤ 2*((10:ℝ)^22*lambda α)^8) {s : ℝ} (hs : s∈Icc 0 b) :
    let μ := ringMeasure α χ 0
    ringGreenEnergy μ φ s < (80+exp (-100))*initialR α 0^(3+α)*μ.real univ := by
  let μ := ringMeasure α χ 0
  letI := ringMeasure_isFiniteMeasure α χ 0 hp hα
  let E := ringGreenEnergy μ φ
  let P := (10:ℝ)^22*lambda α
  let B := 50*(P*((2:ℝ)^(1+1)-1))^(2/3-2*α)*exp (-(15*beta α/α+2-7*beta α)*lambda α*((2:ℝ)^1-1))
  let D := 2*(600*P^16)*(7000*P^16)*B
  let m := μ.real univ
  let R := initialR α 0
  have hm : 0<m := lt_of_lt_of_le (by positivity [initialR_pos α hp hα 0,initialZ_pos α 0] : 0 < initialR α 0^(1+α)*initialZ α 0/16) (ringMeasure_mass_lower α χ 0 hp hα)
  have hR := initialR_pos α hp hα 0
  have hR₁ : R≤1 := by simpa using initialR_le_initialZ α hp hα 0
  have hl := lambda_pos α hp hα
  have hP : 1≤P := one_le_mul_of_one_le_of_one_le (by norm_num)
    (by have hb : beta α≤1 := by unfold beta;linarith
        linarith [beta_mul_lambda_ge α hp hα,mul_le_of_le_one_left hl.le hb])
  have hP₁ : 1≤P^16 := one_le_pow₀ hP
  have hB : 0≤B := by dsimp [B,P];norm_num;positivity
  have hD : 0≤D := by dsimp [D];positivity
  have hplane (t : ℝ) (h : t∈Icc 0 b) (r : ℝ) : u (meridionalEmbedding (r,0)) t 2=0 := by
    change (u · t) _ 2=0
    rw [hrep t h];exact biotSavart_equatorial_zero (hq t h).1 (hq t h).2.1 (hq t h).2.2 r
  have geom (t) (h : t∈Icc 0 b) := meridionalFlow_image he hn hf h.1 ((Icc_subset_Icc_right h.2).trans hI)
    (fun t' h' => hplane t' (Icc_subset_Icc_right h.2 h'))
  obtain ⟨hc,hd⟩ := euler_ringGreenEnergy_evolution χ hp hα 0 he hn hf hI hrep hq (fun t h Y hy => ht t h Y ⟨hy.1,hy.2.1⟩)
  have hderiv (t : ℝ) (h : t∈Ioo 0 b) : deriv E t ≤ 4*π*D*m := by
    let X := fun Y => meridionalEmbedding (φ Y t)
    let W := fun Y => transportedRingVelocity α χ (φ · t) (q t) 0 (X Y)
    let V := fun Y => u (X Y) t-W Y
    let f := fun Y => (φ Y t).1*(-W Y 2*V Y 0+W Y 0*V Y 2)
    have eq : HasDerivAt E (4*π*(∫ Y, f Y ∂μ)) t := (hd t h).2
    have h' := Ioo_subset_Icc_self h
    have G := geom t h'
    have H : ∀ᵐ Y ∂μ, ‖f Y‖ ≤ D := by
      filter_upwards [ringMeasure_ae_mem_upperRing α χ 0] with Y hy
      have hpY (y : Plane) (hh : y∈upperRing α χ 0) := G.2.2.mapsTo (show y∈Upper from ⟨hh.1,hh.2.1⟩)
      have hr : 0 < (φ Y t).1 := (hpY Y hy).1
      have hcomponent : (X Y) 0=(φ Y t).1 := by simp [X,meridionalEmbedding_coords]
      have hr' : (φ Y t).1 ≤ 600*P^16 := (le_abs_self _).trans (hcomponent ▸ PiLp.norm_apply_le (X Y) 0 |>.trans
        (euler_first_ring_radius χ hp hα he hn hf hI hrep hq ht hrad hcap h' Y hy).le)
      have hv : ‖V Y‖ ≤ B := by
        change ‖u (X Y) t - W Y‖ ≤ B
        rw [congrFun (hrep t h') (X Y)]
        exact first_ring_other_velocity χ hp hα (hq t h').1 (hq t h').2.1 (hq t h').2.2
          ((hf.2.1 t (hI h')).differentiable one_ne_zero) G.2.1 G.2.2.mapsTo G.2.2.surjOn
          (fun y => euler_meridional_volume he hn hf hI y h') (ht t h') (hrad t h') (X Y)
      have hw := transportedRingVelocity_radial_scale χ hp hα 0 (hq t h').1 (hq t h').2.1 (hq t h').2.2
        (fun y _ => (hf.2.1 t (hI h')).differentiable one_ne_zero y) G.2.1.injOn (fun y hh => hpY y hh)
        (fun y _ => euler_meridional_volume he hn hf hI y h') (fun y hh => ht t h' y ⟨hh.1,hh.2.1⟩)
        (φ Y t) hr.le
      simp only [initialZ_zero,one_mul,one_rpow,mul_one] at hw
      have hW : ‖W Y‖ ≤ 7000*P^16 := hw.trans (by
        have h₁ := rpow_le_one hR.le hR₁ hp.le
        have h₂ := rpow_le_one hR.le hR₁ (by linarith : 0≤α+1/3)
        have hb := mul_le_mul_of_nonneg_right h₁ (sqrt_nonneg (φ Y t).1)
        change 11*R^α*sqrt (φ Y t).1+11*R^(α+1/3) ≤ _
        nlinarith only [h₁,h₂,hb,hr',hP₁,sq_nonneg (sqrt (φ Y t).1-1),sq_sqrt hr.le])
      have uf (i : Fin 3) : |W Y i|≤7000*P^16 := (PiLp.norm_apply_le (W Y) i).trans hW
      have vf (i : Fin 3) : |V Y i|≤B := (PiLp.norm_apply_le (V Y) i).trans hv
      simp only [f,Real.norm_eq_abs,abs_mul,abs_of_pos hr]
      calc _ ≤ (600*P^16)*(|-(W Y 2)*V Y 0|+|W Y 0*V Y 2|) :=
            mul_le_mul hr' (abs_add_le ..) (abs_nonneg _) (by positivity)
           _ ≤ (600*P^16)*((7000*P^16)*B+(7000*P^16)*B) := by
             simp only [abs_mul,abs_neg];gcongr <;> first | apply uf | apply vf
           _ = D := by dsimp [D];ring
    have hall := norm_integral_le_of_norm_le (integrable_const (μ:=μ) D) H
    rw [integral_const,smul_eq_mul] at hall
    rw [eq.deriv]
    change 4*π*(∫ Y, f Y ∂μ) ≤ _
    have hab := (le_abs_self _).trans hall
    calc _ ≤ 4*π*(m*D) := mul_le_mul_of_nonneg_left hab (by positivity)
         _ = _ := by ring
  have hinc : E s-E 0 ≤ (4*π*D*m)*s := by
    rcases eq_or_lt_of_le hs.1 with e | e
    · simp [←e]
    have incl : Ioo 0 s ⊆ Ioo 0 b := Ioo_subset_Ioo_right hs.2
    obtain ⟨t,h,hslope⟩ := exists_deriv_eq_slope E e (hc.mono (Icc_subset_Icc_right hs.2))
      (fun t h => (hd t (incl h)).2.differentiableAt.differentiableWithinAt)
    rw [sub_zero] at hslope
    exact (div_le_iff₀ e).mp (hslope ▸ hderiv t (incl h))
  have h0 : E 0 ≤ 80*R^(3+α)*m := by simpa [E,ringGreenEnergy,hf.1,m,R,μ] using initial_ring_pair_le χ hp hα 0
  have herr := (mul_le_mul_of_nonneg_left (hs.2.trans hcap) (by positivity : 0≤4*π*D)).trans_lt
    (first_ring_pair_error hp hα)
  have hsmall := mul_lt_mul_of_pos_right herr hm
  change E s < _
  linarith only [hinc,h0,hsmall]

end
end EulerBlowup
