import EulerBlowup.CoarseFlowEquation
import EulerBlowup.FinerForcing

/-! The axial particle equation after subtracting the self-induced velocity
and differentiating the inverse square of the indexed clock. -/
namespace EulerBlowup
open Set MeasureTheory Real
noncomputable section
local notation "Plane" => ℝ × ℝ
local notation "Upper" => SProd.sprod (Ioi (0:ℝ)) (Ioi (0:ℝ))

theorem active_axial_flow_error {α s : ℝ} (χ : RingCutoff) (hp : 0<α) (hα : α<1/3)
    (n : ℕ) {φ : Plane → ℝ → Plane} {q : ℝ → ℝ → ℝ} (hd : Differentiable ℝ (φ · s))
    (hi : Function.Injective (φ · s)) (honto : SurjOn (φ · s) Upper Upper)
    (hpos : ∀ Y∈Upper, 0<(φ Y s).1 ∧ 0<(φ Y s).2)
    (hj : ∀ Y, (φ Y s).1*LinearMap.det (fderiv ℝ (φ · s) Y).toLinearMap=Y.1)
    (ht : ∀ Y∈Upper, q (φ Y s).1 (φ Y s).2=(φ Y s).1/Y.1*initialVorticity α χ Y.1 Y.2)
    (hc : Continuous (azimuthalVorticity q)) (hs : HasCompactSupport (azimuthalVorticity q))
    (ho : ∀ r z, q r (-z) = -q r z) (hq : Measurable (Function.uncurry q))
    (J : ℝ) (hJ : 0<J) (hJ₁ : J≤1) (hclock : -log J≤lambda α*((2:ℝ)^(n+1)-1)+1)
    (hfine : ∀ k>n+1, ∀ Y∈upperRing α χ k, (φ Y s).1 ≤ 5*supportClockFloor α k*initialZ α k)
    (hsource : let C := 4000*sqrt (lambda α*((2:ℝ)^(n+2)-1))
      let K := 5*C*(initialR α n^(α-1)*supportClockFloor α n*initialZ α (n+1))
      let ρ := stageInteriorRadius α n J
      ∀ y∈reflectedCylindricalRing (coarseInteriorImage α χ (φ · s) n ρ),
        ‖y‖<ρ ∧ ‖azimuthalVorticity q y‖*ρ ≤ K*cylindricalRadius y)
    (Y : Plane) (hY : Y∈upperRing α χ (n+1))
    (hobs : meridionalRadius (φ Y s) ≤ 5*max (J^2) (supportClockFloor α (n+1))*initialZ α (n+1)) :
    let C := 4000*sqrt (lambda α*((2:ℝ)^(n+2)-1))
    let W := ∑ i ∈ Finset.range (n+1), labelStrain (ringMeasure α χ) φ i s
    let T := 2*((10:ℝ)^22*lambda α)^8
    let x := meridionalEmbedding (φ Y s)
    let u := (4*π)⁻¹ • (∫ y, biotIntegrand (azimuthalVorticity q) x y)
    let self := transportedRingVelocity α χ (φ · s) q (n+1) x
    |u 2-self 2-W*(φ Y s).2|/J^2 ≤
      ((16200/C^2)*(-W/2)+exp (-103)/T)*((φ Y s).2/J^2)+
      ((exp (-103)+exp (-110))/T)*initialZ α (n+1) := by
  let E := lambda α*((2:ℝ)^(n+1)-1)
  let Z := initialZ α (n+1)
  let C := 4000*sqrt (lambda α*((2:ℝ)^(n+2)-1))
  let K := 5*C*(initialR α n^(α-1)*supportClockFloor α n*Z)
  let ρ := stageInteriorRadius α n J
  let T := 2*((10:ℝ)^22*lambda α)^8
  let Φ := (φ · s)
  let x := meridionalEmbedding (Φ Y)
  let z := (Φ Y).2
  let D := fun t => {y | ρ≤meridionalRadius (φ y t)}
  let a := coarseHalfStrain α χ φ (n+1) D s
  let W := ∑ i ∈ Finset.range (n+1), labelStrain (ringMeasure α χ) φ i s
  let extV := reflectedCutVelocity q (coarseExteriorImage α χ Φ n ρ) x
  let intV := reflectedCutVelocity q (coarseInteriorImage α χ Φ n ρ) x
  let v := ∑' i, transportedRingVelocity α χ Φ q (n+1+1+i) x
  let R := initialR α n
  have hr (l) (y) (hy : y∈upperRing α χ l) := hpos y ⟨hy.1,hy.2.1⟩
  have hz : 0<z := (hr _ _ hY).2
  have hZ : 0<Z := initialZ_pos α _
  have hlambda := lambda_pos α hp hα
  have ht' : 0<T := by dsimp [T];positivity
  have hE : 0≤E := mul_nonneg hlambda.le (sub_nonneg.mpr (one_le_pow₀ (by norm_num)))
  have L : (1:ℝ)≤lambda α := by
    have hβ : beta α≤1 := by unfold beta;linarith
    linarith [beta_mul_lambda_ge α hp hα,mul_le_of_le_one_left hlambda.le hβ]
  have h2 : (1:ℝ)≤(2:ℝ)^(n+2)-1 := by rw [pow_succ];linarith [one_le_pow₀ (n:=n+1) (by norm_num : (1:ℝ)≤2)]
  have hC : 24≤C := by
    have h := sqrt_le_sqrt (one_le_mul_of_one_le_of_one_le L h2)
    rw [sqrt_one] at h;dsimp only [C];linarith
  have hC' : 0<C := by linarith
  have hK : 0≤K := by dsimp [K,supportClockFloor];positivity [initialR_pos α hp hα n]
  have hρ : 0<ρ := by
    change 0<5*C*max (J^2) (supportClockFloor α (n+1))*Z
    exact mul_pos (mul_pos (by positivity) ((sq_pos_of_pos hJ).trans_le (le_max_left ..))) hZ
  have hball : meridionalRadius (Φ Y)≤2*ρ/C := by
    apply hobs.trans
    apply (le_div_iff₀ hC').mpr
    change _ ≤ 2*(5*C*max (J^2) (supportClockFloor α (n+1))*Z)
    nlinarith only [mul_nonneg hρ.le (by norm_num : (0:ℝ)≤1),show ρ = 5*C*max (J^2) (supportClockFloor α (n+1))*Z from rfl]
  have coarse := (coarse_normalized_flow_errors χ hp hα n hd hi hr (fun _ _ y _ => hj y)
    (fun _ _ y hy => ht y ⟨hy.1,hy.2.1⟩) hc hs ho hq hρ hK hC hsource (hr _ _ hY).1 hz hball).2
  change |(extV+intV) 2-W*z| ≤ (16200/C^2*a+3/4*K)*z+16*K*z*(1+log (ρ/z)) at coarse
  have hsplit := transported_velocity_moving_split χ hp hα n hd.continuous hi honto hc hs ho ht x ρ
  have sa := (coarseHalfStrain_bounds χ hp hα (n+1) φ D s hd.continuous (fun l y hy => (hr l y hy).2)).2
  rw [←Finset.sum_div,Finset.sum_neg_distrib] at sa
  change a≤ -W/2 at sa
  have hlin : (16200/C^2)*a*z≤(16200/C^2)*(-W/2)*z := by gcongr
  have H := stage_interior_flow_errors hp hα n ht'.le le_rfl hJ hJ₁ hclock
  change T*(16*(1+5*E)+3/4)*K < exp (-103) ∧ T*16*J⁻¹^2*K*ρ*exp (-5*E)/Z < exp (-103) ∧ _ at H
  have hlog : z*(1+log (ρ/z)) ≤ (1+5*E)*z+exp (-(5*E))*ρ := by
    apply (mul_le_mul_of_nonneg_left (add_le_add_right (le_max_right 0 _) 1) hz.le).trans
    exact axial_log_split hρ hz.le (by positivity)
  let B := 50*((10:ℝ)^22*lambda α*((2:ℝ)^(n+1+1+1)-1))^(2/3-2*α)*
    exp (-(15*beta α/α+2-7*beta α)*lambda α*((2:ℝ)^(n+1+1)-1))
  have hv : ‖v‖ ≤ B := by
    have h := finer_velocity_sum χ hp hα (n+1) hc hs ho hd hi hpos hj ht hfine x
    exact h.2.1.trans h.2.2
  have hB := (finer_flow_velocity_margin hp hα (n+1) hJ hclock).2
  change T*B/J^2 < exp (-110)*Z at hB
  have h₁ : (16*(1+5*E)+3/4)*K ≤ exp (-103)/T := (le_div_iff₀ ht').mpr (by linarith only [H.1])
  have h₂ : 16*K*ρ*exp (-(5*E))/J^2 ≤ exp (-103)/T*Z := by
    have h := (div_lt_iff₀ hZ).mp H.2.1
    calc _ = (T*16*J⁻¹^2*K*ρ*exp (-5*E))/T := by field_simp
         _ ≤ _ := (div_le_div_of_nonneg_right h.le ht'.le).trans_eq (by ring)
  have h₃ : B/J^2 ≤ exp (-110)/T*Z := by
    calc _ = (T*B/J^2)/T := by field_simp
         _ ≤ _ := (div_le_div_of_nonneg_right hB.le ht'.le).trans_eq (by ring)
  have hraw :
      |v 2 + ((extV+intV) 2-W*z)| ≤
        B+((16200/C^2)*(-W/2)+(16*(1+5*E)+3/4)*K)*z+16*K*ρ*exp (-(5*E)) := by
    apply (abs_add_le ..).trans
    have hcomp := (PiLp.norm_apply_le v (2:Fin 3)).trans hv
    rw [Real.norm_eq_abs] at hcomp
    nlinarith only [hcomp,coarse,hlin,mul_le_mul_of_nonneg_left hlog (show 0≤16*K by positivity)]
  have e := congrArg (fun v : Space => v 2) hsplit
  dsimp only at e
  change _ = (transportedRingVelocity α χ Φ q (n+1) x) 2 + v 2 + extV 2 + intV 2 at e
  dsimp only
  change |_-_ -W*z|/J^2 ≤ (16200/C^2*(-W/2)+exp (-103)/T)*(z/J^2)+((exp (-103)+exp (-110))/T)*Z
  rw [e,show ∀ w : ℝ, w+v 2+extV 2+intV 2-w-W*z = v 2+((extV+intV) 2-W*z) by intro w; change _ = v 2+(extV 2+intV 2-W*z);ring]
  apply (div_le_div_of_nonneg_right hraw (sq_nonneg J)).trans
  have hh := mul_le_mul_of_nonneg_right h₁ (div_nonneg hz.le (sq_nonneg J))
  simp only [div_eq_mul_inv] at h₂ h₃ hh ⊢
  nlinarith only [h₂,h₃,hh]
end
end EulerBlowup
