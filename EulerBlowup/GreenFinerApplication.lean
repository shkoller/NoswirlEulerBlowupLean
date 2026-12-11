import EulerBlowup.FinerForcing

/-! The time-uniform majorant of the finer velocity in the Green variation. -/
namespace EulerBlowup
open Set MeasureTheory Real
noncomputable section
local notation "Plane" => ℝ × ℝ
local notation "Upper" => SProd.sprod (Ioi (0:ℝ)) (Ioi (0:ℝ))
local notation "P[" α "," n "]" => ((10:ℝ)^22*lambda α*((2:ℝ)^(n+1)-1))

theorem finer_green_coefficient {α J : ℝ} (χ : RingCutoff) (hp : 0<α) (hα : α<1/3)
    (n : ℕ) {φ : Plane → Plane} {q : ℝ → ℝ → ℝ} (hc : Continuous (azimuthalVorticity q))
    (hs : HasCompactSupport (azimuthalVorticity q)) (ho : ∀ r z, q r (-z) = -q r z)
    (hd : Differentiable ℝ φ) (hi : Function.Injective φ)
    (hpos : ∀ Y∈Upper, 0<(φ Y).1 ∧ 0<(φ Y).2)
    (hj : ∀ Y : Plane, (φ Y).1*LinearMap.det (fderiv ℝ φ Y).toLinearMap=Y.1)
    (ht : ∀ Y∈Upper, q (φ Y).1 (φ Y).2 = (φ Y).1/Y.1*initialVorticity α χ Y.1 Y.2)
    (hJ : 0<J) (hrad : ∀ Y∈upperRing α χ n, J^2*(φ Y).1 ≤ 5*initialR α n)
    (hfine : ∀ k>n, ∀ Y∈upperRing α χ k,
      (φ Y).1 ≤ 5*exp (-2*(1-3*beta α)*lambda α*((2:ℝ)^k-1))*initialZ α k)
    (Y : Plane) (hY : Y∈upperRing α χ n) :
    let x := meridionalEmbedding (φ Y)
    let W := transportedRingVelocity α χ φ q n x
    let v := ∑' i, transportedRingVelocity α χ φ q (n+1+i) x
    (2*((10:ℝ)^22*lambda α)^8)*(8*π*J^4*(φ Y).1*‖W‖*‖v‖) <
      exp (-110:ℝ)*initialR α n^(3+α) := by
  let R := initialR α n
  let Z := initialZ α n
  let P := P[α,n]
  let E := lambda α*((2:ℝ)^n-1)
  let A := 15*beta α/α
  let B := 50*(P[α,(n+1)])^(2/3-2*α)*exp (-(A+2-7*beta α)*lambda α*((2:ℝ)^(n+1)-1))
  let x := meridionalEmbedding (φ Y)
  let W := transportedRingVelocity α χ φ q n x
  let v := ∑' i, transportedRingVelocity α χ φ q (n+1+i) x
  let t := 2*((10:ℝ)^22*lambda α)^8
  have hR : 0<R := initialR_pos α hp hα n
  have hZ : 0<Z := initialZ_pos α n
  have hP : 1≤P := scale_one_le hp hα n
  have hJ₂ : 0<J^2 := sq_pos_of_pos hJ
  have hρ (a) (ha : a∈upperRing α χ n) : (φ a).1 ≤ 5*R/J^2 := (le_div_iff₀ hJ₂).mpr (by simpa only [mul_comm] using hrad a ha)
  have hY' : Y∈Upper := ⟨hY.1,hY.2.1⟩
  have hv : ‖v‖≤B := (finer_velocity_sum χ hp hα n hc hs ho hd hi hpos hj ht hfine x).2.1.trans
    (finer_velocity_sum χ hp hα n hc hs ho hd hi hpos hj ht hfine x).2.2
  have hw := transportedRingVelocity_bound χ hp hα hc hs ho n (fun a _ => hd a) hi.injOn
    (fun a ha => hpos a ⟨ha.1,ha.2.1⟩) (fun a _ => hj a) (fun a ha => ht a ⟨ha.1,ha.2.1⟩) hρ x
  have hvol : transportedRingVolumeRadius α χ n ≤ 3*R^(2/3:ℝ)*Z^(1/3:ℝ) := by
    apply (initialRingVolumeRadius_le_cubeRoot χ hp hα n).trans
    change (3*π*R^2*Z)^(1/3:ℝ) ≤ _
    rw [mul_rpow (by positivity) hZ.le,mul_rpow (by positivity) (sq_nonneg R),←rpow_natCast_mul hR.le]
    have hcub := rpow_le_rpow (by positivity : 0 ≤ 3*π) (show 3*π≤(3:ℝ)^3 by linarith [pi_lt_four]) (by norm_num : 0≤(1/3:ℝ))
    rw [←rpow_natCast_mul (by norm_num : (0:ℝ)≤3)] at hcub
    norm_num at hcub ⊢
    gcongr
  have hw' : ‖W‖ ≤ R^(α-1)*(5*R/J^2)*(3*R^(2/3:ℝ)*Z^(1/3:ℝ)) :=
    hw.trans (mul_le_mul_of_nonneg_left hvol (by positivity))
  have hb : 0≤B := (norm_nonneg v).trans hv
  have hbound : 8*π*J^4*(φ Y).1*‖W‖*‖v‖ ≤
      8*π*J^4*(5*R/J^2)*(R^(α-1)*(5*R/J^2)*(3*R^(2/3:ℝ)*Z^(1/3:ℝ)))*B := by
    gcongr
    exact hρ Y hY
  have hpow : R*R*(R^(α-1)*R^(2/3:ℝ)) = R^(3+α)*R^(-(4/3:ℝ)) := by
    rw [←rpow_add hR,←rpow_add hR]
    calc _ = R^(1:ℝ)*R^(1:ℝ)*R^(α-1+2/3) := by rw [rpow_one]
         _ = _ := by rw [←rpow_add hR,←rpow_add hR];congr 1;ring
  have hinv := finer_pair_inverse_scale hp hα n
  change R^(-(4/3:ℝ))*Z^(1/3:ℝ) = P^(8/3:ℝ)*exp ((4+A)*lambda α*((2:ℝ)^n-1)) at hinv
  have heq : 8*π*J^4*(5*R/J^2)*(R^(α-1)*(5*R/J^2)*(3*R^(2/3:ℝ)*Z^(1/3:ℝ)))*B =
      R^(3+α)*(600*π*P^(8/3:ℝ)*exp ((A+4)*E))*B := by
    calc _ = 600*π*(R*R*(R^(α-1)*R^(2/3:ℝ)))*Z^(1/3:ℝ)*B := by field_simp;ring
         _ = _ := by
           rw [hpow,show (A+4)*E=(4+A)*lambda α*((2:ℝ)^n-1) by dsimp [E];ring]
           linear_combination 600*π*R^(3+α)*B*hinv
  have hpol : P^(8/3:ℝ) ≤ P^3 := by
    rw [←rpow_ofNat P 3];apply rpow_le_rpow_of_exponent_le hP;norm_num
  have hco : 600*π*P^(8/3:ℝ) ≤ 10^4*P^3 := mul_le_mul (by linarith [pi_lt_four]) hpol
    (rpow_nonneg (zero_le_one.trans hP) _) (by norm_num)
  have H := finer_scaled_velocity_margin hp hα n
  change t*(10^4*P^3*exp ((A+4)*E))*B < exp (-110) at H
  change t*(8*π*J^4*(φ Y).1*‖W‖*‖v‖) < _
  rw [heq] at hbound
  nlinarith only [mul_le_mul_of_nonneg_left hbound (show 0≤t by dsimp [t];positivity),
    mul_le_mul_of_nonneg_left hco (show 0≤t*R^(3+α)*exp ((A+4)*E)*B by dsimp [t];positivity),
    mul_lt_mul_of_pos_right H (rpow_pos_of_pos hR (3+α))]

end
end EulerBlowup
